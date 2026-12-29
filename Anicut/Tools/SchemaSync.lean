import Lean.Data.Json
import Anicut.Compile.TsEmit

/-!
# Git-Tag Schema Version Manager & Trust-Boundary (TCB) Auditor (`Anicut/Tools/SchemaSync.lean`)

Zero-dependency Lean 4 CLI (`anicut-schema`) implementing two complementary guarantees:
1. **Git-Tag-Materialized Sliding-Window Schema Versioning (`freeze`, `sync`, `prune`, `audit`):**
   - Historical schema versions live exclusively in immutable git tags (`schema/v1`, `v1.0.0`, ...),
     never duplicated inside `main`.
   - `main` stores only the current schema, `Migrations/` (theorems + proofs + upcasters), and a
     human-locked `schema-versions.toml` manifest (`min_supported_version .. current_version`).
   - `anicut-schema sync` extracts active historical schemas from git, verifies exact SHA-256
     digests against `schema-versions.toml`, wraps each in an isolated Lean namespace, and writes
     them idempotently into `.anicut/history/` (gitignored).
2. **Trust Boundary (TCB) Accounting & Handwritten-Glue Ratchet (`audit-tcb`):**
   - Classifies project files into Tier 0 (Kernel-Proved `.lean`), Tier 1 (`@anicut-generated`,
     verifying embedded content hashes have not been hand-edited), Tier 2 (Shared Runtime / Pure UI),
     and Tier 3 (Project-Specific Handwritten Glue — RED ZONE).
   - Fails CI on tampered generated files, untracked handwritten glue, or handwritten LOC exceeding
     `max_handwritten_loc` (ratcheting handwritten components toward `0`).
-/

namespace Anicut.Tools.SchemaSync

open Lean (Json)
open Anicut.Compile

/-! ### Configuration Structures (`schema-versions.toml` & `anicut-tcb.toml`) -/

structure VersionEntry where
  ver          : Nat
  tag          : String
  commit       : String
  source       : String
  moduleName   : String
  ns           : String
  sha256       : String
  patch        : String := ""
  patchSha256  : String := ""
  deriving Repr

structure SchemaVersionsConfig where
  currentVersion      : Nat := 1
  minSupportedVersion : Nat := 1
  historyDir          : String := ".anicut/history"
  versions            : List VersionEntry := []
  deriving Repr

structure HandwrittenDecl where
  path   : String
  reason : String
  deriving Repr

structure TcbConfig where
  maxHandwrittenLoc     : Nat := 0
  scanRoots             : List String := ["."]
  ignorePrefixes        : List String := [".git", ".lake", ".anicut", "node_modules", "target"]
  sharedRuntimePrefixes : List String := ["runtime"]
  pureUiPrefixes        : List String := []
  handwritten           : List HandwrittenDecl := []
  deriving Repr

/-! ### Minimal Deterministic TOML Helpers -/

private def trimStr (s : String) : String :=
  s.trimAscii.toString

private def stripInlineComment (line : String) : String :=
  let rec go (cs : List Char) (inQuote : Bool) (acc : List Char) : List Char :=
    match cs with
    | [] => acc
    | '"' :: rest => go rest (!inQuote) (acc ++ ['"'])
    | '#' :: _ => if inQuote then go [] inQuote acc else acc
    | c :: rest => go rest inQuote (acc ++ [c])
  trimStr (String.ofList (go line.toList false []))

private def unquote (s : String) : String :=
  let t := trimStr s
  if t.startsWith "\"" && t.endsWith "\"" && t.length >= 2 then
    ((t.drop 1).dropEnd 1).toString
  else
    t

private def parseTomlStringList (s : String) : List String :=
  let t := trimStr s
  let inner :=
    if t.startsWith "[" && t.endsWith "]" && t.length >= 2 then
      ((t.drop 1).dropEnd 1).toString
    else
      t
  if (trimStr inner).isEmpty then []
  else (inner.splitOn ",").filterMap fun item =>
    let u := unquote item
    if u.isEmpty then none else some u

private def splitKeyVal (line : String) : Option (String × String) :=
  match line.splitOn "=" with
  | k :: v :: rest =>
    let val := String.intercalate "=" (v :: rest)
    some (trimStr k, trimStr val)
  | _ => none

private def tomlEscape (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\""

def parseSchemaVersionsToml (content : String) : SchemaVersionsConfig :=
  let lines := content.splitOn "\n"
  let flushEntry (cfg : SchemaVersionsConfig) (cur : Option VersionEntry) : SchemaVersionsConfig :=
    match cur with
    | none => cfg
    | some e => { cfg with versions := cfg.versions ++ [e] }
  let (cfg, pending) := lines.foldl (init := (({} : SchemaVersionsConfig), (none : Option VersionEntry)))
    fun (cfg, cur) rawLine =>
      let line := stripInlineComment rawLine
      if line.isEmpty then
        (cfg, cur)
      else if line == "[[version]]" then
        let cfg' := flushEntry cfg cur
        let fresh : VersionEntry := {
          ver := 0, tag := "", commit := "", source := "", moduleName := "", ns := "", sha256 := ""
        }
        (cfg', some fresh)
      else
        match splitKeyVal line with
        | none => (cfg, cur)
        | some (k, v) =>
          match cur with
          | none =>
            match k with
            | "current_version"       => ({ cfg with currentVersion := v.toNat?.getD cfg.currentVersion }, none)
            | "min_supported_version" => ({ cfg with minSupportedVersion := v.toNat?.getD cfg.minSupportedVersion }, none)
            | "history_dir"           => ({ cfg with historyDir := unquote v }, none)
            | _                       => (cfg, none)
          | some e =>
            let e' := match k with
              | "ver"          => { e with ver := v.toNat?.getD e.ver }
              | "tag"          => { e with tag := unquote v }
              | "commit"       => { e with commit := unquote v }
              | "source"       => { e with source := unquote v }
              | "module"       => { e with moduleName := unquote v }
              | "namespace"    => { e with ns := unquote v }
              | "sha256"       => { e with sha256 := unquote v }
              | "patch"        => { e with patch := unquote v }
              | "patch_sha256" => { e with patchSha256 := unquote v }
              | _              => e
            (cfg, some e')
  flushEntry cfg pending

def renderSchemaVersionsToml (cfg : SchemaVersionsConfig) : String :=
  let header :=
    "# Human-locked schema version lockfile managed by `anicut-schema`.\n" ++
    "# Protect this file in `.github/CODEOWNERS` alongside `Spec.lean`.\n\n" ++
    s!"current_version = {cfg.currentVersion}\n" ++
    s!"min_supported_version = {cfg.minSupportedVersion}\n" ++
    s!"history_dir = \"{tomlEscape cfg.historyDir}\"\n"
  let blocks := cfg.versions.map fun e =>
    let base :=
      "\n[[version]]\n" ++
      s!"ver = {e.ver}\n" ++
      s!"tag = \"{tomlEscape e.tag}\"\n" ++
      s!"commit = \"{tomlEscape e.commit}\"\n" ++
      s!"source = \"{tomlEscape e.source}\"\n" ++
      s!"module = \"{tomlEscape e.moduleName}\"\n" ++
      s!"namespace = \"{tomlEscape e.ns}\"\n" ++
      s!"sha256 = \"{tomlEscape e.sha256}\"\n"
    let patchLines :=
      if e.patch.isEmpty then ""
      else
        s!"patch = \"{tomlEscape e.patch}\"\n" ++
        s!"patch_sha256 = \"{tomlEscape e.patchSha256}\"\n"
    base ++ patchLines
  header ++ String.intercalate "" blocks

def parseTcbToml (content : String) : TcbConfig :=
  let lines := content.splitOn "\n"
  let flushDecl (cfg : TcbConfig) (cur : Option HandwrittenDecl) : TcbConfig :=
    match cur with
    | none => cfg
    | some d => { cfg with handwritten := cfg.handwritten ++ [d] }
  let (cfg, pending) := lines.foldl (init := (({} : TcbConfig), (none : Option HandwrittenDecl)))
    fun (cfg, cur) rawLine =>
      let line := stripInlineComment rawLine
      if line.isEmpty then
        (cfg, cur)
      else if line == "[[handwritten]]" then
        let cfg' := flushDecl cfg cur
        (cfg', some { path := "", reason := "" })
      else
        match splitKeyVal line with
        | none => (cfg, cur)
        | some (k, v) =>
          match cur with
          | none =>
            match k with
            | "max_handwritten_loc"     => ({ cfg with maxHandwrittenLoc := v.toNat?.getD cfg.maxHandwrittenLoc }, none)
            | "scan_roots"              => ({ cfg with scanRoots := parseTomlStringList v }, none)
            | "ignore_prefixes"         => ({ cfg with ignorePrefixes := parseTomlStringList v }, none)
            | "shared_runtime_prefixes" => ({ cfg with sharedRuntimePrefixes := parseTomlStringList v }, none)
            | "pure_ui_prefixes"        => ({ cfg with pureUiPrefixes := parseTomlStringList v }, none)
            | _                         => (cfg, none)
          | some d =>
            let d' := match k with
              | "path"   => { d with path := unquote v }
              | "reason" => { d with reason := unquote v }
              | _        => d
            (cfg, some d')
  flushDecl cfg pending

/-! ### Subprocess & SHA-256 Helpers -/

private def runCmd (cmd : String) (args : Array String) (cwd : Option System.FilePath := none) :
    IO (UInt32 × String × String) := do
  let out ← IO.Process.output { cmd := cmd, args := args, cwd := cwd }
  pure (out.exitCode, out.stdout, out.stderr)

private def runCmdWithInput (cmd : String) (args : Array String) (input : String) :
    IO (UInt32 × String × String) := do
  let child ← IO.Process.spawn {
    cmd := cmd
    args := args
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  let (stdin, child) ← child.takeStdin
  stdin.putStr input
  stdin.flush
  drop stdin
  let stdout ← child.stdout.readToEnd
  let stderr ← child.stderr.readToEnd
  let exitCode ← child.wait
  pure (exitCode, stdout, stderr)
where
  drop (_ : IO.FS.Handle) : IO Unit := pure ()

/-- Compute lowercase SHA-256 hex digest using system `sha256sum` (with `shasum -a 256` fallback). -/
def computeSha256 (content : String) : IO String := do
  try
    let (code, stdout, _) ← runCmdWithInput "sha256sum" #[] content
    if code == 0 then
      match (trimStr stdout).splitOn " " with
      | h :: _ => return trimStr h
      | _ => pure ()
  catch _ =>
    pure ()
  let (code2, stdout2, err2) ← runCmdWithInput "shasum" #["-a", "256"] content
  if code2 == 0 then
    match (trimStr stdout2).splitOn " " with
    | h :: _ => return trimStr h
    | _ => pure ()
  throw <| IO.userError s!"Failed to compute SHA-256 (tried sha256sum and shasum): {err2}"

/-! ### Lean Namespace Isolation Wrapper -/

/--
Wrap an extracted historical Lean module into an isolated `namespace <ns> ... end <ns>`,
keeping all top-level `import` lines (and leading comments) above the `namespace` block so
the generated Lean 4 file is syntactically valid and never collides with `main`'s definitions.
-/
def wrapInNamespace (raw : String) (ns : String) (banner : String) : String :=
  let lines := raw.splitOn "\n"
  let indexed : List (String × Nat) := lines.zipIdx
  let lastImportIdx? :=
    indexed.foldl (init := (none : Option Nat)) fun acc p =>
      if (trimStr p.1).startsWith "import " then some p.2 else acc
  let (preLines, bodyLines) := match lastImportIdx? with
    | none => ([], lines)
    | some idx =>
      let pre := (indexed.filter (fun (p : String × Nat) => p.2 ≤ idx)).map Prod.fst
      let body := (indexed.filter (fun (p : String × Nat) => p.2 > idx)).map Prod.fst
      (pre, body)
  let preBlock :=
    if preLines.isEmpty then ""
    else String.intercalate "\n" preLines ++ "\n\n"
  let bodyBlock := String.intercalate "\n" bodyLines
  if ns.isEmpty then
    banner ++ "\n" ++ preBlock ++ bodyBlock
  else
    banner ++ "\n" ++ preBlock ++
    s!"namespace {ns}\n\n" ++
    bodyBlock ++
    s!"\n\nend {ns}\n"

private def moduleToFilePath (historyDir : String) (moduleName : String) : System.FilePath :=
  let parts := moduleName.splitOn "."
  let rel := System.mkFilePath parts |>.addExtension "lean"
  System.FilePath.mk historyDir / rel

private def writeFileIfChanged (path : System.FilePath) (content : String) : IO Bool := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  if ← path.pathExists then
    let existing ← IO.FS.readFile path
    if existing == content then
      return false
  IO.FS.writeFile path content
  return true

/-! ### Subcommand 1: `freeze` -/

def cmdFreeze (configPath : String) (ver : Nat) (tag : String) (sourceFile : String)
    (moduleName : String) (ns : String) (currentVer? : Option Nat) : IO UInt32 := do
  let (code1, commitOut, err1) ← runCmd "git" #["rev-parse", tag ++ "^{commit}"]
  if code1 != 0 then
    IO.eprintln s!"ERROR: git tag/ref '{tag}' not found: {trimStr err1}"
    return 1
  let commit := trimStr commitOut
  let (code2, raw, err2) ← runCmd "git" #["show", s!"{commit}:{sourceFile}"]
  if code2 != 0 then
    IO.eprintln s!"ERROR: failed to read '{sourceFile}' at '{tag}' ({commit}): {trimStr err2}"
    return 1
  let digest ← computeSha256 raw
  let cfg ← do
    let p := System.FilePath.mk configPath
    if ← p.pathExists then
      pure (parseSchemaVersionsToml (← IO.FS.readFile p))
    else
      pure ({ currentVersion := ver + 1, minSupportedVersion := ver } : SchemaVersionsConfig)
  let newEntry : VersionEntry := {
    ver := ver
    tag := tag
    commit := commit
    source := sourceFile
    moduleName := moduleName
    ns := ns
    sha256 := digest
  }
  let filtered := cfg.versions.filter (fun e => e.ver != ver)
  let updated := (filtered ++ [newEntry]).mergeSort (fun a b => a.ver ≤ b.ver)
  let curVer := match currentVer? with
    | some c => c
    | none => max cfg.currentVersion (ver + 1)
  let minVer := min cfg.minSupportedVersion ver
  let cfg' : SchemaVersionsConfig := {
    cfg with
    currentVersion := curVer
    minSupportedVersion := minVer
    versions := updated
  }
  IO.FS.writeFile configPath (renderSchemaVersionsToml cfg')
  IO.println s!"Frozen schema v{ver} from tag '{tag}' ({commit.take 12}) -> {configPath}"
  IO.println s!"  source: {sourceFile}"
  IO.println s!"  module: {moduleName} (namespace {ns})"
  IO.println s!"  sha256: {digest}"
  return 0

/-! ### Subcommand 2: `sync` -/

def cmdSync (configPath : String) : IO UInt32 := do
  let p := System.FilePath.mk configPath
  if !(← p.pathExists) then
    IO.eprintln s!"ERROR: schema lockfile '{configPath}' not found."
    return 1
  let cfg := parseSchemaVersionsToml (← IO.FS.readFile p)
  IO.FS.createDirAll cfg.historyDir
  let active := cfg.versions.filter fun e =>
    cfg.minSupportedVersion ≤ e.ver && e.ver < cfg.currentVersion
  let mut written := 0
  let mut unchanged := 0
  for e in active do
    let gitRef := if e.commit.isEmpty then e.tag else e.commit
    let (code, raw, err) ← runCmd "git" #["show", s!"{gitRef}:{e.source}"]
    if code != 0 then
      IO.eprintln s!"ERROR: failed to extract v{e.ver} via `git show {gitRef}:{e.source}`: {trimStr err}"
      IO.eprintln "HINT: In CI (GitHub Actions), ensure `actions/checkout` uses `fetch-depth: 0` so tags and commits are available."
      return 1
    let actualHash ← computeSha256 raw
    if actualHash != e.sha256 then
      IO.eprintln s!"ERROR: SHA-256 mismatch for schema v{e.ver} ({e.source} @ {gitRef})!"
      IO.eprintln s!"  expected (locked): {e.sha256}"
      IO.eprintln s!"  actual (git blob): {actualHash}"
      return 1
    let mut finalSrc := raw
    if !e.patch.isEmpty then
      let patchPath := System.FilePath.mk e.patch
      if !(← patchPath.pathExists) then
        IO.eprintln s!"ERROR: configured compat patch '{e.patch}' for v{e.ver} does not exist."
        return 1
      let patchContent ← IO.FS.readFile patchPath
      let patchHash ← computeSha256 patchContent
      if !e.patchSha256.isEmpty && patchHash != e.patchSha256 then
        IO.eprintln s!"ERROR: SHA-256 mismatch for compat patch '{e.patch}'!"
        return 1
      let tmpFile := System.FilePath.mk s!"/tmp/anicut_schema_v{e.ver}_orig.lean"
      IO.FS.writeFile tmpFile raw
      let (pCode, _, pErr) ← runCmd "patch" #["-s", tmpFile.toString, patchPath.toString]
      if pCode != 0 then
        IO.eprintln s!"ERROR: failed to apply compat patch '{e.patch}': {trimStr pErr}"
        return 1
      finalSrc ← IO.FS.readFile tmpFile
    let banner :=
      s!"-- @anicut-schema-snapshot ver={e.ver} tag={e.tag} commit={gitRef} sha256={actualHash}\n" ++
      "-- Auto-materialized by `anicut-schema sync`. DO NOT EDIT OR COMMIT."
    let wrapped := wrapInNamespace finalSrc e.ns banner
    let outPath := moduleToFilePath cfg.historyDir e.moduleName
    let didWrite ← writeFileIfChanged outPath wrapped
    if didWrite then
      written := written + 1
      IO.println s!"  [sync] v{e.ver} ({e.tag}) -> {outPath}"
    else
      unchanged := unchanged + 1
      IO.println s!"  [ok]   v{e.ver} ({e.tag}) -> {outPath} (up to date)"
  IO.println s!"Synced {active.length} active historical schema(s) [v{cfg.minSupportedVersion}..v{cfg.currentVersion - 1}] ({written} updated, {unchanged} unchanged)."
  return 0

/-! ### Subcommand 3: `prune` -/

def cmdPrune (configPath : String) (newMinVer : Nat) : IO UInt32 := do
  let p := System.FilePath.mk configPath
  if !(← p.pathExists) then
    IO.eprintln s!"ERROR: schema lockfile '{configPath}' not found."
    return 1
  let cfg := parseSchemaVersionsToml (← IO.FS.readFile p)
  if newMinVer > cfg.currentVersion then
    IO.eprintln s!"ERROR: new min_supported_version ({newMinVer}) cannot exceed current_version ({cfg.currentVersion})."
    return 1
  let (retired, kept) := cfg.versions.partition (fun e => e.ver < newMinVer)
  for e in retired do
    let outPath := moduleToFilePath cfg.historyDir e.moduleName
    if ← outPath.pathExists then
      IO.FS.removeFile outPath
      IO.println s!"  [pruned] removed materialized {outPath}"
  let cfg' := { cfg with minSupportedVersion := newMinVer, versions := kept }
  IO.FS.writeFile configPath (renderSchemaVersionsToml cfg')
  IO.println s!"Pruned {retired.length} retired schema version(s); active window is now [v{newMinVer}..v{cfg.currentVersion}]."
  return 0

/-! ### Subcommand 4: `audit` (Migration Manifest Gate) -/

private def isStandardAxiomStr (s : String) : Bool :=
  s == "propext" || s == "Classical.choice" || s == "Quot.sound"

def cmdAudit (manifestPath : String) (strictLossless : Bool) : IO UInt32 := do
  let raw ← IO.FS.readFile manifestPath
  let j ← match Json.parse raw with
    | .ok v => pure v
    | .error e =>
      IO.eprintln s!"ERROR: invalid JSON in '{manifestPath}': {e}"
      return 1
  let pid := (j.getObjValAs? String "id").toOption.getD "<unknown>"
  let migArr := match j.getObjVal? "migrations" with
    | .ok (.arr xs) => xs.toList
    | _ => []
  let protoRange? : Option (Nat × Nat) :=
    match j.getObjVal? "supportedProtocolRange" with
    | .ok obj =>
      match obj.getObjValAs? Nat "min", obj.getObjValAs? Nat "max" with
      | .ok lo, .ok hi => some (lo, hi)
      | _, _ => none
    | _ => none
  IO.println s!"==> Schema Migration Audit for pipeline `{pid}` ({migArr.length} hop(s))"
  let mut failed := false
  let mut coveredHops : List (Nat × Nat) := []
  for item in migArr do
    let fromV := (item.getObjValAs? Nat "fromVersion").toOption.getD 0
    let toV   := (item.getObjValAs? Nat "toVersion").toOption.getD 0
    let cls   := (item.getObjValAs? String "classification").toOption.getD "UNKNOWN"
    let thm   := (item.getObjValAs? String "proofTheorem").toOption.getD "<none>"
    let verif := (item.getObjValAs? Bool "verified").toOption.getD false
    let axioms : List String := match item.getObjVal? "axioms" with
      | .ok (.arr xs) => xs.toList.filterMap (fun a => a.getStr?.toOption)
      | _ => []
    let impacts : List Json := match item.getObjVal? "impacts" with
      | .ok (.arr xs) => xs.toList
      | _ => []
    coveredHops := coveredHops ++ [(fromV, toV)]
    let axiomsOk := axioms.all isStandardAxiomStr
    let badge := if cls == "LOSSLESS" then "LOSSLESS" else "EXPLICIT_IMPACT"
    IO.println s!"  • v{fromV} → v{toV} [{badge}] proof={thm} verified={verif} impacts={impacts.length}"
    for imp in impacts do
      let kind := (imp.getObjValAs? String "kind").toOption.getD "?"
      let field := (imp.getObjValAs? String "field").toOption.getD "?"
      let detail := (imp.getObjValAs? String "detail").toOption.getD
        ((imp.getObjValAs? String "newField").toOption.getD "")
      IO.println s!"      - {kind}: {field} ({detail})"
    if !verif || !axiomsOk then
      IO.eprintln s!"ERROR: migration v{fromV} → v{toV} ({thm}) is NOT kernel-verified with standard axioms only! axioms={axioms}"
      failed := true
    if strictLossless && cls != "LOSSLESS" then
      IO.eprintln s!"ERROR: --strict-lossless rejected non-lossless migration v{fromV} → v{toV} ({cls})."
      failed := true
  if let some (lo, hi) := protoRange? then
    let mut v := lo
    while v < hi do
      if !coveredHops.contains (v, v + 1) then
        IO.eprintln s!"ERROR: missing migration hop v{v} → v{v + 1} for supportedProtocolRange [v{lo}..v{hi}]!"
        failed := true
      v := v + 1
  if failed then
    return 1
  IO.println "==> Migration audit PASSED (0 sorry, standard axioms only)."
  return 0

/-! ### Subcommand 5: `audit-tcb` (Trust Boundary Ledger & Handwritten-Glue Ratchet) -/

private def normalizeRelPath (p : String) : String :=
  if p.startsWith "./" then (p.drop 2).toString else p

private def hasAnyPrefix (p : String) (prefixes : List String) : Bool :=
  prefixes.any fun pre =>
    let normPre := normalizeRelPath pre
    !normPre.isEmpty && (p == normPre || p.startsWith (normPre ++ "/"))

private def isAssetOrDocExt (p : String) : Bool :=
  let exts := [".md", ".txt", ".json", ".toml", ".yaml", ".yml", ".lock",
               ".css", ".scss", ".svg", ".png", ".jpg", ".jpeg", ".gif", ".ico", ".woff2", ".html", ".gitignore"]
  exts.any (fun e => p.endsWith e)

private def isSourceCodeExt (p : String) : Bool :=
  let exts := [".lean", ".rs", ".ts", ".tsx", ".js", ".jsx", ".mjs", ".cjs",
               ".py", ".sql", ".c", ".h", ".cpp", ".hpp", ".go", ".sh"]
  exts.any (fun e => p.endsWith e)

private def countCodeLoc (content : String) : Nat :=
  (content.splitOn "\n").foldl (init := 0) fun acc line =>
    let t := trimStr line
    if t.isEmpty || t.startsWith "--" || t.startsWith "//" || t.startsWith "#" then acc
    else acc + 1

private partial def collectFilesRec (root : System.FilePath) (ignorePrefixes : List String) :
    IO (List System.FilePath) := do
  let norm := normalizeRelPath root.toString
  if norm != "." && hasAnyPrefix norm ignorePrefixes then
    return []
  if !(← root.pathExists) then
    return []
  if !(← root.isDir) then
    return [root]
  let entries ← root.readDir
  let mut acc : List System.FilePath := []
  for entry in entries do
    let child := entry.path
    let childNorm := normalizeRelPath child.toString
    if !hasAnyPrefix childNorm ignorePrefixes then
      if ← child.isDir then
        let sub ← collectFilesRec child ignorePrefixes
        acc := acc ++ sub
      else
        acc := acc ++ [child]
  return acc

def cmdAuditTcb (configPath : String) : IO UInt32 := do
  let p := System.FilePath.mk configPath
  if !(← p.pathExists) then
    IO.eprintln s!"ERROR: TCB config '{configPath}' not found."
    return 1
  let cfg := parseTcbToml (← IO.FS.readFile p)
  let mut allFiles : List System.FilePath := []
  for root in cfg.scanRoots do
    let fs ← collectFilesRec (System.FilePath.mk root) cfg.ignorePrefixes
    allFiles := allFiles ++ fs

  let mut kernelLoc : Nat := 0
  let mut generatedLoc : Nat := 0
  let mut sharedLoc : Nat := 0
  let mut handwrittenLoc : Nat := 0
  let mut redZoneEntries : List (String × Nat × String) := []
  let mut untrackedGlue : List (String × Nat) := []
  let mut tamperedGenerated : List String := []

  for f in allFiles do
    let rel := normalizeRelPath f.toString
    if isAssetOrDocExt rel || !isSourceCodeExt rel then
      continue
    let content ← IO.FS.readFile f
    let loc := countCodeLoc content
    if rel.endsWith ".lean" then
      kernelLoc := kernelLoc + loc
    else
      match verifyGeneratedTsStamp content with
      | some true =>
        generatedLoc := generatedLoc + loc
      | some false =>
        tamperedGenerated := tamperedGenerated ++ [rel]
      | none =>
        if hasAnyPrefix rel cfg.sharedRuntimePrefixes || hasAnyPrefix rel cfg.pureUiPrefixes then
          sharedLoc := sharedLoc + loc
        else
          handwrittenLoc := handwrittenLoc + loc
          match cfg.handwritten.find? (fun d => normalizeRelPath d.path == rel) with
          | some decl =>
            redZoneEntries := redZoneEntries ++ [(rel, loc, decl.reason)]
          | none =>
            untrackedGlue := untrackedGlue ++ [(rel, loc)]

  let totalLoc := kernelLoc + generatedLoc + sharedLoc + handwrittenLoc
  let pct := fun n => if totalLoc == 0 then 0 else (n * 100) / totalLoc

  IO.println s!"==> Trust Boundary (TCB) Audit ({configPath})"
  IO.println s!"├─ Tier 0 · Kernel-Proved (Lean 4):       {kernelLoc} LOC ({pct kernelLoc}%)"
  IO.println s!"├─ Tier 1 · Generated (@anicut-generated):{generatedLoc} LOC ({pct generatedLoc}%)"
  IO.println s!"├─ Tier 2 · Shared Runtime / Pure UI:     {sharedLoc} LOC ({pct sharedLoc}%)"
  IO.println s!"└─ Tier 3 · Handwritten Glue (RED ZONE):  {handwrittenLoc} LOC ({pct handwrittenLoc}%)  [cap: {cfg.maxHandwrittenLoc} → goal: 0]"

  for (path, loc, reason) in redZoneEntries do
    IO.println s!"     ⚠ {path} ({loc} LOC) — {reason}"

  let mut failed := false
  for bad in tamperedGenerated do
    IO.eprintln s!"ERROR: Generated file '{bad}' failed @anicut-generated integrity check (hand-edited or drifted from Lean)!"
    failed := true
  for (path, loc) in untrackedGlue do
    IO.eprintln s!"ERROR: Untracked handwritten glue '{path}' ({loc} LOC)! Declare it explicitly in '{configPath}' or generate it from Lean."
    failed := true
  if handwrittenLoc > cfg.maxHandwrittenLoc then
    IO.eprintln s!"ERROR: Handwritten glue LOC ({handwrittenLoc}) exceeds ratchet cap ({cfg.maxHandwrittenLoc})!"
    failed := true

  if failed then
    return 1
  IO.println "==> TCB audit PASSED (all generated hashes valid, 0 untracked glue, within ratchet cap)."
  return 0

/-! ### CLI Entrypoint -/

private def getFlag (args : List String) (flag : String) : Option String :=
  match args with
  | [] => none
  | a :: b :: rest => if a == flag then some b else getFlag (b :: rest) flag
  | [_] => none

private def hasFlag (args : List String) (flag : String) : Bool :=
  args.contains flag

private def printUsage : IO Unit := do
  IO.println "anicut-schema — Git-tag schema version manager & Trust Boundary (TCB) auditor"
  IO.println ""
  IO.println "Usage:"
  IO.println "  anicut-schema freeze --ver <N> --tag <tag> --file <path> --module <Mod> --namespace <Ns> [--current <M>] [--config schema-versions.toml]"
  IO.println "  anicut-schema sync   [--config schema-versions.toml]"
  IO.println "  anicut-schema prune  --min <N> [--config schema-versions.toml]"
  IO.println "  anicut-schema audit  --manifest <manifest.json> [--strict-lossless | --allow-declared-impact]"
  IO.println "  anicut-schema audit-tcb [--config anicut-tcb.toml]"

def runCli (args : List String) : IO UInt32 := do
  match args with
  | "freeze" :: rest =>
    let cfg := (getFlag rest "--config").getD "schema-versions.toml"
    let some verStr := getFlag rest "--ver" | do IO.eprintln "Missing --ver"; return 1
    let some ver := verStr.toNat? | do IO.eprintln "Invalid --ver"; return 1
    let some tag := getFlag rest "--tag" | do IO.eprintln "Missing --tag"; return 1
    let some file := getFlag rest "--file" | do IO.eprintln "Missing --file"; return 1
    let some modName := getFlag rest "--module" | do IO.eprintln "Missing --module"; return 1
    let some ns := getFlag rest "--namespace" | do IO.eprintln "Missing --namespace"; return 1
    let cur? := (getFlag rest "--current").bind String.toNat?
    cmdFreeze cfg ver tag file modName ns cur?
  | "sync" :: rest =>
    let cfg := (getFlag rest "--config").getD "schema-versions.toml"
    cmdSync cfg
  | "prune" :: rest =>
    let cfg := (getFlag rest "--config").getD "schema-versions.toml"
    let some minStr := getFlag rest "--min" | do IO.eprintln "Missing --min"; return 1
    let some minV := minStr.toNat? | do IO.eprintln "Invalid --min"; return 1
    cmdPrune cfg minV
  | "audit" :: rest =>
    let some mf := getFlag rest "--manifest" | do IO.eprintln "Missing --manifest"; return 1
    let strict := hasFlag rest "--strict-lossless"
    cmdAudit mf strict
  | "audit-tcb" :: rest =>
    let cfg := (getFlag rest "--config").getD "anicut-tcb.toml"
    cmdAuditTcb cfg
  | _ =>
    printUsage
    return 0

end Anicut.Tools.SchemaSync
