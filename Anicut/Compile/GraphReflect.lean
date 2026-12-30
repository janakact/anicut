import Lean
import Anicut.Compile.Json

/-!
# Compile-Time Lean 4 Kernel Proof Dependency Graph (`Anicut/Compile/GraphReflect.lean`)

Extracts a verified, interactive dependency graph directly from the live Lean 4 kernel
`Environment` (`ConstantInfo.type` + `ConstantInfo.value?` + `Lean.collectAxioms`).

For any curated set of Lean declarations (core primitives, stateful system components,
schema migrations, and proved theorems), `kernelProofGraph%` computes:
1. Verified axiom status (`0 sorryAx`, standard Lean axioms only) per node.
2. Exact kernel dependency edges (via bounded transitive reachability across helper lemmas
   so intermediate private helpers connect theorems cleanly to the systems & core laws they rely on).
3. JSON export ready for 3D WebGL / `3d-force-graph` interactive visualization (`docs/proof-3d.html`).
-/

namespace Anicut.Compile

structure ProofNodeSpec where
  id        : String
  leanName  : String
  title     : String
  kind      : String       -- "core" | "external" | "system" | "migration" | "theorem"
  domain    : String       -- "core" | "ledger" | "upgrades" | "shop" | "maze"
  layer     : Nat          -- 0=Foundation, 1=Core System, 2=Higher-Order Combinator/Bridge, 3=Law/Contract
  location  : String       -- Exact Lean source path + line, e.g. "Examples/DoubleEntryLedger/Proofs.lean:814"
  meaning   : String
  statement : String
  axioms    : List String
  verified  : Bool
  deriving Repr

structure ProofEdgeSpec where
  source : String
  target : String
  deriving Repr, BEq

structure ProofGraphSpec where
  nodes : List ProofNodeSpec
  edges : List ProofEdgeSpec
  deriving Repr

def ProofNodeSpec.toJson (n : ProofNodeSpec) : String :=
  jsonObj [
    ("id", jsonStr n.id),
    ("leanName", jsonStr n.leanName),
    ("title", jsonStr n.title),
    ("kind", jsonStr n.kind),
    ("domain", jsonStr n.domain),
    ("layer", toString n.layer),
    ("location", jsonStr n.location),
    ("meaning", jsonStr n.meaning),
    ("statement", jsonStr n.statement),
    ("axioms", jsonArr (n.axioms.map jsonStr)),
    ("verified", jsonBool n.verified)
  ]

def ProofEdgeSpec.toJson (e : ProofEdgeSpec) : String :=
  jsonObj [
    ("source", jsonStr e.source),
    ("target", jsonStr e.target)
  ]

def ProofGraphSpec.toJson (g : ProofGraphSpec) : String :=
  jsonObj [
    ("nodes", jsonArr (g.nodes.map ProofNodeSpec.toJson)),
    ("links", jsonArr (g.edges.map ProofEdgeSpec.toJson))
  ]

end Anicut.Compile

namespace Anicut.Compile.GraphReflect

open Lean Elab Term Meta
open Anicut.Compile

private def isStandardAxiom (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

private def mkBoolExpr (b : Bool) : Expr :=
  if b then mkConst ``Bool.true else mkConst ``Bool.false

private def mkStrListExpr : List String → Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``String)
  | s :: ss =>
    mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``String) (mkStrLit s) (mkStrListExpr ss)

private def mkListExpr (elemTy : Expr) : List Expr → Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) elemTy
  | e :: es =>
    mkApp3 (mkConst ``List.cons [Level.zero]) elemTy e (mkListExpr elemTy es)

private def directUsedConsts (env : Environment) (decl : Name) : Array Name :=
  match env.find? decl with
  | none => #[]
  | some ci =>
    let fromType := ci.type.getUsedConstants
    let fromVal := match ci.value? (allowOpaque := true) with
      | some v => v.getUsedConstants
      | none   => #[]
    fromType ++ fromVal

/--
Find all curated target nodes reachable from `start` through the Lean 4 kernel dependency graph
(crossing private helper lemmas inside `Anicut.*` / `Examples.*`, stopping once another curated
node is hit so the graph stays clean and layered instead of a dense transitive clique).
-/
private def findCuratedDeps (env : Environment) (start : Name) (curated : Std.HashSet Name)
    (maxSteps : Nat := 120) : List Name :=
  Id.run do
    let mut visited : Std.HashSet Name := {}
    let mut queue : List Name := (directUsedConsts env start).toList
    let mut found : List Name := []
    let mut steps := 0
    visited := visited.insert start
    while !queue.isEmpty && steps < maxSteps do
      match queue with
      | [] => break
      | cur :: rest =>
        queue := rest
        if visited.contains cur then
          continue
        visited := visited.insert cur
        if curated.contains cur then
          found := found ++ [cur]
        else
          let s := cur.toString
          if s.startsWith "Anicut." || s.startsWith "Examples." then
            steps := steps + 1
            for nxt in directUsedConsts env cur do
              if !visited.contains nxt then
                queue := queue ++ [nxt]
    return found

private def declLocation (env : Environment) (declName : Name) : CoreM String := do
  let modName :=
    match env.getModuleIdxFor? declName with
    | some modIdx =>
      if h : modIdx.toNat < env.header.moduleNames.size then
        env.header.moduleNames[modIdx.toNat]
      else
        env.mainModule
    | none => env.mainModule
  let filePath := (modName.toString.replace "." "/") ++ ".lean"
  match ← Lean.findDeclarationRanges? declName with
  | some ranges => return s!"{filePath}:{ranges.range.pos.line}"
  | none        => return filePath

syntax graphNodeItem :=
  "(" ident "," str "," str "," str "," str "," num "," str "," str ")"

/--
Compile-time elaborator building a `ProofGraphSpec` directly from the Lean 4 kernel environment.
Each entry is `(declIdent, id, title, kind, domain, layer, plainMeaning, shortStatement)`.
-/
elab "kernelProofGraph%" "[" items:graphNodeItem,* "]" : term => do
  let env ← getEnv
  let rawItems := items.getElems
  let mut parsed : Array (Name × String × String × String × String × Nat × String × String) := #[]
  let mut curatedSet : Std.HashSet Name := {}
  let mut nameToId : Std.HashMap Name String := {}

  for stx in rawItems do
    match stx with
    | `(graphNodeItem| ($declIdent:ident, $idLit:str, $titleLit:str, $kindLit:str, $domLit:str, $layerLit:num, $meanLit:str, $stmtLit:str)) =>
      let declName ← realizeGlobalConstNoOverloadWithInfo declIdent
      if env.find? declName |>.isNone then
        throwError "Declaration `{declName}` not found in Lean environment"
      let idStr := idLit.getString
      parsed := parsed.push (declName, idStr, titleLit.getString, kindLit.getString, domLit.getString, layerLit.getNat, meanLit.getString, stmtLit.getString)
      curatedSet := curatedSet.insert declName
      nameToId := nameToId.insert declName idStr
    | _ => throwUnsupportedSyntax

  let mut nodeExprs : List Expr := []
  let mut edgeExprs : List Expr := []

  for (declName, idStr, titleStr, kindStr, domStr, layerNat, meanStr, stmtStr) in parsed do
    let axiomsArr ← Lean.collectAxioms declName
    let axiomsList := axiomsArr.toList
    let verified := axiomsList.all isStandardAxiom
    let axiomNames := axiomsList.map (fun n => n.toString)
    let locStr ← declLocation env declName
    let nodeExpr := mkAppN (mkConst ``Anicut.Compile.ProofNodeSpec.mk) #[
      mkStrLit idStr,
      mkStrLit declName.toString,
      mkStrLit titleStr,
      mkStrLit kindStr,
      mkStrLit domStr,
      mkNatLit layerNat,
      mkStrLit locStr,
      mkStrLit meanStr,
      mkStrLit stmtStr,
      mkStrListExpr axiomNames,
      mkBoolExpr verified
    ]
    nodeExprs := nodeExprs ++ [nodeExpr]

    let deps := findCuratedDeps env declName curatedSet
    for depName in deps do
      if let some depId := nameToId[depName]? then
        if depId != idStr then
          let edgeExpr := mkAppN (mkConst ``Anicut.Compile.ProofEdgeSpec.mk) #[
            mkStrLit idStr,
            mkStrLit depId
          ]
          edgeExprs := edgeExprs ++ [edgeExpr]

  let nodesListExpr := mkListExpr (mkConst ``Anicut.Compile.ProofNodeSpec) nodeExprs
  let edgesListExpr := mkListExpr (mkConst ``Anicut.Compile.ProofEdgeSpec) edgeExprs
  return mkAppN (mkConst ``Anicut.Compile.ProofGraphSpec.mk) #[nodesListExpr, edgesListExpr]

end Anicut.Compile.GraphReflect
