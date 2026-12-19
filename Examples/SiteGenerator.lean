import Integration
import Examples

/-!
# Single-Source Product Website Data Generator (`integration-site`)

Reads `Examples.Registry.allExamples` directly from the Lean 4 kernel/runtime and
writes `docs/data/site-data.js` and `docs/data/site-data.json` for the static
GitHub Pages product website (`docs/index.html`).

Everything shown on the site — pipeline metadata, `TopologyIR` nodes & curved edges,
`kernelTheorem%` theorem statements & axioms, preset outputs, step-by-step scenario
executions, and the exact 100-entry `gridArenaMachine.step` transition table — is
generated directly from Lean with ZERO duplication.
-/

namespace Examples.SiteGenerator

open Integration.Compile
open Integration.Compile.GenericFFI
open Examples.Registry
open Examples.GridArena

private def parseNatOr (s : String) (fallback : Nat) : Nat :=
  match s.trimAscii.toString.toNat? with
  | some n => n
  | none   => fallback

private def executeScenario (reg : PipelineRegistration) : List String :=
  let lines := reg.manifest.sampleScenario.splitOn "\n"
  let go : LivePipeline × String × List String → String → LivePipeline × String × List String :=
    fun (lp, pendingNote, acc) rawLine =>
      let line := rawLine.trimAscii.toString
      if line.isEmpty then
        (lp, pendingNote, acc)
      else if line.startsWith "#" then
        let note := (line.drop 1).trimAscii.toString
        (lp, note, acc)
      else if line.startsWith "{" then
        match lp.stepJson lp.state line with
        | .ok (s', outs) =>
          let lp' := { lp with state := s' }
          let entry := jsonObj [
            ("command", jsonStr line),
            ("kind", jsonStr "input"),
            ("note", jsonStr pendingNote),
            ("outputs", routedListToJson outs),
            ("inflight", toString (lp'.inflight lp'.state))
          ]
          (lp', "", acc ++ [entry])
        | .error err =>
          let entry := jsonObj [
            ("command", jsonStr line),
            ("kind", jsonStr "error"),
            ("note", jsonStr pendingNote),
            ("error", jsonStr err),
            ("outputs", "[]"),
            ("inflight", toString (lp.inflight lp.state))
          ]
          (lp, "", acc ++ [entry])
      else if line.startsWith "deliver " then
        let idx := parseNatOr (line.drop 8).toString 0
        let (s', outs) := lp.deliver lp.state idx
        let lp' := { lp with state := s' }
        let entry := jsonObj [
          ("command", jsonStr line),
          ("kind", jsonStr "deliver"),
          ("note", jsonStr pendingNote),
          ("outputs", routedListToJson outs),
          ("inflight", toString (lp'.inflight lp'.state))
        ]
        (lp', "", acc ++ [entry])
      else if line == "drain" then
        let (s', outs) := lp.drain lp.state
        let lp' := { lp with state := s' }
        let entry := jsonObj [
          ("command", jsonStr line),
          ("kind", jsonStr "drain"),
          ("note", jsonStr pendingNote),
          ("outputs", routedListToJson outs),
          ("inflight", toString (lp'.inflight lp'.state))
        ]
        (lp', "", acc ++ [entry])
      else if line.startsWith "weight " then
        let tid := parseNatOr (line.drop 7).toString 0
        let w := lp.weightOf lp.state tid
        let entry := jsonObj [
          ("command", jsonStr line),
          ("kind", jsonStr "weight"),
          ("note", jsonStr pendingNote),
          ("weight", toString w),
          ("outputs", "[]"),
          ("inflight", toString (lp.inflight lp.state))
        ]
        (lp, "", acc ++ [entry])
      else
        (lp, pendingNote, acc)
  let (_, _, entries) := lines.foldl go (reg.spawn (), "", [])
  entries

private def executePresets (reg : PipelineRegistration) : List String :=
  reg.manifest.presets.map fun p =>
    let lp := reg.spawn ()
    match lp.stepJson lp.state p.inputJson with
    | .ok (s', outs) =>
      let lp' := { lp with state := s' }
      jsonObj [
        ("label", jsonStr p.label),
        ("inputJson", jsonStr p.inputJson),
        ("outputs", routedListToJson outs),
        ("inflight", toString (lp'.inflight lp'.state))
      ]
    | .error err =>
      jsonObj [
        ("label", jsonStr p.label),
        ("inputJson", jsonStr p.inputJson),
        ("error", jsonStr err),
        ("outputs", "[]"),
        ("inflight", toString (lp.inflight lp.state))
      ]

private def pipelineBundleJson (reg : PipelineRegistration) : String :=
  jsonObj [
    ("manifest", reg.manifest.toJson),
    ("scenarioTrace", jsonArr (executeScenario reg)),
    ("presetTraces", jsonArr (executePresets reg))
  ]

private def posObj (p : Pos) : String :=
  jsonObj [("x", toString p.x), ("y", toString p.y)]

private def allMoves : List (String × Move) :=
  [("up", .up), ("down", .down), ("left", .left), ("right", .right)]

/-- Exports the exact Lean-evaluated `gridArenaMachine.step` transition table for all
    5×5 board positions and all 4 moves so the static site executes the exact Lean
    transition function without duplicating game rules in JavaScript. -/
private def gridArenaBoardJson : String :=
  let coords := List.range boardSize
  let wallCoords : List String :=
    coords.flatMap fun y =>
      coords.filterMap fun x =>
        let p : Pos := ⟨x, y⟩
        if isWall p then some (posObj p) else none
  let transitionEntries : List (String × String) :=
    coords.flatMap fun y =>
      coords.flatMap fun x =>
        allMoves.map fun (mName, mv) =>
          let p : Pos := ⟨x, y⟩
          let (p', outs) := gridArenaMachine.step p mv
          let key := s!"{x},{y},{mName}"
          let val := jsonObj [
            ("next", posObj p'),
            ("outputs", routedListToJson (outs.map encodeGameOutput))
          ]
          (key, val)
  jsonObj [
    ("size", toString boardSize),
    ("start", posObj startPos),
    ("flag", posObj flagPos),
    ("walls", jsonArr wallCoords),
    ("transitions", jsonObj transitionEntries)
  ]

private def siteDataJson : String :=
  let totalTheorems := allExamples.foldl (fun acc r => acc + r.manifest.theorems.length) 0
  let verifiedTheorems := allExamples.foldl (fun acc r =>
    acc + (r.manifest.theorems.filter (·.verified)).length) 0
  jsonObj [
    ("project", jsonStr "lean-integration"),
    ("leanVersion", jsonStr Lean.versionString),
    ("pipelineCount", toString allExamples.length),
    ("theoremCount", toString totalTheorems),
    ("verifiedTheoremCount", toString verifiedTheorems),
    ("pipelines", jsonArr (allExamples.map pipelineBundleJson)),
    ("gridArenaBoard", gridArenaBoardJson)
  ]

def main : IO Unit := do
  let payload := siteDataJson
  IO.FS.createDirAll "docs/data"
  IO.FS.writeFile "docs/data/site-data.json" payload
  let js := "// Auto-generated by `lake exe integration-site` from Lean 4 kernel manifests.\n" ++
            "// DO NOT EDIT BY HAND — regenerate with: lake exe integration-site\n" ++
            "window.LEAN_INTEGRATION_SITE_DATA = " ++ payload ++ ";\n"
  IO.FS.writeFile "docs/data/site-data.js" js
  IO.println s!"Generated docs/data/site-data.json and docs/data/site-data.js ({payload.length} bytes, {allExamples.length} verified pipelines)."

end Examples.SiteGenerator

def main : IO Unit := Examples.SiteGenerator.main
