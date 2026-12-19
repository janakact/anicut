import Lean.Data.Json
import Integration.Compile.Manifest
import Integration.Compile.Reflect
import Examples.GridArena

/-!
# Bend 2 `#lab` Parity Example: Grid Arena — Single-Source Manifest (`Manifest.lean`)

Single source of truth compiling the stateful `gridArenaMachine` into the generic
multi-port Rust server & *Guóhuà* browser simulator with ZERO Rust or HTML changes.
-/

namespace Examples.GridArena

open Integration.Core
open Integration.Compile
open Integration.Compile.Reflect
open Lean (Json)

def gridArenaTopology : TopologyIR := {
  width := 1060
  height := 450
  nodes := [
    { id := "ga-in", kind := "source", x := 95, y := 250,
      title := "Player Move", subtitle := "up | down | left | right",
      description := "Interactive player action sent into the stateful 5×5 wrap-around grid machine (starts at (0,0), flag at (4,4))." },
    { id := "ga-wrap", kind := "stateful", x := 315, y := 250,
      title := "Torus Step", subtitle := "(x ± 1) mod 5, (y ± 1) mod 5",
      description := "Stateful position updater applying wrap-around edge transitions on the 5×5 arena." },
    { id := "ga-wall", kind := "filter", x := 545, y := 250,
      title := "Wall Guard", subtitle := "seals (3,4) (0,4) (4,3) (4,0)",
      description := "Collision check blocking all 4 wrap-around neighbors of the flag (4,4). Rejects wall moves and keeps the player in place." },
    { id := "ga-hit", kind := "sink", x := 760, y := 100, labelPos := "above", portId := "hitWall",
      title := "Hit Wall", subtitle := "hitWall",
      description := "Emitted whenever the agent bumps into a protective wall — including wrap-around attempts like left/up from (0,0)." },
    { id := "ga-goal", kind := "router", x := 760, y := 265,
      title := "Victory Check", subtitle := "pos == (4, 4)",
      description := "Checks Bend 2's `isWon` predicate. Proved unreachable (`you_cant_win`) for every possible sequence of moves." },
    { id := "ga-moved", kind := "sink", x := 965, y := 165, labelPos := "above", portId := "moved",
      title := "Moved", subtitle := "moved",
      description := "Emitted on every valid move across the 20 open cells of the wrap-around arena." },
    { id := "ga-win", kind := "sink", x := 965, y := 355, portId := "victory",
      title := "Victory (∅ Unreachable)", subtitle := "victory",
      description := "Mathematically proved unreachable (`gridArena_never_emits_victory`): this TCP port stays at 0 messages forever." }
  ]
  edges := [
    { id := "ge-1", src := "ga-in",   dst := "ga-wrap",  curveOffset := -14 },
    { id := "ge-2", src := "ga-wrap", dst := "ga-wall",  curveOffset := 14, label := "target pos" },
    { id := "ge-3", src := "ga-wall", dst := "ga-hit",   curveOffset := -32, label := "wall tile", portId := "hitWall" },
    { id := "ge-4", src := "ga-wall", dst := "ga-goal",  curveOffset := 14, label := "open tile" },
    { id := "ge-5", src := "ga-goal", dst := "ga-moved", curveOffset := -18, label := "pos ≠ (4,4)", portId := "moved" },
    { id := "ge-6", src := "ga-goal", dst := "ga-win",   curveOffset := 20, label := "impossible (∅)", portId := "victory" }
  ]
}

def compiledGridArena : CompiledMachine Move GameOutput :=
  { machine := gridArenaMachine, topology := gridArenaTopology }

theorem compiledGridArena_eq : compiledGridArena.machine = gridArenaMachine := rfl

def gridArenaManifest : PipelineManifest := {
  id := "grid-arena"
  title := "Unwinnable Wrap-Around Grid (Bend 2 #lab Parity)"
  subtitle := "Stateful Torus Game — Proving Bend's `you_cant_win` Law Inside Lean 4"
  description := "Models Bend 2's iconic #lab game as a stateful Lean 4 Machine on a 5×5 wrap-around grid (start (0,0), flag (4,4)). Even with wrap-around enabled, Lean proves no move sequence can ever reach the flag or emit a victory event."
  specFile := "Examples/GridArena/Spec.lean"
  isStateful := true
  inputTypeName := "Move"
  inputSchema := [
    { name := "move", label := "Action / Move", fieldType := .enum ["up", "down", "left", "right"], defaultValue := "right",
      description := "Move the agent 1 step on the 5×5 wrap-around grid" }
  ]
  ports := [
    { id := "moved",   label := "Moved", accent := "jade",
      description := "Valid transitions across the 20 open cells (including working wrap-around edges)." },
    { id := "hitWall", label := "Hit Wall", accent := "ochre",
      description := "Blocked collisions against the 4 protective walls sealing (4,4) on the torus." },
    { id := "victory", label := "Victory (Proved ∅)", accent := "plum",
      description := "Proved unreachable by `gridArena_never_emits_victory` — stays at 0 for all inputs." }
  ]
  topology := gridArenaTopology
  presets := [
    { label := "← Left (Try Wrap Bug!)",
      description := "From (0,0), wrapping left hits the protective wall at (4,0)",
      inputJson := "{\"move\":\"left\"}" },
    { label := "↑ Up (Try Wrap Bug!)",
      description := "From (0,0), wrapping up hits the protective wall at (0,4)",
      inputJson := "{\"move\":\"up\"}" },
    { label := "→ Right",
      description := "Step east across the open board",
      inputJson := "{\"move\":\"right\"}" },
    { label := "↓ Down",
      description := "Step south across the open board",
      inputJson := "{\"move\":\"down\"}" }
  ]
  sampleScenario := String.intercalate "\n" [
    "# 1. Try Bend 2's classic wrap-around cheat from (0,0): left -> (4,0) wall, up -> (0,4) wall",
    "{\"move\":\"left\"}",
    "{\"move\":\"up\"}",
    "# 2. Walk east to (1,0) and wrap north to (1,4) — wrap-around genuinely works!",
    "{\"move\":\"right\"}",
    "{\"move\":\"up\"}",
    "# 3. Walk east toward flag (4,4): (2,4) -> hits wall at (3,4)!",
    "{\"move\":\"right\"}",
    "{\"move\":\"right\"}",
    "# 4. Wrap south back to (2,0) and test southern approach",
    "{\"move\":\"down\"}"
  ]
  theorems := [
    kernelTheorem% Examples.GridArena.gridArena_you_cant_win
      "Bend 2 Law: `you_cant_win` (∀ moves)",
    kernelTheorem% Examples.GridArena.gridArena_never_emits_victory
      "Victory Egress Port Unreachable (∅)",
    kernelTheorem% Examples.GridArena.gridArena_always_in_bounds
      "In-Bounds Torus Safety (x < 5 ∧ y < 5)",
    kernelTheorem% Examples.GridArena.gridArena_conserves_moves
      "Move Conservation (1 Action → 1 Event)",
    kernelTheorem% Examples.GridArena.verifiedGridArena
      "Full Frozen Spec Witness (Spec.lean)"
  ]
}

private def moveFromString : String → Except String Move
  | "up"    => .ok .up
  | "down"  => .ok .down
  | "left"  => .ok .left
  | "right" => .ok .right
  | other   => .error s!"Unknown Move `{other}` (expected up|down|left|right)"

private def moveToStr : Move → String
  | .up    => "up"
  | .down  => "down"
  | .left  => "left"
  | .right => "right"

private def posToJson (p : Pos) : String :=
  jsonObj [("x", toString p.x), ("y", toString p.y)]

def decodeMove (raw : String) : Except String Move := do
  let j ← Json.parse raw
  let s ← j.getObjValAs? String "move"
  moveFromString s

def encodeGameOutput : GameOutput → RoutedOutput
  | .moved f t m =>
    { port := "moved"
      payload := jsonObj [
        ("kind", jsonStr "moved"),
        ("move", jsonStr (moveToStr m)),
        ("from", posToJson f),
        ("to", posToJson t)
      ]
      highlightNodes := ["ga-in", "ga-wrap", "ga-wall", "ga-goal", "ga-moved"]
      highlightEdges := ["ge-1", "ge-2", "ge-4", "ge-5"] }
  | .hitWall p att m =>
    { port := "hitWall"
      payload := jsonObj [
        ("kind", jsonStr "hitWall"),
        ("move", jsonStr (moveToStr m)),
        ("pos", posToJson p),
        ("blockedAt", posToJson att)
      ]
      highlightNodes := ["ga-in", "ga-wrap", "ga-wall", "ga-hit"]
      highlightEdges := ["ge-1", "ge-2", "ge-3"] }
  | .victory p =>
    { port := "victory"
      payload := jsonObj [
        ("kind", jsonStr "victory"),
        ("pos", posToJson p)
      ]
      highlightNodes := ["ga-in", "ga-wrap", "ga-wall", "ga-goal", "ga-win"]
      highlightEdges := ["ge-1", "ge-2", "ge-4", "ge-6"] }

def spawnGridArenaLive : Unit → LivePipeline := fun _ => {
  S := gridArenaMachine.State
  state := gridArenaMachine.init
  stepJson := fun s raw => do
    let m ← decodeMove raw
    let (s', outs) := gridArenaMachine.step s m
    return (s', outs.map encodeGameOutput)
  deliver := fun s _ => (s, [])
  drain := fun s => (s, [])
  inflight := fun _ => 0
  weightOf := fun s _ => s.x * 10 + s.y   -- encodes current (x, y) for quick inspection
}

def gridArenaRegistration : PipelineRegistration := {
  manifest := gridArenaManifest
  spawn := spawnGridArenaLive
}

end Examples.GridArena
