import Examples.GridArena.Spec

/-!
# Bend 2 `#lab` Parity Example: Unwinnable Wrap-Around Grid Game — Implementation (`Pipeline.lean`)

**AGENT-EDITABLE IMPLEMENTATION.**
Implements the 5×5 wrap-around torus grid game as a stateful `Machine Move GameOutput`.

Notice why naive walls fail under wrap-around:
- Blocking only `(3, 4)` and `(4, 3)` lets a player at `(0, 0)` wrap `left → (4, 0)`
  and `up → (4, 4)` to reach the flag!
- To satisfy `you_cant_win` with wrap-around edges enabled, the wall layout seals all
  four toroidal neighbors of the flag `(4, 4)`:
  `{(3, 4), (0, 4), (4, 3), (4, 0)}`, leaving 20 open playable cells with working wrap-around.
-/

namespace Examples.GridArena

open Integration.Core

/-- Toroidal wrap-around step on the 5×5 grid. -/
def wrapStep (p : Pos) (m : Move) : Pos :=
  match m with
  | .up    => ⟨p.x, (p.y + (boardSize - 1)) % boardSize⟩
  | .down  => ⟨p.x, (p.y + 1) % boardSize⟩
  | .left  => ⟨(p.x + (boardSize - 1)) % boardSize, p.y⟩
  | .right => ⟨(p.x + 1) % boardSize, p.y⟩

/--
Protective wall tiles sealing all 4 wrap-around neighbors of `flagPos = (4, 4)`:
- `(3, 4)` (west of flag)
- `(0, 4)` (east wrap-around neighbor of flag)
- `(4, 3)` (north of flag)
- `(4, 0)` (south wrap-around neighbor of flag)
-/
def isWall (p : Pos) : Bool :=
  p == ⟨3, 4⟩ || p == ⟨0, 4⟩ || p == ⟨4, 3⟩ || p == ⟨4, 0⟩

/-- Single stateful transition step for the interactive Grid Arena game. -/
def gridStep (p : Pos) (m : Move) : Pos × List GameOutput :=
  let target := wrapStep p m
  if isWall target then
    (p, [.hitWall p target m])
  else if isWon target then
    (target, [.victory target])
  else
    (target, [.moved p target m])

/-- Complete stateful game expressed directly as an `Integration.Core.Machine`. -/
def gridArenaMachine : Machine Move GameOutput where
  State := Pos
  init  := startPos
  step  := gridStep

end Examples.GridArena
