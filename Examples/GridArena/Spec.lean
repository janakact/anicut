import Integration.Core.Machine
import Integration.Core.Properties

/-!
# Bend 2 `#lab` Parity Example: Unwinnable Wrap-Around Grid Game — Frozen Specification (`Spec.lean`)

**HUMAN-OWNED CONTRACT.** Models the iconic Bend 2 (`bend-lang.com/#lab`) interactive
grid-game law (`you_cant_win`):
- A player moves (`up`, `down`, `left`, `right`) on a 5×5 wrap-around grid starting at `(0, 0)`.
- A goal flag sits at `(4, 4)`.
- **Frozen Law (`you_cant_win`):** No matter what finite sequence of moves the player
  sends — even exploiting wrap-around edges — the player can **never** reach the flag
  and `victory` can **never** be emitted.
- **Collision & Conservation Laws:** Every move emits exactly one event (`moved`, `hitWall`,
  or `victory`), and the player never steps onto a wall tile or out of bounds.

AI agents must NOT edit this file without explicit human approval; they must build the
stateful game `Machine` in `Pipeline.lean` and prove `VerifiedGridArena` in `Proofs.lean`.
-/

namespace Examples.GridArena

open Integration.Core

/-! ### Domain Types -/

/-- Cardinal actions sent by a player or agent into the stateful game machine. -/
inductive Move where
  | up
  | down
  | left
  | right
  deriving DecidableEq, Repr

/-- Discrete coordinates on the 5×5 wrap-around arena (`0 ≤ x < 5`, `0 ≤ y < 5`). -/
structure Pos where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr

/-- Grid dimension, starting square, and unreachable goal flag. -/
def boardSize : Nat := 5
def startPos : Pos := ⟨0, 0⟩
def flagPos : Pos := ⟨4, 4⟩

/-- Predicate matching Bend 2's `is_won(board)`. -/
def isWon (p : Pos) : Bool :=
  decide (p = flagPos)

/-- Tagged egress events emitted by the game machine on every player action. -/
inductive GameOutput where
  | moved (fromPos toPos : Pos) (move : Move)
  | hitWall (pos attempted : Pos) (move : Move)
  | victory (pos : Pos)
  deriving DecidableEq, Repr

/-! ### Frozen Verification Contract (Bend 2 `LAWS.bend` Equivalent) -/

/--
Specification contract that any implementation of the Grid Arena game must prove
over ALL possible move sequences (`List Move`).
-/
structure VerifiedGridArena where
  /-- Executable stateful game machine (`State` tracks the player's current position). -/
  game : Machine Move GameOutput

  /-- Read the player's observable position from machine state. -/
  playerPos : game.State → Pos

  /--
  **Law 1 (`you_cant_win` — Exact Bend 2 `#lab` Law):**
  For EVERY sequence of moves `moves : List Move` replayed from `game.init`,
  `isWon (playerPos finalState) = false`.
  -/
  you_cant_win :
    ∀ (moves : List Move), isWon (playerPos (game.trace moves).1) = false

  /--
  **Law 2 (Victory Egress Unreachable):**
  No sequence of moves can EVER emit a `GameOutput.victory` event.
  -/
  never_emits_victory :
    ∀ (moves : List Move) (p : Pos),
      GameOutput.victory p ∉ (game.trace moves).2

  /--
  **Law 3 (In-Bounds Safety):**
  The player always remains strictly inside the 5×5 board (`x < 5 ∧ y < 5`).
  -/
  always_in_bounds :
    ∀ (moves : List Move),
      (playerPos (game.trace moves).1).x < boardSize ∧
      (playerPos (game.trace moves).1).y < boardSize

  /--
  **Law 4 (Move Conservation):**
  Every player move produces exactly one observable output (`moved` or `hitWall`, zero loss).
  -/
  conserves_moves :
    Conserves game (fun _ => 1) (fun _ => 0) (fun _ => 1)

end Examples.GridArena
