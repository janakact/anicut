import Examples.GridArena.Pipeline

/-!
# Bend 2 `#lab` Parity Example — Formal Proofs (`Proofs.lean`)

**AGENT-EDITABLE PROOFS.** Discharges every frozen law in `Examples.GridArena.Spec`
(`VerifiedGridArena`), including Bend 2's iconic `you_cant_win` theorem over ALL
possible `List Move` sequences on the wrap-around torus grid.
-/

namespace Examples.GridArena

open Integration.Core

/-! ### Core Inductive Invariant: Player Stays In-Bounds, Off Walls, and Off the Flag -/

/-- Reachable safe-position invariant on the 5×5 wrap-around arena. -/
def SafePos (p : Pos) : Prop :=
  p.x < boardSize ∧ p.y < boardSize ∧ p ≠ flagPos ∧ isWall p = false

/-- Key geometric lemma: no non-wall in-bounds tile can wrap-step onto `flagPos = (4, 4)`. -/
theorem wrapStep_ne_flag_of_safe (p : Pos) (m : Move) (hp : SafePos p) :
    wrapStep p m ≠ flagPos := by
  rcases p with ⟨x, y⟩
  rcases hp with ⟨hx, hy, hne, hnotwall⟩
  intro heq
  cases m <;>
    simp [wrapStep, boardSize, flagPos, isWall] at heq hnotwall hx hy ⊢ <;>
    omega

/-- Toroidal wrap-around always keeps coordinates strictly within `0..4`. -/
theorem wrapStep_in_bounds (p : Pos) (m : Move) (hx : p.x < boardSize) (hy : p.y < boardSize) :
    (wrapStep p m).x < boardSize ∧ (wrapStep p m).y < boardSize := by
  cases m <;> simp [wrapStep, boardSize] at hx hy ⊢ <;> omega

/-- Inductive invariant: `SafePos` holds at `startPos` and is preserved by every `Move`. -/
theorem gridArena_safe_inv : Invariant gridArenaMachine SafePos where
  init := by
    change SafePos startPos
    refine ⟨by decide, by decide, by decide, by decide⟩
  step := fun p m hp => by
    have hneFlag := wrapStep_ne_flag_of_safe p m hp
    have hb := wrapStep_in_bounds p m hp.1 hp.2.1
    change SafePos (gridStep p m).1
    unfold gridStep
    by_cases hw : isWall (wrapStep p m) = true
    · simp only [hw, ↓reduceIte]
      exact hp
    · have hwf : isWall (wrapStep p m) = false := by
        cases h : isWall (wrapStep p m)
        · rfl
        · exact absurd h hw
      have hnotwon : isWon (wrapStep p m) = false := by
        simp [isWon, hneFlag]
      simp only [hwf, hnotwon, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hb.1, hb.2, hneFlag, hwf⟩

/-! ### Discharging the Frozen Laws of `Spec.lean` -/

/-- Exact Bend 2 `#lab` law (`you_cant_win`): no finite move sequence can ever reach the
    goal flag `(4, 4)` — even with toroidal wrap-around edges enabled. -/
theorem gridArena_you_cant_win (moves : List Move) :
    isWon (gridArenaMachine.trace moves).1 = false := by
  have hs : SafePos (gridArenaMachine.trace moves).1 :=
    gridArena_safe_inv.runList gridArena_safe_inv.init moves
  simp [isWon, hs.2.2.1]

/-- Output safety: `GameOutput.victory` can never be emitted on any move trace. -/
theorem gridArena_never_emits_victory (moves : List Move) (p : Pos) :
    GameOutput.victory p ∉ (gridArenaMachine.trace moves).2 := by
  have hOut : OutputPred gridArenaMachine SafePos (fun out => ∀ q, out ≠ GameOutput.victory q) := {
    inv := gridArena_safe_inv
    step_out := fun s m hs out hout => by
      have hneFlag := wrapStep_ne_flag_of_safe s m hs
      have hnotwon : isWon (wrapStep s m) = false := by simp [isWon, hneFlag]
      change out ∈ (gridStep s m).2 at hout
      unfold gridStep at hout
      by_cases hw : isWall (wrapStep s m) = true
      · simp only [hw, ↓reduceIte, List.mem_singleton] at hout
        subst hout
        intro q h; cases h
      · simp only [hw, hnotwon, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hout
        subst hout
        intro q h; cases h
  }
  intro hmem
  exact hOut.trace moves (GameOutput.victory p) hmem p rfl

/-- Spatial boundary safety: the player remains inside the 5×5 grid on every trace. -/
theorem gridArena_always_in_bounds (moves : List Move) :
    (gridArenaMachine.trace moves).1.x < boardSize ∧
    (gridArenaMachine.trace moves).1.y < boardSize := by
  have hs : SafePos (gridArenaMachine.trace moves).1 :=
    gridArena_safe_inv.runList gridArena_safe_inv.init moves
  exact ⟨hs.1, hs.2.1⟩

/-- Move conservation: every player action produces exactly one observable event
    (`moved` or `hitWall`), never silently disappearing. -/
theorem gridArena_conserves_moves :
    Conserves gridArenaMachine (fun _ => 1) (fun _ => 0) (fun _ => 1) where
  step_conserves := fun p m => by
    change 0 + 1 = 0 + listWeight (fun _ => 1) (gridStep p m).2
    unfold gridStep
    by_cases hw : isWall (wrapStep p m) = true
    · simp [hw]
    · by_cases hwon : isWon (wrapStep p m) = true
      · simp [hw, hwon]
      · simp [hw, hwon]

/-! ### Contract Witness (Discharges `Spec.lean`) -/

/-- Certified witness proving `gridArenaMachine` satisfies every Bend-2 law in `VerifiedGridArena`. -/
def verifiedGridArena : VerifiedGridArena where
  game := gridArenaMachine
  playerPos := id
  you_cant_win := gridArena_you_cant_win
  never_emits_victory := gridArena_never_emits_victory
  always_in_bounds := gridArena_always_in_bounds
  conserves_moves := gridArena_conserves_moves

end Examples.GridArena
