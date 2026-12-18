import Integration.Core.Machine
import Integration.Core.Properties

/-!
# EIP Pattern 2: Message Filter (Class 3 — Exclusive Choice Morphism)

Evaluates a predicate `pred : M → Bool` on each incoming message.
To preserve **information conservation** (no silent message loss), the primary filter
explicitly tags every message as either `accepted` or `discarded`.

A `lossyFilter` variant that drops failing messages is also included as a negative
example to prove that silent dropping violates conservation.
-/

namespace Integration.Patterns

open Integration.Core

/-- Explicit outcome of a Message Filter so discarded messages remain accountable. -/
inductive FilterOutcome (M : Type) where
  | accepted (msg : M)
  | discarded (msg : M)
  deriving DecidableEq, Repr

/-- Extract the underlying message from either filter outcome. -/
def FilterOutcome.message {M : Type} : FilterOutcome M → M
  | .accepted m => m
  | .discarded m => m

/-- Lossless Message Filter: partitions incoming messages into `accepted` vs. `discarded`. -/
def messageFilter {M : Type} (pred : M → Bool) : Machine M (FilterOutcome M) :=
  Machine.lift (fun m => if pred m then .accepted m else .discarded m)

/-- Safety: every emitted outcome faithfully reflects `pred`. -/
theorem messageFilter_sound {M : Type} (pred : M → Bool) :
    OutputPred (messageFilter pred) (fun _ => True)
      (fun out => match out with
        | .accepted m => pred m = true
        | .discarded m => pred m = false) where
  inv := Invariant.trivial _
  step_out _ m _ o ho := by
    change o ∈ [if pred m then FilterOutcome.accepted m else FilterOutcome.discarded m] at ho
    rw [List.mem_singleton] at ho
    subst ho
    cases hp : pred m <;> simp [hp]

/-- Corollary on traces: all accepted outputs satisfy `pred m = true`. -/
theorem messageFilter_accepted_trace {M : Type} (pred : M → Bool) (xs : List M) (m : M)
    (h : FilterOutcome.accepted m ∈ ((messageFilter pred).trace xs).2) :
    pred m = true :=
  (messageFilter_sound pred).trace xs (.accepted m) h

/-- Corollary on traces: all discarded outputs satisfy `pred m = false`. -/
theorem messageFilter_discarded_trace {M : Type} (pred : M → Bool) (xs : List M) (m : M)
    (h : FilterOutcome.discarded m ∈ ((messageFilter pred).trace xs).2) :
    pred m = false :=
  (messageFilter_sound pred).trace xs (.discarded m) h

/-- Information conservation: for ANY weight `μ : M → Nat`, no message ever vanishes. -/
theorem messageFilter_conserves {M : Type} (pred : M → Bool) (μ : M → Nat) :
    Conserves (messageFilter pred) μ (fun _ => 0) (fun out => μ out.message) :=
  Conserves.lift
    (fun m => if pred m then FilterOutcome.accepted m else FilterOutcome.discarded m)
    μ
    (fun out => μ out.message)
    (fun m => by cases pred m <;> rfl)

/-! ### Negative Example: Silent-Drop Filter Violates Conservation -/

/-- A lossy filter that silently drops messages failing `pred`. -/
def lossyFilter {M : Type} (pred : M → Bool) : Machine M M :=
  Machine.liftMany (fun m => if pred m then [m] else [])

/-- Whenever any message fails `pred` and has positive weight, `lossyFilter` CANNOT conserve `μ`. -/
theorem lossyFilter_not_conserves {M : Type} (pred : M → Bool) (μ : M → Nat)
    (m : M) (hfail : pred m = false) (hpos : 0 < μ m) :
    ¬ Conserves (lossyFilter pred) μ (fun _ => 0) μ := by
  intro hc
  have hstep := hc.step_conserves () m
  change 0 + μ m = 0 + listWeight μ (if pred m then [m] else []) at hstep
  rw [hfail] at hstep
  simp at hstep
  omega

end Integration.Patterns
