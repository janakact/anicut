import Integration.Core.Machine
import Integration.Core.Properties
import Integration.Components.Envelope
import Integration.Components.KeyedStore

/-!
# EIP Pattern 5: Aggregator (Class 6 — Stateful Correlation Coalgebra)

Accumulates correlated messages `Envelope K P` grouped by correlation key `K`
until `expectedCount` messages for a key have arrived, at which point it emits a
single `.completed k items` message and records `k` as completed.

Any late or duplicate message arriving for an already-completed key `k` is explicitly
routed to `.lateDuplicate msg` so that:
1. No group can ever complete more than once (`aggregator_no_duplicate_completion`).
2. Completed groups contain only messages with matching `corrId` (`aggregator_correlation_isolation`).
3. No message is ever silently dropped (`aggregator_conserves`).
-/

namespace Integration.Patterns

open Integration.Core
open Integration.Components

/-- Internal state of a correlation-keyed Aggregator. -/
structure AggregatorState (K P : Type) where
  pending : KVMap K (List (Envelope K P))
  completed : List K
  deriving Repr

/-- Explicit output of the Aggregator: either a completed group or an accounted late duplicate. -/
inductive AggregatorOutput (K P : Type) where
  | completed (corrId : K) (items : List (Envelope K P))
  | lateDuplicate (item : Envelope K P)
  deriving DecidableEq, Repr

/-- Extract the correlation keys of all `.completed` outputs in an output list. -/
def completedKeys {K P : Type} : List (AggregatorOutput K P) → List K
  | [] => []
  | .completed k _ :: rest => k :: completedKeys rest
  | .lateDuplicate _ :: rest => completedKeys rest

theorem completedKeys_append {K P : Type} (xs ys : List (AggregatorOutput K P)) :
    completedKeys (xs ++ ys) = completedKeys xs ++ completedKeys ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [completedKeys, ih]

/-- Information weight of an `AggregatorOutput` lifted from an envelope weight `μ`. -/
def aggregatorOutputWeight {K P : Type} (μ : Envelope K P → Nat) : AggregatorOutput K P → Nat
  | .completed _ items => listWeight μ items
  | .lateDuplicate item => μ item

/-- Information weight stored inside an `AggregatorState`. -/
def aggregatorStateWeight {K P : Type} (μ : Envelope K P → Nat) (s : AggregatorState K P) : Nat :=
  KVMap.weight (listWeight μ) s.pending

/--
Stateful correlation-keyed Aggregator completing each key once `expectedCount`
correlated messages have arrived.
-/
def aggregator (K P : Type) [DecidableEq K] (expectedCount : Nat) :
    Machine (Envelope K P) (AggregatorOutput K P) where
  State := AggregatorState K P
  init := { pending := [], completed := [] }
  step s msg :=
    if msg.corrId ∈ s.completed then
      (s, [.lateDuplicate msg])
    else
      let existing := (KVMap.lookup msg.corrId s.pending).getD []
      let updated := existing ++ [msg]
      if expectedCount ≤ updated.length then
        let pending' := (KVMap.take msg.corrId s.pending).2
        ({ pending := pending', completed := msg.corrId :: s.completed },
         [.completed msg.corrId updated])
      else
        let pending' := KVMap.upsert msg.corrId updated s.pending
        ({ pending := pending', completed := s.completed }, [])

/-! ### Property 1: Correlation Isolation & Exact Completion Size -/

/-- State invariant: every pending bucket under key `k` contains only envelopes with `corrId = k`. -/
def AggregatorCorrInv {K P : Type} (s : AggregatorState K P) : Prop :=
  KVMap.AllEntries (fun k items => ∀ e ∈ items, e.corrId = k) s.pending

theorem aggregator_corrInv {K P : Type} [DecidableEq K] (expectedCount : Nat) :
    Invariant (aggregator K P expectedCount) AggregatorCorrInv where
  init := by
    intro k v h
    simp [aggregator] at h
  step s msg hinv := by
    dsimp only [aggregator]
    split
    · exact hinv
    · split
      · exact KVMap.allEntries_take hinv msg.corrId
      · apply KVMap.allEntries_upsert hinv
        intro e he
        rcases List.mem_append.mp he with hold | hnew
        · cases hlook : KVMap.lookup msg.corrId s.pending with
          | none => simp [hlook] at hold
          | some prev =>
            simp only [hlook, Option.getD_some] at hold
            exact hinv msg.corrId prev (KVMap.lookup_mem hlook) e hold
        · simp only [List.mem_singleton] at hnew
          subst hnew
          rfl

/-- Every completed output contains only items with matching `corrId` and at least `expectedCount` items. -/
theorem aggregator_output_sound {K P : Type} [DecidableEq K] (expectedCount : Nat) :
    OutputPred (aggregator K P expectedCount) AggregatorCorrInv
      (fun out => match out with
        | .completed k items =>
            expectedCount ≤ items.length ∧ ∀ e ∈ items, e.corrId = k
        | .lateDuplicate _ => True) where
  inv := aggregator_corrInv expectedCount
  step_out s msg hinv o ho := by
    dsimp only [aggregator] at ho
    split at ho
    · simp only [List.mem_singleton] at ho
      subst ho
      trivial
    · split at ho
      · rename_i hlen
        simp only [List.mem_singleton] at ho
        subst ho
        refine ⟨hlen, ?_⟩
        intro e he
        rcases List.mem_append.mp he with hold | hnew
        · cases hlook : KVMap.lookup msg.corrId s.pending with
          | none => simp [hlook] at hold
          | some prev =>
            simp only [hlook, Option.getD_some] at hold
            exact hinv msg.corrId prev (KVMap.lookup_mem hlook) e hold
        · simp only [List.mem_singleton] at hnew
          subst hnew
          rfl
      · simp at ho

/-- Trace-level correlation isolation: completed groups never mix responses from distinct keys. -/
theorem aggregator_correlation_isolation {K P : Type} [DecidableEq K] (expectedCount : Nat)
    (xs : List (Envelope K P)) (k : K) (items : List (Envelope K P))
    (h : AggregatorOutput.completed k items ∈ ((aggregator K P expectedCount).trace xs).2) :
    expectedCount ≤ items.length ∧ ∀ e ∈ items, e.corrId = k :=
  (aggregator_output_sound expectedCount).trace xs (.completed k items) h

/-! ### Property 2: No Duplicate Completion -/

/-- Helper inductive invariant over `runList` proving keys complete at most once. -/
theorem aggregator_runList_completed_nodup {K P : Type} [DecidableEq K] (expectedCount : Nat)
    (s : AggregatorState K P) (xs : List (Envelope K P)) :
    let res := (aggregator K P expectedCount).runList s xs
    (completedKeys res.2).Nodup ∧
    (∀ k ∈ completedKeys res.2, k ∉ s.completed) ∧
    (∀ k ∈ s.completed, k ∈ res.1.completed) ∧
    (∀ k ∈ completedKeys res.2, k ∈ res.1.completed) := by
  induction xs generalizing s with
  | nil =>
    refine ⟨List.nodup_nil, ?_, ?_, ?_⟩
    · intro k hk; simp [Machine.runList, completedKeys] at hk
    · intro k hk; exact hk
    · intro k hk; simp [Machine.runList, completedKeys] at hk
  | cons msg rest ih =>
    have hrun : (aggregator K P expectedCount).runList s (msg :: rest) =
        let p := (aggregator K P expectedCount).step s msg
        let q := (aggregator K P expectedCount).runList p.1 rest
        (q.1, p.2 ++ q.2) := rfl
    dsimp only
    rw [hrun]
    dsimp only
    rw [completedKeys_append]
    by_cases hmem : msg.corrId ∈ s.completed
    · have hstep : (aggregator K P expectedCount).step s msg = (s, [.lateDuplicate msg]) := by
        simp [aggregator, hmem]
      rw [hstep]
      simpa [completedKeys] using ih s
    · let existing := (KVMap.lookup msg.corrId s.pending).getD []
      let updated := existing ++ [msg]
      by_cases hlen : expectedCount ≤ updated.length
      · let s₁ : AggregatorState K P :=
          { pending := (KVMap.take msg.corrId s.pending).2,
            completed := msg.corrId :: s.completed }
        have hstep : (aggregator K P expectedCount).step s msg =
            (s₁, [.completed msg.corrId updated]) := by
          simp only [aggregator, hmem, ↓reduceIte]
          change (if expectedCount ≤ updated.length then (s₁, [AggregatorOutput.completed msg.corrId updated]) else _) = _
          simp only [hlen, ↓reduceIte]
        rw [hstep]
        dsimp only
        have ⟨hnodup, hfresh, hmono, hrec⟩ := ih s₁
        simp only [completedKeys, List.singleton_append]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨?_, hnodup⟩
          intro hdup
          have hnot := hfresh msg.corrId hdup
          exact hnot (List.Mem.head s.completed)
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | htail
          · exact hmem
          · have hnot := hfresh k htail
            intro hin
            exact hnot (List.Mem.tail _ hin)
        · intro k hk
          exact hmono k (List.Mem.tail _ hk)
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | htail
          · exact hmono msg.corrId (List.Mem.head s.completed)
          · exact hrec k htail
      · let s₁ : AggregatorState K P :=
          { pending := KVMap.upsert msg.corrId updated s.pending,
            completed := s.completed }
        have hstep : (aggregator K P expectedCount).step s msg = (s₁, []) := by
          simp only [aggregator, hmem, ↓reduceIte]
          change (if expectedCount ≤ updated.length then _ else (s₁, [])) = _
          simp only [hlen, ↓reduceIte]
        rw [hstep]
        simpa [completedKeys, s₁] using ih s₁

/-- Trace-level theorem: across ANY input trace, every correlation key completes at most once. -/
theorem aggregator_no_duplicate_completion {K P : Type} [DecidableEq K] (expectedCount : Nat)
    (xs : List (Envelope K P)) :
    (completedKeys ((aggregator K P expectedCount).trace xs).2).Nodup :=
  (aggregator_runList_completed_nodup expectedCount { pending := [], completed := [] } xs).1

/-! ### Property 3: Strict Information Conservation ("No Information Is Ever Lost") -/

/--
For ANY envelope weight function `μ : Envelope K P → Nat`, the Aggregator strictly conserves `μ`:
every incoming message is accounted for either in `pending`, in a `.completed` group,
or as an explicit `.lateDuplicate`.
-/
theorem aggregator_conserves {K P : Type} [DecidableEq K] (expectedCount : Nat)
    (μ : Envelope K P → Nat) :
    Conserves (aggregator K P expectedCount)
      μ
      (aggregatorStateWeight μ)
      (aggregatorOutputWeight μ) where
  step_conserves s msg := by
    by_cases hmem : msg.corrId ∈ s.completed
    · have hstep : (aggregator K P expectedCount).step s msg = (s, [.lateDuplicate msg]) := by
        simp [aggregator, hmem]
      rw [hstep]
      simp [aggregatorOutputWeight, listWeight]
    · let existing := (KVMap.lookup msg.corrId s.pending).getD []
      let updated := existing ++ [msg]
      have hupdW : listWeight μ updated = listWeight μ existing + μ msg := by
        simp [updated, listWeight]
      by_cases hlen : expectedCount ≤ updated.length
      · let s₁ : AggregatorState K P :=
          { pending := (KVMap.take msg.corrId s.pending).2,
            completed := msg.corrId :: s.completed }
        have hstep : (aggregator K P expectedCount).step s msg =
            (s₁, [.completed msg.corrId updated]) := by
          simp only [aggregator, hmem, ↓reduceIte]
          change (if expectedCount ≤ updated.length then
            (s₁, [AggregatorOutput.completed msg.corrId updated]) else _) = _
          simp only [hlen, ↓reduceIte]
        rw [hstep]
        dsimp only [s₁, aggregatorStateWeight, aggregatorOutputWeight, listWeight_cons, listWeight_nil]
        cases hlook : KVMap.lookup msg.corrId s.pending with
        | none =>
          have hex : existing = [] := by simp [existing, hlook]
          have htake := KVMap.weight_take_none (listWeight μ) msg.corrId s.pending hlook
          rw [hex, listWeight_nil] at hupdW
          omega
        | some prev =>
          have hex : existing = prev := by simp [existing, hlook]
          have htake := KVMap.weight_take_some (listWeight μ) msg.corrId prev s.pending hlook
          rw [hex] at hupdW
          omega
      · let s₁ : AggregatorState K P :=
          { pending := KVMap.upsert msg.corrId updated s.pending,
            completed := s.completed }
        have hstep : (aggregator K P expectedCount).step s msg = (s₁, []) := by
          simp only [aggregator, hmem, ↓reduceIte]
          change (if expectedCount ≤ updated.length then _ else (s₁, [])) = _
          simp only [hlen, ↓reduceIte]
        rw [hstep]
        dsimp only [s₁, aggregatorStateWeight, listWeight_nil]
        cases hlook : KVMap.lookup msg.corrId s.pending with
        | none =>
          have hex : existing = [] := by simp [existing, hlook]
          have hup := KVMap.weight_upsert_none (listWeight μ) msg.corrId updated s.pending hlook
          rw [hex, listWeight_nil] at hupdW
          omega
        | some prev =>
          have hex : existing = prev := by simp [existing, hlook]
          have hup := KVMap.weight_upsert_some (listWeight μ) msg.corrId prev updated s.pending hlook
          rw [hex] at hupdW
          omega

end Integration.Patterns
