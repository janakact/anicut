import Integration.Core.Machine
import Integration.Core.Properties
import Integration.Components.Envelope
import Integration.Patterns.Translator
import Integration.Patterns.Aggregator

/-!
# EIP Pattern 6: Scatter-Gather (Class 7 — Composed Orchestrated Network)

Assembles an end-to-end asynchronous Scatter-Gather integration **purely by composing**
reusable components from the library:
- **Scatter (Fan-out):** `Machine.liftMany` dispatching each request to Service A and Service B.
- **Service A & Service B:** `envelopeTranslator svcA ⊕ₘ envelopeTranslator svcB`.
- **Correlated Gather:** `aggregator K (RespA ⊕ RespB) 2`.
- **Asynchronous Network & Reordering:** `Machine.loopScheduled`.

Verifies three end-to-end properties across ALL concurrent request interleavings
and arbitrary message delivery orders:
1. **Information Conservation (`scatterGather_conserves_key`)**: proved purely by composing
   the conservation theorems of `envelopeTranslator`, `aggregator`, and `loopScheduled`.
2. **Correlation Isolation (`scatterGather_correlation_isolation`)**: replies from distinct
   concurrent requests can never be mixed.
3. **No Duplicate Completion (`scatterGather_no_duplicate_completion`)**: each correlation key
   completes at most once even under duplicate reply injection.
-/

namespace Integration.Patterns

open Integration.Core
open Integration.Components

/-- Internal in-flight messages flowing through the asynchronous Scatter-Gather network. -/
inductive SGInternal (K Req RespA RespB : Type) where
  | toServiceA (req : Envelope K Req)
  | toServiceB (req : Envelope K Req)
  | toAggregator (resp : Envelope K (RespA ⊕ RespB))
  deriving DecidableEq, Repr

/-- External events driving the Scatter-Gather integration. -/
abbrev SGInput (K Req : Type) := Envelope K Req ⊕ Nat

/-- Output events emitted by the Scatter-Gather integration. -/
abbrev SGOutput (K RespA RespB : Type) := AggregatorOutput K (RespA ⊕ RespB)

/-- Extract the correlation key from any internal in-flight message. -/
def SGInternal.corrId {K Req RespA RespB : Type} : SGInternal K Req RespA RespB → K
  | .toServiceA req => req.corrId
  | .toServiceB req => req.corrId
  | .toAggregator resp => resp.corrId

/--
Fan-out / Scatter component (Class 4 multi-output morphism):
duplicates a request into two branch dispatches (`toServiceA` and `toServiceB`).
-/
def scatterDispatch (K Req RespA RespB : Type) :
    Machine (Envelope K Req) (SGInternal K Req RespA RespB) :=
  Machine.liftMany (fun req => [.toServiceA req, .toServiceB req])

/--
Parallel service layer composed via `⊕ₘ` from two `envelopeTranslator`s:
executes Service A and Service B independently while preserving correlation IDs.
-/
def parallelServices {K Req RespA RespB : Type} (svcA : Req → RespA) (svcB : Req → RespB) :
    Machine (Envelope K Req ⊕ Envelope K Req) (Envelope K RespA ⊕ Envelope K RespB) :=
  envelopeTranslator svcA ⊕ₘ envelopeTranslator svcB

/-- Tag a branch response into a unified correlated reply envelope. -/
def tagServiceReply {K RespA RespB : Type} :
    Envelope K RespA ⊕ Envelope K RespB → Envelope K (RespA ⊕ RespB)
  | .inl eA => { corrId := eA.corrId, payload := .inl eA.payload }
  | .inr eB => { corrId := eB.corrId, payload := .inr eB.payload }

/--
Inner body of Scatter-Gather before closing the asynchronous feedback loop.
Built compositionally out of:
- `scatterDispatch` (external requests)
- `parallelServices svcA svcB >>> Machine.lift tagServiceReply` (service invocation)
- `aggregator K (RespA ⊕ RespB) 2` (correlated gather)
-/
def scatterGatherBody {K Req RespA RespB : Type} [DecidableEq K]
    (svcA : Req → RespA) (svcB : Req → RespB) :
    Machine (Envelope K Req ⊕ SGInternal K Req RespA RespB)
            (SGOutput K RespA RespB ⊕ SGInternal K Req RespA RespB) :=
  let servicesAndTag :=
    (parallelServices (K := K) svcA svcB >>> Machine.lift tagServiceReply).dimap
      (fun x : Envelope K Req ⊕ Envelope K Req => x)
      (fun resp => Sum.inr (SGInternal.toAggregator resp))
  let gather :=
    (aggregator K (RespA ⊕ RespB) 2).dimap
      (fun x : Envelope K (RespA ⊕ RespB) => x)
      (fun out => Sum.inl out)
  let internalHandlers :=
    (servicesAndTag ⊕ₘ gather).dimap
      (fun msg : SGInternal K Req RespA RespB =>
        match msg with
        | .toServiceA req => Sum.inl (Sum.inl req)
        | .toServiceB req => Sum.inl (Sum.inr req)
        | .toAggregator resp => Sum.inr resp)
      (fun out => Sum.elim id id out)
  let scatterPort :=
    (scatterDispatch K Req RespA RespB).dimap id Sum.inr
  (scatterPort ⊕ₘ internalHandlers).dimap id (Sum.elim id id)

/--
Full composed Scatter-Gather integration over an explicit asynchronous reordering buffer.
- `Sum.inl req`: submit a new client request `Envelope K Req`.
- `Sum.inr idx`: deliver the `idx`-th in-flight internal message (to Service A, Service B, or Aggregator).
-/
def scatterGather {K Req RespA RespB : Type} [DecidableEq K]
    (svcA : Req → RespA) (svcB : Req → RespB) :
    Machine (SGInput K Req) (SGOutput K RespA RespB) :=
  (scatterGatherBody svcA svcB).loopScheduled

/-! ### Compositional Proof 1: Information Conservation per Correlation Key -/

/-- Key indicator weight on internal in-flight messages (`1` if matching `target`, else `0`). -/
def sgInternalKeyWeight {K Req RespA RespB : Type} [BEq K] (target : K)
    (m : SGInternal K Req RespA RespB) : Nat :=
  keyIndicator target m.corrId

/-- Key indicator weight on external inputs: each request for `target` spawns 2 branch tasks. -/
def sgInputKeyWeight {K Req : Type} [BEq K] (target : K) : SGInput K Req → Nat
  | .inl req => 2 * envelopeKeyWeight target req
  | .inr _ => 0

/-- Key indicator weight on outputs (counts all items belonging to `target`). -/
def sgOutputKeyWeight {K RespA RespB : Type} [BEq K] (target : K) :
    SGOutput K RespA RespB → Nat :=
  aggregatorOutputWeight (envelopeKeyWeight target)

/-- Key indicator weight stored inside the Scatter-Gather body state. -/
def sgBodyStateKeyWeight {K Req RespA RespB : Type} [DecidableEq K] [BEq K]
    (svcA : Req → RespA) (svcB : Req → RespB) (target : K)
    (s : (scatterGatherBody (K := K) svcA svcB).State) : Nat :=
  aggregatorStateWeight (envelopeKeyWeight target) s.2.2

/-- Key indicator weight stored across the full Scatter-Gather state (aggregator + in-flight buffer). -/
def sgStateKeyWeight {K Req RespA RespB : Type} [DecidableEq K] [BEq K]
    (svcA : Req → RespA) (svcB : Req → RespB) (target : K)
    (s : (scatterGather (K := K) svcA svcB).State) : Nat :=
  sgBodyStateKeyWeight svcA svcB target s.1 + listWeight (sgInternalKeyWeight target) s.2

/-- The Scatter-Gather inner body conserves every correlation key `target` compositionally. -/
theorem scatterGatherBody_conserves_key {K Req RespA RespB : Type} [DecidableEq K] [BEq K]
    (svcA : Req → RespA) (svcB : Req → RespB) (target : K) :
    Conserves (scatterGatherBody (K := K) svcA svcB)
      (Sum.elim (fun req => 2 * envelopeKeyWeight target req) (sgInternalKeyWeight target))
      (sgBodyStateKeyWeight svcA svcB target)
      (Sum.elim (sgOutputKeyWeight target) (sgInternalKeyWeight target)) := by
  have hScatter : Conserves (scatterDispatch K Req RespA RespB)
      (fun req => 2 * envelopeKeyWeight target req)
      (fun _ => 0)
      (sgInternalKeyWeight target) := by
    apply Conserves.liftMany
    intro req
    simp [listWeight, sgInternalKeyWeight, SGInternal.corrId, envelopeKeyWeight]
    omega
  let toOut : SGInternal K Req RespA RespB → SGOutput K RespA RespB ⊕ SGInternal K Req RespA RespB :=
    Sum.inr
  let fromAgg : SGOutput K RespA RespB → SGOutput K RespA RespB ⊕ SGInternal K Req RespA RespB :=
    Sum.inl
  let outW : SGOutput K RespA RespB ⊕ SGInternal K Req RespA RespB → Nat :=
    Sum.elim (sgOutputKeyWeight target) (sgInternalKeyWeight target)
  have hScatterPort :
      Conserves ((scatterDispatch K Req RespA RespB).dimap id toOut)
        (fun req => 2 * envelopeKeyWeight target req)
        (fun _ => 0)
        outW :=
    Conserves.dimap id toOut hScatter (fun _ => rfl) (fun _ => rfl)
  have hPar : Conserves (parallelServices (K := K) svcA svcB)
      (Sum.elim (envelopeKeyWeight target) (envelopeKeyWeight target))
      (fun _ => 0 + 0)
      (Sum.elim (envelopeKeyWeight target) (envelopeKeyWeight target)) :=
    Conserves.sum (envelopeTranslator_conserves_key svcA target)
                  (envelopeTranslator_conserves_key svcB target)
  have hTag : Conserves (Machine.lift (tagServiceReply (K := K) (RespA := RespA) (RespB := RespB)))
      (Sum.elim (envelopeKeyWeight target) (envelopeKeyWeight target))
      (fun _ => 0)
      (envelopeKeyWeight target) := by
    apply Conserves.lift
    intro x
    cases x <;> rfl
  have hSvcTag :
      Conserves
        ((parallelServices (K := K) svcA svcB >>> Machine.lift tagServiceReply).dimap
          id (fun resp => toOut (SGInternal.toAggregator resp)))
        (Sum.elim (envelopeKeyWeight target) (envelopeKeyWeight target))
        (fun _ => 0 + 0 + 0)
        outW :=
    Conserves.dimap id (fun resp => toOut (SGInternal.toAggregator resp))
      (Conserves.seq hPar hTag) (fun _ => rfl) (fun _ => rfl)
  have hGather :
      Conserves
        ((aggregator K (RespA ⊕ RespB) 2).dimap id fromAgg)
        (envelopeKeyWeight target)
        (aggregatorStateWeight (envelopeKeyWeight target))
        outW :=
    Conserves.dimap id fromAgg
      (aggregator_conserves (K := K) (P := RespA ⊕ RespB) 2 (envelopeKeyWeight target))
      (fun _ => rfl) (fun _ => rfl)
  have hHandlers :
      Conserves
        ((((parallelServices (K := K) svcA svcB >>> Machine.lift tagServiceReply).dimap
            id (fun resp => toOut (SGInternal.toAggregator resp))) ⊕ₘ
          ((aggregator K (RespA ⊕ RespB) 2).dimap id fromAgg)).dimap
          (fun msg : SGInternal K Req RespA RespB =>
            match msg with
            | .toServiceA req => Sum.inl (Sum.inl req)
            | .toServiceB req => Sum.inl (Sum.inr req)
            | .toAggregator resp => Sum.inr resp)
          (Sum.elim id id))
        (sgInternalKeyWeight target)
        (fun s => (0 + 0 + 0) + aggregatorStateWeight (envelopeKeyWeight target) s.2)
        outW :=
    Conserves.dimap
      (fun msg : SGInternal K Req RespA RespB =>
        match msg with
        | .toServiceA req => Sum.inl (Sum.inl req)
        | .toServiceB req => Sum.inl (Sum.inr req)
        | .toAggregator resp => Sum.inr resp)
      (Sum.elim id id)
      (Conserves.sum hSvcTag hGather)
      (fun m => by cases m <;> rfl)
      (fun o => by cases o <;> rfl)
  have hFull := Conserves.dimap id (Sum.elim id id)
    (Conserves.sum hScatterPort hHandlers)
    (fun i => by cases i <;> rfl)
    (fun o => by cases o <;> rfl)
  exact {
    step_conserves := fun s i => by
      have h := hFull.step_conserves s i
      change 0 + ((0 + 0 + 0) + sgBodyStateKeyWeight svcA svcB target s) +
        Sum.elim (fun req => 2 * envelopeKeyWeight target req) (sgInternalKeyWeight target) i =
        0 + ((0 + 0 + 0) + sgBodyStateKeyWeight svcA svcB target ((scatterGatherBody svcA svcB).step s i).1) +
        listWeight (Sum.elim (sgOutputKeyWeight target) (sgInternalKeyWeight target))
          ((scatterGatherBody svcA svcB).step s i).2 at h
      omega
  }

/--
**End-to-End Information Conservation for Scatter-Gather:**
Proved purely by applying `Conserves.loopScheduled` to `scatterGatherBody_conserves_key`.
Across ANY sequence of concurrent requests and ANY asynchronous delivery/reordering schedule,
no branch message or reply for any correlation key `target` can ever be lost.
-/
theorem scatterGather_conserves_key {K Req RespA RespB : Type} [DecidableEq K] [BEq K]
    (svcA : Req → RespA) (svcB : Req → RespB) (target : K) :
    Conserves (scatterGather (K := K) svcA svcB)
      (sgInputKeyWeight target)
      (sgStateKeyWeight svcA svcB target)
      (sgOutputKeyWeight target) := by
  have h := Conserves.loopScheduled (scatterGatherBody_conserves_key (K := K) svcA svcB target)
  exact {
    step_conserves := fun s i => by
      have hi : sgInputKeyWeight target i =
          Sum.elim (fun req => 2 * envelopeKeyWeight target req) (fun _ => 0) i := by
        cases i <;> rfl
      rw [hi]
      exact h.step_conserves s i
  }

/-! ### Compositional Proof 2: Correlation Isolation -/

theorem scatterGatherBody_corrInv {K Req RespA RespB : Type} [DecidableEq K]
    (svcA : Req → RespA) (svcB : Req → RespB) :
    Invariant (scatterGatherBody (K := K) svcA svcB) (fun s => AggregatorCorrInv s.2.2) where
  init := (aggregator_corrInv (K := K) (P := RespA ⊕ RespB) 2).init
  step s i hinv := by
    cases i with
    | inl req => exact hinv
    | inr internal =>
      cases internal with
      | toServiceA req => exact hinv
      | toServiceB req => exact hinv
      | toAggregator resp =>
        exact (aggregator_corrInv (K := K) (P := RespA ⊕ RespB) 2).step s.2.2 resp hinv

/--
**End-to-End Correlation Isolation for Scatter-Gather:**
Regardless of how concurrent requests and service replies are interleaved,
every `.completed k items` output contains ONLY replies belonging to correlation key `k`
and has at least 2 replies.
-/
theorem scatterGather_correlation_isolation {K Req RespA RespB : Type} [DecidableEq K]
    (svcA : Req → RespA) (svcB : Req → RespB) :
    OutputPred (scatterGather (K := K) svcA svcB)
      (fun s => AggregatorCorrInv s.1.2.2)
      (fun out => match out with
        | .completed k items => 2 ≤ items.length ∧ ∀ e ∈ items, e.corrId = k
        | .lateDuplicate _ => True) where
  inv := Invariant.loopScheduled (scatterGatherBody_corrInv (K := K) svcA svcB)
  step_out s input hinv o ho := by
    cases input with
    | inl req =>
      simp [scatterGather, scatterGatherBody, Machine.loopScheduled, scatterDispatch,
            Machine.dimap, Machine.sum, Machine.liftMany, partitionSum] at ho
    | inr idx =>
      simp only [scatterGather, Machine.loopScheduled] at ho
      cases hrem : removeAt s.2 idx with
      | none =>
        simp [hrem] at ho
      | some p =>
        rcases p with ⟨msg, buf'⟩
        simp only [hrem] at ho
        cases msg with
        | toServiceA req =>
          simp [scatterGatherBody, parallelServices, envelopeTranslator, messageTranslator,
                Machine.dimap, Machine.sum, Machine.seq, Machine.lift, Machine.liftMany,
                Machine.runList, partitionSum] at ho
        | toServiceB req =>
          simp [scatterGatherBody, parallelServices, envelopeTranslator, messageTranslator,
                Machine.dimap, Machine.sum, Machine.seq, Machine.lift, Machine.liftMany,
                Machine.runList, partitionSum] at ho
        | toAggregator resp =>
          have hStep : ((scatterGatherBody svcA svcB).step s.1 (Sum.inr (.toAggregator resp))).2 =
              ((aggregator K (RespA ⊕ RespB) 2).step s.1.2.2 resp).2.map Sum.inl := by
            simp [scatterGatherBody, Machine.dimap, Machine.sum, List.map_map, Function.comp_def]
          have hPartInl : ∀ (xs : List (SGOutput K RespA RespB)),
              (partitionSum (F := SGInternal K Req RespA RespB) (xs.map Sum.inl)).1 = xs := by
            intro xs
            induction xs with
            | nil => rfl
            | cons x xs ih => simp [partitionSum, ih]
          rw [hStep, hPartInl] at ho
          have hsound := (aggregator_output_sound (K := K) (P := RespA ⊕ RespB) 2).step_out
            s.1.2.2 resp hinv o ho
          cases o with
          | completed k items => exact hsound
          | lateDuplicate item => trivial

/-! ### Compositional Proof 3: No Duplicate Completion -/

/-- Projection lemma: every trace of `scatterGather` produces the exact same outputs as
    running `aggregator 2` on some sequence of replies. -/
theorem scatterGather_outputs_eq_aggregator_run {K Req RespA RespB : Type} [DecidableEq K]
    (svcA : Req → RespA) (svcB : Req → RespB)
    (s : (scatterGather svcA svcB).State) (inputs : List (SGInput K Req)) :
    ∃ replies : List (Envelope K (RespA ⊕ RespB)),
      ((scatterGather svcA svcB).runList s inputs).1.1.2.2 =
        ((aggregator K (RespA ⊕ RespB) 2).runList s.1.2.2 replies).1 ∧
      ((scatterGather svcA svcB).runList s inputs).2 =
        ((aggregator K (RespA ⊕ RespB) 2).runList s.1.2.2 replies).2 := by
  induction inputs generalizing s with
  | nil =>
    exact ⟨[], rfl, rfl⟩
  | cons inp rest ih =>
    have hrun : (scatterGather svcA svcB).runList s (inp :: rest) =
        let p := (scatterGather svcA svcB).step s inp
        let q := (scatterGather svcA svcB).runList p.1 rest
        (q.1, p.2 ++ q.2) := rfl
    rw [hrun]
    dsimp only
    rcases ih ((scatterGather svcA svcB).step s inp).1 with ⟨reps, hSt, hOut⟩
    cases inp with
    | inl req =>
      have hstepSt : ((scatterGather svcA svcB).step s (Sum.inl req)).1.1.2.2 = s.1.2.2 := rfl
      have hstepOut : ((scatterGather svcA svcB).step s (Sum.inl req)).2 = [] := rfl
      rw [hstepSt] at hSt hOut
      rw [hstepOut, List.nil_append]
      exact ⟨reps, hSt, hOut⟩
    | inr idx =>
      cases hrem : removeAt s.2 idx with
      | none =>
        have hstep : (scatterGather svcA svcB).step s (Sum.inr idx) = (s, []) := by
          simp [scatterGather, Machine.loopScheduled, hrem]
        rw [hstep] at hSt hOut ⊢
        simpa using ⟨reps, hSt, hOut⟩
      | some p =>
        rcases p with ⟨msg, buf'⟩
        cases msg with
        | toServiceA req =>
          have hstepSt : ((scatterGather svcA svcB).step s (Sum.inr idx)).1.1.2.2 = s.1.2.2 := by
            simp [scatterGather, scatterGatherBody, Machine.loopScheduled, hrem,
                  parallelServices, envelopeTranslator, messageTranslator,
                  Machine.dimap, Machine.sum, Machine.seq, Machine.lift, Machine.liftMany,
                  Machine.runList, partitionSum]
          have hstepOut : ((scatterGather svcA svcB).step s (Sum.inr idx)).2 = [] := by
            simp [scatterGather, scatterGatherBody, Machine.loopScheduled, hrem,
                  parallelServices, envelopeTranslator, messageTranslator,
                  Machine.dimap, Machine.sum, Machine.seq, Machine.lift, Machine.liftMany,
                  Machine.runList, partitionSum]
          rw [hstepSt] at hSt hOut
          rw [hstepOut, List.nil_append]
          exact ⟨reps, hSt, hOut⟩
        | toServiceB req =>
          have hstepSt : ((scatterGather svcA svcB).step s (Sum.inr idx)).1.1.2.2 = s.1.2.2 := by
            simp [scatterGather, scatterGatherBody, Machine.loopScheduled, hrem,
                  parallelServices, envelopeTranslator, messageTranslator,
                  Machine.dimap, Machine.sum, Machine.seq, Machine.lift, Machine.liftMany,
                  Machine.runList, partitionSum]
          have hstepOut : ((scatterGather svcA svcB).step s (Sum.inr idx)).2 = [] := by
            simp [scatterGather, scatterGatherBody, Machine.loopScheduled, hrem,
                  parallelServices, envelopeTranslator, messageTranslator,
                  Machine.dimap, Machine.sum, Machine.seq, Machine.lift, Machine.liftMany,
                  Machine.runList, partitionSum]
          rw [hstepSt] at hSt hOut
          rw [hstepOut, List.nil_append]
          exact ⟨reps, hSt, hOut⟩
        | toAggregator resp =>
          have hPartInl : ∀ (xs : List (SGOutput K RespA RespB)),
              (partitionSum (F := SGInternal K Req RespA RespB) (xs.map Sum.inl)).1 = xs := by
            intro xs
            induction xs with
            | nil => rfl
            | cons x xs ihx => simp [partitionSum, ihx]
          have hstepSt : ((scatterGather svcA svcB).step s (Sum.inr idx)).1.1.2.2 =
              ((aggregator K (RespA ⊕ RespB) 2).step s.1.2.2 resp).1 := by
            simp [scatterGather, scatterGatherBody, Machine.loopScheduled, hrem,
                  Machine.dimap, Machine.sum]
          have hstepOut : ((scatterGather svcA svcB).step s (Sum.inr idx)).2 =
              ((aggregator K (RespA ⊕ RespB) 2).step s.1.2.2 resp).2 := by
            have hStep : ((scatterGatherBody svcA svcB).step s.1 (Sum.inr (.toAggregator resp))).2 =
                ((aggregator K (RespA ⊕ RespB) 2).step s.1.2.2 resp).2.map Sum.inl := by
              simp [scatterGatherBody, Machine.dimap, Machine.sum, List.map_map, Function.comp_def]
            simp only [scatterGather, Machine.loopScheduled, hrem]
            change (partitionSum ((scatterGatherBody svcA svcB).step s.1 (Sum.inr (.toAggregator resp))).2).1 = _
            rw [hStep, hPartInl]
          rw [hstepSt] at hSt hOut
          rw [hstepOut]
          refine ⟨resp :: reps, ?_, ?_⟩
          · exact hSt
          · exact congrArg (((aggregator K (RespA ⊕ RespB) 2).step s.1.2.2 resp).2 ++ ·) hOut

/--
**End-to-End No Duplicate Completion for Scatter-Gather:**
Across EVERY finite trace of requests and scheduler actions, each correlation key `k`
appears at most once among completed responses.
-/
theorem scatterGather_no_duplicate_completion {K Req RespA RespB : Type} [DecidableEq K]
    (svcA : Req → RespA) (svcB : Req → RespB) (inputs : List (SGInput K Req)) :
    (completedKeys ((scatterGather (K := K) svcA svcB).trace inputs).2).Nodup := by
  rcases scatterGather_outputs_eq_aggregator_run (K := K) svcA svcB
      (scatterGather (K := K) svcA svcB).init inputs with
    ⟨reps, _, hOut⟩
  change (completedKeys ((scatterGather (K := K) svcA svcB).runList
      (scatterGather (K := K) svcA svcB).init inputs).2).Nodup
  rw [hOut]
  exact aggregator_no_duplicate_completion 2 reps

end Integration.Patterns
