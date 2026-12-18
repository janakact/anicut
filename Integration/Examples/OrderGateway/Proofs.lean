import Integration.Examples.OrderGateway.Pipeline

/-!
# Order & Payment Integration Gateway — Formal Proofs (`Proofs.lean`)

**AGENT-EDITABLE PROOFS.** Discharges every frozen theorem declared in
`Integration.Examples.OrderGateway.Spec` (`VerifiedOrderGateway`).
-/

namespace Integration.Examples.OrderGateway

open Integration.Core
open Integration.Components
open Integration.Patterns

theorem clientReceiptIds_append (xs ys : List GatewayOutput) :
    clientReceiptIds (xs ++ ys) = clientReceiptIds xs ++ clientReceiptIds ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [clientReceiptIds, ih]


/-! ### Proof 1: Information Conservation (Zero Order Loss) -/

/--
Helper: `redactAggOutput` preserves correlation-key weight on every `AggregatorOutput`
for all reachable/well-correlated outputs.
Note: we prove conservation directly on `orderGateway` using the correlation invariant
so even `.clientReceipt` counts exact matching-key replies!
-/
def SGAllMatch (P : OrderRequest → Prop)
    (s : (fulfillmentSG).State) : Prop :=
  AggregatorCorrInv s.1.2.2 ∧
  (∀ msg ∈ s.2, match msg with
    | .toServiceA env => env.payload.orderId = env.corrId ∧ P env.payload
    | .toServiceB env => env.payload.orderId = env.corrId ∧ P env.payload
    | .toAggregator env => (replyOrder env.payload).orderId = env.corrId ∧ P (replyOrder env.payload)) ∧
  KVMap.AllEntries
    (fun k items => ∀ e ∈ items, e.corrId = k ∧ (replyOrder e.payload).orderId = k ∧ P (replyOrder e.payload))
    s.1.2.2.pending

theorem removeAt_mem {α : Type} {xs : List α} {idx : Nat} {y : α} {ys : List α}
    (h : removeAt xs idx = some (y, ys)) : y ∈ xs ∧ ∀ z ∈ ys, z ∈ xs := by
  induction xs generalizing idx y ys with
  | nil => simp [removeAt] at h
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp [removeAt] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨List.Mem.head _, fun z hz => List.Mem.tail _ hz⟩
    | succ n =>
      simp only [removeAt] at h
      cases hrem : removeAt xs n with
      | none => simp [hrem] at h
      | some p =>
        rcases p with ⟨y', ys'⟩
        simp [hrem] at h
        rcases h with ⟨rfl, rfl⟩
        have ⟨hy, hys⟩ := ih hrem
        refine ⟨List.Mem.tail _ hy, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | htail
        · exact List.Mem.head _
        · exact List.Mem.tail _ (hys z htail)

theorem fulfillmentSG_preserves_SGAllMatch (P : OrderRequest → Prop)
    (s : fulfillmentSG.State) (inp : SGInput Nat OrderRequest)
    (hinv : SGAllMatch P s)
    (hinp : match inp with
      | .inl env => env.payload.orderId = env.corrId ∧ P env.payload
      | .inr _ => True) :
    SGAllMatch P (fulfillmentSG.step s inp).1 ∧
    ∀ out ∈ (fulfillmentSG.step s inp).2,
      match out with
      | .completed k items =>
        2 ≤ items.length ∧
        ∀ e ∈ items, e.corrId = k ∧ (replyOrder e.payload).orderId = k ∧ P (replyOrder e.payload)
      | .lateDuplicate _ => True := by
  rcases hinv with ⟨hCorr, hBuf, hPend⟩
  cases inp with
  | inl env =>
    have hstepAgg : (fulfillmentSG.step s (Sum.inl env)).1.1.2.2 = s.1.2.2 := rfl
    have hstepBuf : (fulfillmentSG.step s (Sum.inl env)).1.2 =
        s.2 ++ [.toServiceA env, .toServiceB env] := by
      simp [fulfillmentSG, scatterGather, scatterGatherBody, scatterDispatch,
            Machine.loopScheduled, Machine.dimap, Machine.sum, Machine.liftMany, partitionSum]
    have hstepOut : (fulfillmentSG.step s (Sum.inl env)).2 = [] := by
      simp [fulfillmentSG, scatterGather, scatterGatherBody, scatterDispatch,
            Machine.loopScheduled, Machine.dimap, Machine.sum, Machine.liftMany, partitionSum]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hstepAgg]; exact hCorr
    · rw [hstepBuf]
      intro msg hmsg
      rcases List.mem_append.mp hmsg with hold | hnew
      · exact hBuf msg hold
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnew
        rcases hnew with rfl | rfl <;> exact hinp
    · rw [hstepAgg]; exact hPend
    · rw [hstepOut]; simp
  | inr idx =>
    cases hrem : removeAt s.2 idx with
    | none =>
      have hstep : fulfillmentSG.step s (Sum.inr idx) = (s, []) := by
        simp [fulfillmentSG, scatterGather, Machine.loopScheduled, hrem]
      rw [hstep]
      exact ⟨⟨hCorr, hBuf, hPend⟩, by simp⟩
    | some p =>
      rcases p with ⟨msg, buf'⟩
      have ⟨hmsgMem, hbuf'Sub⟩ := removeAt_mem hrem
      have hmsgOk := hBuf msg hmsgMem
      cases msg with
      | toServiceA env =>
        have hstepAgg : (fulfillmentSG.step s (Sum.inr idx)).1.1.2.2 = s.1.2.2 := by
          simp [fulfillmentSG, scatterGather, scatterGatherBody, parallelServices,
                envelopeTranslator, messageTranslator, tagServiceReply,
                Machine.loopScheduled, hrem, Machine.dimap, Machine.sum, Machine.seq,
                Machine.lift, Machine.liftMany, Machine.runList, partitionSum]
        have hstepBuf : (fulfillmentSG.step s (Sum.inr idx)).1.2 =
            buf' ++ [.toAggregator ⟨env.corrId, .inl (paymentService env.payload)⟩] := by
          simp [fulfillmentSG, scatterGather, scatterGatherBody, parallelServices,
                envelopeTranslator, messageTranslator, tagServiceReply,
                Machine.loopScheduled, hrem, Machine.dimap, Machine.sum, Machine.seq,
                Machine.lift, Machine.liftMany, Machine.runList, partitionSum]
        have hstepOut : (fulfillmentSG.step s (Sum.inr idx)).2 = [] := by
          simp [fulfillmentSG, scatterGather, scatterGatherBody, parallelServices,
                envelopeTranslator, messageTranslator, tagServiceReply,
                Machine.loopScheduled, hrem, Machine.dimap, Machine.sum, Machine.seq,
                Machine.lift, Machine.liftMany, Machine.runList, partitionSum]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · rw [hstepAgg]; exact hCorr
        · rw [hstepBuf]
          intro m hm
          rcases List.mem_append.mp hm with hold | hnew
          · exact hBuf m (hbuf'Sub m hold)
          · simp only [List.mem_singleton] at hnew
            subst hnew
            simpa [replyOrder, paymentService] using hmsgOk
        · rw [hstepAgg]; exact hPend
        · rw [hstepOut]; simp
      | toServiceB env =>
        have hstepAgg : (fulfillmentSG.step s (Sum.inr idx)).1.1.2.2 = s.1.2.2 := by
          simp [fulfillmentSG, scatterGather, scatterGatherBody, parallelServices,
                envelopeTranslator, messageTranslator, tagServiceReply,
                Machine.loopScheduled, hrem, Machine.dimap, Machine.sum, Machine.seq,
                Machine.lift, Machine.liftMany, Machine.runList, partitionSum]
        have hstepBuf : (fulfillmentSG.step s (Sum.inr idx)).1.2 =
            buf' ++ [.toAggregator ⟨env.corrId, .inr (inventoryService env.payload)⟩] := by
          simp [fulfillmentSG, scatterGather, scatterGatherBody, parallelServices,
                envelopeTranslator, messageTranslator, tagServiceReply,
                Machine.loopScheduled, hrem, Machine.dimap, Machine.sum, Machine.seq,
                Machine.lift, Machine.liftMany, Machine.runList, partitionSum]
        have hstepOut : (fulfillmentSG.step s (Sum.inr idx)).2 = [] := by
          simp [fulfillmentSG, scatterGather, scatterGatherBody, parallelServices,
                envelopeTranslator, messageTranslator, tagServiceReply,
                Machine.loopScheduled, hrem, Machine.dimap, Machine.sum, Machine.seq,
                Machine.lift, Machine.liftMany, Machine.runList, partitionSum]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · rw [hstepAgg]; exact hCorr
        · rw [hstepBuf]
          intro m hm
          rcases List.mem_append.mp hm with hold | hnew
          · exact hBuf m (hbuf'Sub m hold)
          · simp only [List.mem_singleton] at hnew
            subst hnew
            simpa [replyOrder, inventoryService] using hmsgOk
        · rw [hstepAgg]; exact hPend
        · rw [hstepOut]; simp
      | toAggregator resp =>
        have hPartInl : ∀ (xs : List (SGOutput Nat PaymentInternalResp InventoryInternalResp)),
            partitionSum (F := SGInternal Nat OrderRequest PaymentInternalResp InventoryInternalResp)
              (xs.map Sum.inl) = (xs, []) := by
          intro xs
          induction xs with
          | nil => rfl
          | cons x xs ih => simp [partitionSum, ih]
        have hBodyOut : ((scatterGatherBody (K := Nat) paymentService inventoryService).step s.1
            (Sum.inr (.toAggregator resp))).2 =
            ((aggregator Nat ServiceReply 2).step s.1.2.2 resp).2.map Sum.inl := by
          simp [scatterGatherBody, Machine.dimap, Machine.sum, List.map_map, Function.comp_def]
        have hBodySt : ((scatterGatherBody (K := Nat) paymentService inventoryService).step s.1
            (Sum.inr (.toAggregator resp))).1.2.2 =
            ((aggregator Nat ServiceReply 2).step s.1.2.2 resp).1 := by
          simp [scatterGatherBody, Machine.dimap, Machine.sum]
        have hStepBuf : (fulfillmentSG.step s (Sum.inr idx)).1.2 = buf' := by
          simp only [fulfillmentSG, scatterGather, Machine.loopScheduled, hrem]
          change buf' ++ (partitionSum ((scatterGatherBody (K := Nat) paymentService inventoryService).step s.1
            (Sum.inr (.toAggregator resp))).2).2 = buf'
          rw [hBodyOut, hPartInl]
          simp
        have hStepAgg : (fulfillmentSG.step s (Sum.inr idx)).1.1.2.2 =
            ((aggregator Nat ServiceReply 2).step s.1.2.2 resp).1 := by
          simp only [fulfillmentSG, scatterGather, Machine.loopScheduled, hrem]
          exact hBodySt
        have hStepOut : (fulfillmentSG.step s (Sum.inr idx)).2 =
            ((aggregator Nat ServiceReply 2).step s.1.2.2 resp).2 := by
          simp only [fulfillmentSG, scatterGather, Machine.loopScheduled, hrem]
          change (partitionSum ((scatterGatherBody (K := Nat) paymentService inventoryService).step s.1
            (Sum.inr (.toAggregator resp))).2).1 = _
          rw [hBodyOut, hPartInl]
        rw [hStepOut]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · rw [hStepAgg]
          exact (aggregator_corrInv (K := Nat) (P := ServiceReply) 2).step s.1.2.2 resp hCorr
        · rw [hStepBuf]
          intro m hm
          exact hBuf m (hbuf'Sub m hm)
        · rw [hStepAgg]
          dsimp only [aggregator]
          split
          · exact hPend
          · split
            · exact KVMap.allEntries_take hPend resp.corrId
            · apply KVMap.allEntries_upsert hPend
              intro e he
              rcases List.mem_append.mp he with hold | hnew
              · cases hlook : KVMap.lookup resp.corrId s.1.2.2.pending with
                | none => simp [hlook] at hold
                | some prev =>
                  simp only [hlook, Option.getD_some] at hold
                  exact hPend resp.corrId prev (KVMap.lookup_mem hlook) e hold
              · simp only [List.mem_singleton] at hnew
                subst hnew
                exact ⟨rfl, hmsgOk.1, hmsgOk.2⟩
        · intro out hout
          dsimp only [aggregator] at hout
          split at hout
          · simp only [List.mem_singleton] at hout; subst hout; trivial
          · split at hout
            · rename_i hlen
              simp only [List.mem_singleton] at hout
              subst hout
              refine ⟨hlen, ?_⟩
              intro e he
              rcases List.mem_append.mp he with hold | hnew
              · cases hlook : KVMap.lookup resp.corrId s.1.2.2.pending with
                | none => simp [hlook] at hold
                | some prev =>
                  simp only [hlook, Option.getD_some] at hold
                  exact hPend resp.corrId prev (KVMap.lookup_mem hlook) e hold
              · simp only [List.mem_singleton] at hnew
                subst hnew
                exact ⟨rfl, hmsgOk.1, hmsgOk.2⟩
            · simp at hout

/-! ### Proof 2: Non-Leakage — Restricted & Invalid Orders NEVER Reach the Client -/

theorem gatewayProcessing_step_inl (s : gatewayProcessing.State) (bypass : OrderRequest ⊕ OrderRequest) :
    gatewayProcessing.step s (Sum.inl bypass) = (((), s.2), [Sum.inl bypass]) := rfl

theorem gatewayProcessing_step_inr (s : gatewayProcessing.State) (sgIn : SGInput Nat OrderRequest) :
    gatewayProcessing.step s (Sum.inr sgIn) =
      ((s.1, ((fulfillmentSG.step s.2.1 sgIn).1, ())),
       ((fulfillmentSG.step s.2.1 sgIn).2.map redactAggOutput).map Sum.inr) := by
  rcases s with ⟨u4, sSG, u5⟩
  have hRed := Machine.lift_runList redactAggOutput u5 (fulfillmentSG.step sSG sgIn).2
  change ((u4, ((fulfillmentSG.step sSG sgIn).1,
            ((Machine.lift redactAggOutput).runList u5 (fulfillmentSG.step sSG sgIn).2).1)),
          ((Machine.lift redactAggOutput).runList u5 (fulfillmentSG.step sSG sgIn).2).2.map Sum.inr) = _
  rw [hRed]
  rfl

theorem gatewayIngress_step_inl (s : gatewayIngress.State) (o : OrderRequest) :
    (gatewayIngress.step s (Sum.inl o)).2 =
      [if isValidOrder o then
        if isStandardRisk o then Sum.inr (Sum.inl ⟨o.orderId, o⟩)
        else Sum.inl (Sum.inr o)
       else Sum.inl (Sum.inl o)] := by
  rcases s with ⟨⟨u1, u2⟩, u3⟩
  by_cases hv : isValidOrder o = true
  · by_cases hs : isStandardRisk o = true <;>
    · simp [gatewayIngress, ingressPipeline, messageFilter, contentBasedRouter,
            Machine.seq, Machine.sum, Machine.dimap, Machine.lift, Machine.liftMany,
            Machine.runList, hv, hs]
  · simp [gatewayIngress, ingressPipeline, messageFilter, contentBasedRouter,
          Machine.seq, Machine.sum, Machine.dimap, Machine.lift, Machine.liftMany,
          Machine.runList, hv]

theorem gatewayIngress_step_inr (s : gatewayIngress.State) (idx : Nat) :
    (gatewayIngress.step s (Sum.inr idx)).2 = [Sum.inr (Sum.inr idx)] := rfl

/-- Exact unfolding of a single step of `orderGateway`. -/
theorem orderGateway_step_inl (s : orderGateway.State) (o : OrderRequest) :
    (orderGateway.step s (Sum.inl o)).1.2.1.2.1 =
      (if isValidOrder o ∧ isStandardRisk o then
        (fulfillmentSG.step s.2.1.2.1 (Sum.inl ⟨o.orderId, o⟩)).1
       else s.2.1.2.1) ∧
    (orderGateway.step s (Sum.inl o)).2 =
      (if isValidOrder o then
        if isStandardRisk o then
          ((fulfillmentSG.step s.2.1.2.1 (Sum.inl ⟨o.orderId, o⟩)).2).map redactAggOutput
        else [.complianceReview o]
       else [.invalidOrder o]) := by
  rcases s with ⟨sIng, sProc, uMerge⟩
  have hIng := gatewayIngress_step_inl sIng o
  have hStep : orderGateway.step (sIng, sProc, uMerge) (Sum.inl o) =
      let p1 := gatewayIngress.step sIng (Sum.inl o)
      let p2 := (gatewayProcessing >>> messageTranslator mergeGatewayPorts).runList (sProc, uMerge) p1.2
      ((p1.1, p2.1), p2.2) := rfl
  rw [hStep]
  dsimp only
  rw [hIng]
  have hSing := Machine.runList_singleton (gatewayProcessing >>> messageTranslator mergeGatewayPorts)
    (sProc, uMerge)
    (if isValidOrder o then
      if isStandardRisk o then Sum.inr (Sum.inl ⟨o.orderId, o⟩)
      else Sum.inl (Sum.inr o)
     else Sum.inl (Sum.inl o))
  rw [hSing]
  by_cases hv : isValidOrder o = true
  · by_cases hs : isStandardRisk o = true
    · simp only [hv, hs, ↓reduceIte, and_self]
      have hP := gatewayProcessing_step_inr sProc (Sum.inl ⟨o.orderId, o⟩)
      have hM := Machine.lift_runList mergeGatewayPorts uMerge
        (gatewayProcessing.step sProc (Sum.inr (Sum.inl ⟨o.orderId, o⟩))).2
      change ((gatewayProcessing.step sProc (Sum.inr (Sum.inl ⟨o.orderId, o⟩))).1.2.1 = _ ∧
              ((Machine.lift mergeGatewayPorts).runList uMerge
                (gatewayProcessing.step sProc (Sum.inr (Sum.inl ⟨o.orderId, o⟩))).2).2 = _)
      rw [hM, hP]
      simp [List.map_map, Function.comp_def, mergeGatewayPorts]
    · simp only [hv, hs, ↓reduceIte]
      have hM := Machine.lift_runList mergeGatewayPorts uMerge [Sum.inl (Sum.inr o)]
      change ((gatewayProcessing.step sProc (Sum.inl (Sum.inr o))).1.2.1 = _ ∧
              ((Machine.lift mergeGatewayPorts).runList uMerge
                (gatewayProcessing.step sProc (Sum.inl (Sum.inr o))).2).2 = _)
      rw [gatewayProcessing_step_inl, hM]
      exact ⟨rfl, rfl⟩
  · simp only [hv]
    have hM := Machine.lift_runList mergeGatewayPorts uMerge [Sum.inl (Sum.inl o)]
    change ((gatewayProcessing.step sProc (Sum.inl (Sum.inl o))).1.2.1 = _ ∧
            ((Machine.lift mergeGatewayPorts).runList uMerge
              (gatewayProcessing.step sProc (Sum.inl (Sum.inl o))).2).2 = _)
    rw [gatewayProcessing_step_inl, hM]
    exact ⟨rfl, rfl⟩

theorem orderGateway_step_inr (s : orderGateway.State) (idx : Nat) :
    (orderGateway.step s (Sum.inr idx)).1.2.1.2.1 =
      (fulfillmentSG.step s.2.1.2.1 (Sum.inr idx)).1 ∧
    (orderGateway.step s (Sum.inr idx)).2 =
      ((fulfillmentSG.step s.2.1.2.1 (Sum.inr idx)).2).map redactAggOutput := by
  rcases s with ⟨sIng, sProc, uMerge⟩
  have hStep : orderGateway.step (sIng, sProc, uMerge) (Sum.inr idx) =
      let p1 := gatewayIngress.step sIng (Sum.inr idx)
      let p2 := (gatewayProcessing >>> messageTranslator mergeGatewayPorts).runList (sProc, uMerge) p1.2
      ((p1.1, p2.1), p2.2) := rfl
  rw [hStep]
  dsimp only
  rw [gatewayIngress_step_inr]
  have hSing := Machine.runList_singleton (gatewayProcessing >>> messageTranslator mergeGatewayPorts)
    (sProc, uMerge) (Sum.inr (Sum.inr idx))
  rw [hSing]
  have hP := gatewayProcessing_step_inr sProc (Sum.inr idx)
  have hM := Machine.lift_runList mergeGatewayPorts uMerge
    (gatewayProcessing.step sProc (Sum.inr (Sum.inr idx))).2
  change ((gatewayProcessing.step sProc (Sum.inr (Sum.inr idx))).1.2.1 = _ ∧
          ((Machine.lift mergeGatewayPorts).runList uMerge
            (gatewayProcessing.step sProc (Sum.inr (Sum.inr idx))).2).2 = _)
  rw [hM, hP]
  simp [List.map_map, Function.comp_def, mergeGatewayPorts]

/-- Helper induction over `runList` tracking that every receipt originates from a valid standard input. -/
theorem orderGateway_runList_provenance (P : OrderRequest → Prop)
    (s : orderGateway.State) (xs : List GatewayInput)
    (hinv : SGAllMatch P s.2.1.2.1)
    (hxs : ∀ o, Sum.inl o ∈ xs → 0 < o.amountCents → o.risk = .standard → P o) :
    SGAllMatch P (orderGateway.runList s xs).1.2.1.2.1 ∧
    ∀ r, GatewayOutput.clientReceipt r ∈ (orderGateway.runList s xs).2 →
      ∃ o : OrderRequest, o.orderId = r.orderId ∧ P o := by
  induction xs generalizing s with
  | nil =>
    exact ⟨hinv, fun r hr => by simp [Machine.runList] at hr⟩
  | cons inp rest ih =>
    have hrun : orderGateway.runList s (inp :: rest) =
        let p := orderGateway.step s inp
        let q := orderGateway.runList p.1 rest
        (q.1, p.2 ++ q.2) := rfl
    rw [hrun]
    dsimp only
    have hrest : ∀ o, Sum.inl o ∈ rest → 0 < o.amountCents → o.risk = .standard → P o :=
      fun o hm => hxs o (List.Mem.tail _ hm)
    cases inp with
    | inl o =>
      have ⟨hSt, hOut⟩ := orderGateway_step_inl s o
      by_cases hv : isValidOrder o = true
      · by_cases hs : isStandardRisk o = true
        · have hamt : 0 < o.amountCents := by simpa [isValidOrder] using hv
          have hrsk : o.risk = .standard := by simpa [isStandardRisk] using hs
          have hPo : P o := hxs o (List.Mem.head _) hamt hrsk
          have ⟨hNextInv, hSGOut⟩ :=
            fulfillmentSG_preserves_SGAllMatch P s.2.1.2.1 (Sum.inl ⟨o.orderId, o⟩) hinv ⟨rfl, hPo⟩
          have hSt' : (orderGateway.step s (Sum.inl o)).1.2.1.2.1 =
              (fulfillmentSG.step s.2.1.2.1 (Sum.inl ⟨o.orderId, o⟩)).1 := by
            simpa [hv, hs] using hSt
          have ⟨hFinalInv, hRestRec⟩ := ih (orderGateway.step s (Sum.inl o)).1 (by rw [hSt']; exact hNextInv) hrest
          refine ⟨hFinalInv, ?_⟩
          intro r hr
          rcases List.mem_append.mp hr with h1 | h2
          · rw [hOut] at h1
            simp only [hv, hs, ↓reduceIte, List.mem_map] at h1
            rcases h1 with ⟨sgOut, hsgMem, hred⟩
            have hsgP := hSGOut sgOut hsgMem
            cases sgOut with
            | lateDuplicate _ => simp [redactAggOutput] at hred
            | completed k items =>
              rcases hsgP with ⟨hlen, hall⟩
              cases items with
              | nil => simp at hlen
              | cons e es =>
                simp only [redactAggOutput, GatewayOutput.clientReceipt.injEq] at hred
                subst hred
                have ⟨_, hordId, hordP⟩ := hall e (List.Mem.head _)
                exact ⟨replyOrder e.payload, hordId, hordP⟩
          · exact hRestRec r h2
        · have hSt' : (orderGateway.step s (Sum.inl o)).1.2.1.2.1 = s.2.1.2.1 := by
            simp [hSt, hs]
          have ⟨hFinalInv, hRestRec⟩ := ih (orderGateway.step s (Sum.inl o)).1 (by rw [hSt']; exact hinv) hrest
          refine ⟨hFinalInv, ?_⟩
          intro r hr
          rcases List.mem_append.mp hr with h1 | h2
          · rw [hOut] at h1
            simp [hv, hs] at h1
          · exact hRestRec r h2
      · have hSt' : (orderGateway.step s (Sum.inl o)).1.2.1.2.1 = s.2.1.2.1 := by
          simp [hSt, hv]
        have ⟨hFinalInv, hRestRec⟩ := ih (orderGateway.step s (Sum.inl o)).1 (by rw [hSt']; exact hinv) hrest
        refine ⟨hFinalInv, ?_⟩
        intro r hr
        rcases List.mem_append.mp hr with h1 | h2
        · rw [hOut] at h1
          simp [hv] at h1
        · exact hRestRec r h2
    | inr idx =>
      have ⟨hSt, hOut⟩ := orderGateway_step_inr s idx
      have ⟨hNextInv, hSGOut⟩ :=
        fulfillmentSG_preserves_SGAllMatch P s.2.1.2.1 (Sum.inr idx) hinv trivial
      have ⟨hFinalInv, hRestRec⟩ := ih (orderGateway.step s (Sum.inr idx)).1 (by rw [hSt]; exact hNextInv) hrest
      refine ⟨hFinalInv, ?_⟩
      intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · rw [hOut] at h1
        rcases List.mem_map.mp h1 with ⟨sgOut, hsgMem, hred⟩
        have hsgP := hSGOut sgOut hsgMem
        cases sgOut with
        | lateDuplicate _ => simp [redactAggOutput] at hred
        | completed k items =>
          rcases hsgP with ⟨hlen, hall⟩
          cases items with
          | nil => simp at hlen
          | cons e es =>
            simp only [redactAggOutput, GatewayOutput.clientReceipt.injEq] at hred
            subst hred
            have ⟨_, hordId, hordP⟩ := hall e (List.Mem.head _)
            exact ⟨replyOrder e.payload, hordId, hordP⟩
      · exact hRestRec r h2

/--
**Theorem 1 (Non-Leakage to Client):**
For ANY trace `inputs` and ANY `ClientReceipt r` emitted to the client,
there MUST exist a submitted order `o` in `inputs` with `o.orderId = r.orderId`,
`0 < o.amountCents`, AND `o.risk = .standard`.
-/
theorem orderGateway_client_only_valid_standard (inputs : List GatewayInput) (r : ClientReceipt)
    (hr : GatewayOutput.clientReceipt r ∈ (orderGateway.trace inputs).2) :
    ∃ o : OrderRequest,
      Sum.inl o ∈ inputs ∧ o.orderId = r.orderId ∧ 0 < o.amountCents ∧ o.risk = .standard := by
  have hinit : SGAllMatch (fun o => Sum.inl o ∈ inputs ∧ 0 < o.amountCents ∧ o.risk = .standard)
      orderGateway.init.2.1.2.1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro k v h; simp [orderGateway, gatewayProcessing, fulfillmentSG, scatterGather,
                         scatterGatherBody, aggregator, Machine.loopScheduled, Machine.seq,
                         Machine.sum, Machine.dimap] at h
    · intro m hm; simp [orderGateway, gatewayProcessing, fulfillmentSG, scatterGather,
                        Machine.loopScheduled, Machine.seq, Machine.sum] at hm
    · intro k v h; simp [orderGateway, gatewayProcessing, fulfillmentSG, scatterGather,
                         scatterGatherBody, aggregator, Machine.loopScheduled, Machine.seq,
                         Machine.sum, Machine.dimap] at h
  have ⟨_, hProv⟩ :=
    orderGateway_runList_provenance
      (fun o => Sum.inl o ∈ inputs ∧ 0 < o.amountCents ∧ o.risk = .standard)
      orderGateway.init inputs hinit
      (fun o hmem hamt hrsk => ⟨hmem, hamt, hrsk⟩)
  rcases hProv r hr with ⟨o, hid, hmem, hamt, hrsk⟩
  exact ⟨o, hmem, hid, hamt, hrsk⟩

/--
**Corollary (Restricted Orders Can Never Reach Client):**
If every submitted order with `orderId = targetId` in `inputs` is either invalid (`amountCents = 0`)
or non-standard (`highRisk`, `sanctioned`, `internalTest`), then NO `ClientReceipt` with
`r.orderId = targetId` can EVER be emitted to the client under ANY asynchronous schedule.
-/
theorem orderGateway_restricted_never_to_client (inputs : List GatewayInput) (targetId : Nat)
    (hRestricted : ∀ o, Sum.inl o ∈ inputs → o.orderId = targetId →
      o.amountCents = 0 ∨ o.risk ≠ .standard) :
    ∀ r, GatewayOutput.clientReceipt r ∈ (orderGateway.trace inputs).2 → r.orderId ≠ targetId := by
  intro r hr heq
  rcases orderGateway_client_only_valid_standard inputs r hr with ⟨o, hmem, hid, hamt, hrsk⟩
  have hbad := hRestricted o hmem (hid.trans heq)
  rcases hbad with hzero | hne
  · omega
  · exact hne hrsk

/-! ### Proof 3: Mandatory Escalation of Restricted Orders to Compliance -/

theorem orderGateway_runList_compliance (s : orderGateway.State) (xs : List GatewayInput)
    (o : OrderRequest) (hmem : Sum.inl o ∈ xs) (hamt : 0 < o.amountCents) (hne : o.risk ≠ .standard) :
    GatewayOutput.complianceReview o ∈ (orderGateway.runList s xs).2 := by
  induction xs generalizing s with
  | nil => simp at hmem
  | cons inp rest ih =>
    have hrun : orderGateway.runList s (inp :: rest) =
        let p := orderGateway.step s inp
        let q := orderGateway.runList p.1 rest
        (q.1, p.2 ++ q.2) := rfl
    rw [hrun]
    dsimp only
    rcases List.mem_cons.mp hmem with rfl | htail
    · apply List.mem_append_left
      have ⟨_, hOut⟩ := orderGateway_step_inl s o
      rw [hOut]
      have hv : isValidOrder o = true := by simp [isValidOrder, hamt]
      have hs : isStandardRisk o = false := by simp [isStandardRisk, hne]
      simp [hv, hs]
    · exact List.mem_append_right _ (ih (orderGateway.step s inp).1 htail)

/-- Every valid non-standard order (`highRisk`, `sanctioned`, `internalTest`) is guaranteed
    to appear on the `complianceReview` output channel. -/
theorem orderGateway_restricted_routed_to_compliance (inputs : List GatewayInput)
    (o : OrderRequest) (hmem : Sum.inl o ∈ inputs)
    (hamt : 0 < o.amountCents) (hne : o.risk ≠ .standard) :
    GatewayOutput.complianceReview o ∈ (orderGateway.trace inputs).2 :=
  orderGateway_runList_compliance orderGateway.init inputs o hmem hamt hne

/-! ### Proof 4: At-Most-Once Client Receipt (No Duplicate Fulfillment) -/

theorem clientReceiptIds_map_redact (xs : List (AggregatorOutput Nat ServiceReply)) :
    clientReceiptIds (xs.map redactAggOutput) = completedKeys xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | completed k items => simp [redactAggOutput, clientReceiptIds, completedKeys, ih]
    | lateDuplicate env => simp [redactAggOutput, clientReceiptIds, completedKeys, ih]

theorem orderGateway_receiptIds_eq_sg (s : orderGateway.State) (xs : List GatewayInput) :
    ∃ sgInputs : List (SGInput Nat OrderRequest),
      clientReceiptIds (orderGateway.runList s xs).2 =
        completedKeys (fulfillmentSG.runList s.2.1.2.1 sgInputs).2 := by
  induction xs generalizing s with
  | nil => exact ⟨[], rfl⟩
  | cons inp rest ih =>
    have hrun : orderGateway.runList s (inp :: rest) =
        let p := orderGateway.step s inp
        let q := orderGateway.runList p.1 rest
        (q.1, p.2 ++ q.2) := rfl
    rw [hrun]
    dsimp only
    rw [clientReceiptIds_append]
    rcases ih (orderGateway.step s inp).1 with ⟨sgRest, hRest⟩
    cases inp with
    | inl o =>
      have ⟨hSt, hOut⟩ := orderGateway_step_inl s o
      by_cases hv : isValidOrder o = true
      · by_cases hs : isStandardRisk o = true
        · have hSt' : (orderGateway.step s (Sum.inl o)).1.2.1.2.1 =
              (fulfillmentSG.step s.2.1.2.1 (Sum.inl ⟨o.orderId, o⟩)).1 := by
            simpa [hv, hs] using hSt
          rw [hSt'] at hRest
          rw [hOut, hRest]
          simp only [hv, hs, ↓reduceIte, clientReceiptIds_map_redact]
          refine ⟨Sum.inl ⟨o.orderId, o⟩ :: sgRest, ?_⟩
          change completedKeys (fulfillmentSG.step s.2.1.2.1 (Sum.inl ⟨o.orderId, o⟩)).2 ++
            completedKeys (fulfillmentSG.runList (fulfillmentSG.step s.2.1.2.1 (Sum.inl ⟨o.orderId, o⟩)).1 sgRest).2 = _
          rw [← completedKeys_append]
          rfl
        · have hSt' : (orderGateway.step s (Sum.inl o)).1.2.1.2.1 = s.2.1.2.1 := by
            simp [hSt, hs]
          rw [hSt'] at hRest
          rw [hOut, hRest]
          simp [hv, hs, clientReceiptIds]
          exact ⟨sgRest, rfl⟩
      · have hSt' : (orderGateway.step s (Sum.inl o)).1.2.1.2.1 = s.2.1.2.1 := by
          simp [hSt, hv]
        rw [hSt'] at hRest
        rw [hOut, hRest]
        simp [hv, clientReceiptIds]
        exact ⟨sgRest, rfl⟩
    | inr idx =>
      have ⟨hSt, hOut⟩ := orderGateway_step_inr s idx
      rw [hSt] at hRest
      rw [hOut, hRest, clientReceiptIds_map_redact]
      refine ⟨Sum.inr idx :: sgRest, ?_⟩
      change completedKeys (fulfillmentSG.step s.2.1.2.1 (Sum.inr idx)).2 ++
        completedKeys (fulfillmentSG.runList (fulfillmentSG.step s.2.1.2.1 (Sum.inr idx)).1 sgRest).2 = _
      rw [← completedKeys_append]
      rfl

/--
**Theorem 3 (At-Most-Once Fulfillment / No Duplicate Client Receipts):**
Across ANY trace of concurrent orders and arbitrary delivery interleavings,
no `orderId` can ever receive more than one `ClientReceipt`.
-/
theorem orderGateway_no_double_receipt (inputs : List GatewayInput) :
    (clientReceiptIds (orderGateway.trace inputs).2).Nodup := by
  rcases orderGateway_receiptIds_eq_sg orderGateway.init inputs with ⟨sgInputs, hEq⟩
  change (clientReceiptIds (orderGateway.runList orderGateway.init inputs).2).Nodup
  rw [hEq]
  exact scatterGather_no_duplicate_completion paymentService inventoryService sgInputs

/-! ### Proof 5: Zero Order Loss (Strict Information Conservation) -/

theorem listWeight_envelopeKey_of_all_eq (target k : Nat)
    (items : List (Envelope Nat ServiceReply))
    (hall : ∀ e ∈ items, e.corrId = k) :
    listWeight (envelopeKeyWeight target) items =
      if k == target then items.length else 0 := by
  induction items with
  | nil => simp
  | cons e es ih =>
    have hek : e.corrId = k := hall e (List.Mem.head _)
    have hes : ∀ x ∈ es, x.corrId = k := fun x hx => hall x (List.Mem.tail _ hx)
    simp only [listWeight_cons, envelopeKeyWeight, keyIndicator, hek, ih hes, List.length_cons]
    split <;> omega

theorem redactAggOutput_conserves_under_corr (target : Nat)
    (out : AggregatorOutput Nat ServiceReply)
    (hcorr : match out with
      | .completed k items => ∀ e ∈ items, e.corrId = k
      | .lateDuplicate _ => True) :
    gatewayOutputWeight target (redactAggOutput out) = sgOutputKeyWeight target out := by
  cases out with
  | lateDuplicate env =>
    rfl
  | completed k items =>
    simp only [redactAggOutput, gatewayOutputWeight, sgOutputKeyWeight, aggregatorOutputWeight]
    rw [listWeight_envelopeKey_of_all_eq target k items hcorr]

/--
**Theorem 4 (Zero Order Loss / Strict Accounting Conservation):**
For ANY target `orderId` and ANY trace of orders and scheduler steps:
`2 * (# of submitted orders for target) = inFlightAndPending(target) + accountedOutputs(target)`.
Every order is strictly accounted for across `invalidOrder`, `complianceReview`,
in-flight service calls, pending aggregation, `clientReceipt`, and `duplicateAudit`.
-/
theorem orderGateway_conserves_order (target : Nat) (inputs : List GatewayInput) :
    listWeight (gatewayInputWeight target) inputs =
      gatewayStateWeight target (orderGateway.trace inputs).1 +
      listWeight (gatewayOutputWeight target) (orderGateway.trace inputs).2 := by
  have hStep : ∀ (s : orderGateway.State) (xs : List GatewayInput),
      AggregatorCorrInv s.2.1.2.1.1.2.2 →
      gatewayStateWeight target s + listWeight (gatewayInputWeight target) xs =
        gatewayStateWeight target (orderGateway.runList s xs).1 +
        listWeight (gatewayOutputWeight target) (orderGateway.runList s xs).2 := by
    intro s xs
    induction xs generalizing s with
    | nil =>
      intro _
      simp [Machine.runList]
    | cons inp rest ih =>
      intro hCorr
      have hrun : orderGateway.runList s (inp :: rest) =
          let p := orderGateway.step s inp
          let q := orderGateway.runList p.1 rest
          (q.1, p.2 ++ q.2) := rfl
      rw [hrun]
      dsimp only
      rw [listWeight_cons, listWeight_append]
      have hSGCons := scatterGather_conserves_key (K := Nat) paymentService inventoryService target
      have hSGCorr := scatterGather_correlation_isolation (K := Nat) paymentService inventoryService
      cases inp with
      | inl o =>
        have ⟨hSt, hOut⟩ := orderGateway_step_inl s o
        by_cases hv : isValidOrder o = true
        · by_cases hs : isStandardRisk o = true
          · have hSt' : (orderGateway.step s (Sum.inl o)).1.2.1.2.1 =
                (fulfillmentSG.step s.2.1.2.1 (Sum.inl ⟨o.orderId, o⟩)).1 := by
              simpa [hv, hs] using hSt
            have hNextCorr : AggregatorCorrInv (orderGateway.step s (Sum.inl o)).1.2.1.2.1.1.2.2 := by
              rw [hSt']
              exact hSGCorr.inv.step s.2.1.2.1 (Sum.inl ⟨o.orderId, o⟩) hCorr
            have hRest := ih (orderGateway.step s (Sum.inl o)).1 hNextCorr
            have hSG := hSGCons.step_conserves s.2.1.2.1 (Sum.inl ⟨o.orderId, o⟩)
            have hMapW : listWeight (gatewayOutputWeight target)
                ((fulfillmentSG.step s.2.1.2.1 (Sum.inl ⟨o.orderId, o⟩)).2.map redactAggOutput) =
                listWeight (sgOutputKeyWeight target)
                (fulfillmentSG.step s.2.1.2.1 (Sum.inl ⟨o.orderId, o⟩)).2 := by
              have hEmpty : (fulfillmentSG.step s.2.1.2.1 (Sum.inl ⟨o.orderId, o⟩)).2 = [] := rfl
              rw [hEmpty]
              rfl
            rw [hOut]
            simp only [hv, hs, ↓reduceIte, hMapW]
            change sgStateKeyWeight paymentService inventoryService target s.2.1.2.1 +
              (2 * keyIndicator target o.orderId + listWeight (gatewayInputWeight target) rest) = _
            have hStateNext : gatewayStateWeight target (orderGateway.step s (Sum.inl o)).1 =
                sgStateKeyWeight paymentService inventoryService target
                  (fulfillmentSG.step s.2.1.2.1 (Sum.inl ⟨o.orderId, o⟩)).1 := by
              simp [gatewayStateWeight, hSt']
            rw [hStateNext] at hRest
            change sgStateKeyWeight paymentService inventoryService target s.2.1.2.1 +
              2 * keyIndicator target o.orderId =
              sgStateKeyWeight paymentService inventoryService target
                (fulfillmentSG.step s.2.1.2.1 (Sum.inl ⟨o.orderId, o⟩)).1 +
              listWeight (sgOutputKeyWeight target)
                (fulfillmentSG.step s.2.1.2.1 (Sum.inl ⟨o.orderId, o⟩)).2 at hSG
            omega
          · have hSt' : (orderGateway.step s (Sum.inl o)).1.2.1.2.1 = s.2.1.2.1 := by
              simp [hSt, hs]
            have hNextCorr : AggregatorCorrInv (orderGateway.step s (Sum.inl o)).1.2.1.2.1.1.2.2 := by
              rw [hSt']; exact hCorr
            have hRest := ih (orderGateway.step s (Sum.inl o)).1 hNextCorr
            have hStateEq : gatewayStateWeight target (orderGateway.step s (Sum.inl o)).1 =
                gatewayStateWeight target s := by
              simp [gatewayStateWeight, hSt']
            rw [hStateEq] at hRest
            rw [hOut]
            simp [hv, hs, gatewayInputWeight, gatewayOutputWeight]
            omega
        · have hSt' : (orderGateway.step s (Sum.inl o)).1.2.1.2.1 = s.2.1.2.1 := by
            simp [hSt, hv]
          have hNextCorr : AggregatorCorrInv (orderGateway.step s (Sum.inl o)).1.2.1.2.1.1.2.2 := by
            rw [hSt']; exact hCorr
          have hRest := ih (orderGateway.step s (Sum.inl o)).1 hNextCorr
          have hStateEq : gatewayStateWeight target (orderGateway.step s (Sum.inl o)).1 =
              gatewayStateWeight target s := by
            simp [gatewayStateWeight, hSt']
          rw [hStateEq] at hRest
          rw [hOut]
          simp [hv, gatewayInputWeight, gatewayOutputWeight]
          omega
      | inr idx =>
        have ⟨hSt, hOut⟩ := orderGateway_step_inr s idx
        have hNextCorr : AggregatorCorrInv (orderGateway.step s (Sum.inr idx)).1.2.1.2.1.1.2.2 := by
          rw [hSt]
          exact hSGCorr.inv.step s.2.1.2.1 (Sum.inr idx) hCorr
        have hRest := ih (orderGateway.step s (Sum.inr idx)).1 hNextCorr
        have hSG := hSGCons.step_conserves s.2.1.2.1 (Sum.inr idx)
        have hMapW : listWeight (gatewayOutputWeight target)
            ((fulfillmentSG.step s.2.1.2.1 (Sum.inr idx)).2.map redactAggOutput) =
            listWeight (sgOutputKeyWeight target)
            (fulfillmentSG.step s.2.1.2.1 (Sum.inr idx)).2 := by
          rw [listWeight_map]
          simp only [listWeight]
          congr 1
          apply List.map_congr_left
          intro out hout
          have hsound := hSGCorr.step_out s.2.1.2.1 (Sum.inr idx) hCorr out hout
          apply redactAggOutput_conserves_under_corr target out
          cases out with
          | completed k items => exact hsound.2
          | lateDuplicate _ => trivial
        rw [hOut, hMapW]
        have hStateNext : gatewayStateWeight target (orderGateway.step s (Sum.inr idx)).1 =
            sgStateKeyWeight paymentService inventoryService target
              (fulfillmentSG.step s.2.1.2.1 (Sum.inr idx)).1 := by
          simp [gatewayStateWeight, hSt]
        rw [hStateNext] at hRest
        change sgStateKeyWeight paymentService inventoryService target s.2.1.2.1 +
          (0 + listWeight (gatewayInputWeight target) rest) = _
        change sgStateKeyWeight paymentService inventoryService target s.2.1.2.1 + 0 =
          sgStateKeyWeight paymentService inventoryService target
            (fulfillmentSG.step s.2.1.2.1 (Sum.inr idx)).1 +
          listWeight (sgOutputKeyWeight target)
            (fulfillmentSG.step s.2.1.2.1 (Sum.inr idx)).2 at hSG
        omega
  have hInitCorr : AggregatorCorrInv orderGateway.init.2.1.2.1.1.2.2 := by
    intro k v h
    simp [orderGateway, gatewayProcessing, fulfillmentSG, scatterGather, scatterGatherBody,
          aggregator, Machine.loopScheduled, Machine.seq, Machine.sum, Machine.dimap] at h
  have hInitW : gatewayStateWeight target orderGateway.init = 0 := rfl
  have hFinal := hStep orderGateway.init inputs hInitCorr
  rw [hInitW, Nat.zero_add] at hFinal
  exact hFinal


/-! ### Contract Witness (Discharges `Spec.lean`) -/

/-- Certified witness proving `orderGateway` satisfies every law in `VerifiedOrderGateway`. -/
def verifiedOrderGateway : VerifiedOrderGateway where
  gateway := orderGateway
  stateWeight := gatewayStateWeight
  client_only_valid_standard := orderGateway_client_only_valid_standard
  restricted_never_to_client := orderGateway_restricted_never_to_client
  restricted_routed_to_compliance := orderGateway_restricted_routed_to_compliance
  no_double_receipt := orderGateway_no_double_receipt
  conserves_order := orderGateway_conserves_order

end Integration.Examples.OrderGateway
