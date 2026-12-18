import Integration.Examples.WidgetGadgetOrder.Pipeline

/-!
# Widget & Gadget Order — Formal Proofs (`Proofs.lean`)

**AGENT-EDITABLE PROOFS.** Discharges every frozen theorem declared in
`Integration.Examples.WidgetGadgetOrder.Spec` (`VerifiedWidgetGadgetProcessor`),
plus exclusive inventory routing.
-/

namespace Integration.Examples.WidgetGadgetOrder

open Integration.Core
open Integration.Components
open Integration.Patterns

/-! ### Proof 1: Exclusive Routing to Widget vs. Gadget Inventory -/

theorem widgetGadget_inventory_exclusivity (f : Fragment Nat OrderLine) :
    (f.payload.kind = .widget →
      ((contentBasedRouter routeOrderLine).step () f).2 = [Sum.inl ⟨f.corrId, f.payload⟩]) ∧
    (f.payload.kind = .gadget →
      ((contentBasedRouter routeOrderLine).step () f).2 = [Sum.inr ⟨f.corrId, f.payload⟩]) := by
  constructor
  · intro hw
    simp [contentBasedRouter, routeOrderLine, Machine.lift, Machine.liftMany, hw]
  · intro hg
    simp [contentBasedRouter, routeOrderLine, Machine.lift, Machine.liftMany, hg]

/-! ### Proof 2: Zero Line-Item Loss (Pure Compositional Conservation) -/

/-- Total line items stored in `widgetGadgetProcessor`'s state (all reside in Aggregator.pending). -/
def wgStateItemCount {expectedItems : Nat}
    (s : (widgetGadgetProcessor expectedItems).State) : Nat :=
  aggregatorStateWeight (fun _ => 1) s.2

theorem widgetGadget_conserves_items (expectedItems : Nat) :
    Conserves (widgetGadgetProcessor expectedItems)
      (fun order => order.payload.length)
      wgStateItemCount
      (aggregatorOutputWeight (fun _ => 1)) := by
  have hSplit : Conserves (envelopeSplitter (K := Nat) (fun items : List OrderLine => items))
      (fun order => order.payload.length) (fun _ => 0) (fun _ => 1) := by
    apply envelopeSplitter_conserves Nat (fun items : List OrderLine => items)
      (fun items => items.length) (fun _ => 1)
    intro items
    induction items with
    | nil => rfl
    | cons _ t ih => simp [listWeight_cons, ih]; omega
  have hRoute : Conserves (contentBasedRouter routeOrderLine)
      (fun _ => 1) (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 1)) := by
    apply contentBasedRouter_conserves
    intro f
    cases hk : f.payload.kind <;> simp [routeOrderLine, hk]
  have hInv : Conserves
      (envelopeTranslator (K := Nat) priceWidget ⊕ₘ envelopeTranslator (K := Nat) priceGadget)
      (Sum.elim (fun _ => 1) (fun _ => 1))
      (fun _ => 0 + 0)
      (Sum.elim (fun _ => 1) (fun _ => 1)) :=
    Conserves.sum
      (messageTranslator_conserves _ (fun _ => 1) (fun _ => 1) (fun _ => rfl))
      (messageTranslator_conserves _ (fun _ => 1) (fun _ => 1) (fun _ => rfl))
  have hMerge : Conserves (messageTranslator mergePricedLine)
      (Sum.elim (fun _ => 1) (fun _ => 1)) (fun _ => 0) (fun _ => 1) := by
    apply messageTranslator_conserves
    intro x
    cases x <;> rfl
  have hPre := Conserves.seq hSplit (Conserves.seq hRoute (Conserves.seq hInv hMerge))
  have hAgg := aggregator_conserves (K := Nat) (P := PricedLine) expectedItems (fun _ => 1)
  have hAll := Conserves.seq hPre hAgg
  exact {
    step_conserves := fun s i => by
      have h := hAll.step_conserves s i
      change wgStateItemCount s + i.payload.length =
        wgStateItemCount ((widgetGadgetProcessor expectedItems).step s i).1 +
        listWeight (aggregatorOutputWeight (fun _ => 1))
          ((widgetGadgetProcessor expectedItems).step s i).2
      change (0 + (0 + (0 + 0 + 0)) + wgStateItemCount s) + i.payload.length =
        (0 + (0 + (0 + 0 + 0)) + wgStateItemCount ((widgetGadgetProcessor expectedItems).step s i).1) +
        listWeight (aggregatorOutputWeight (fun _ => 1))
          ((widgetGadgetProcessor expectedItems).step s i).2 at h
      omega
  }

/-! ### Proof 3: Correlation Isolation & At-Most-Once Order Confirmation -/

/-- Projection lemma: `widgetGadgetProcessor` outputs equal running `aggregator` on the pre-stage outputs. -/
theorem widgetGadget_trace_eq_aggregator (expectedItems : Nat) (orders : List CustomerOrder) :
    ((widgetGadgetProcessor expectedItems).trace orders).2 =
      ((aggregator Nat PricedLine expectedItems).trace (widgetGadgetPreStages.trace orders).2).2 := by
  have h := Machine.seq_runList widgetGadgetPreStages (aggregator Nat PricedLine expectedItems)
    widgetGadgetPreStages.init (aggregator Nat PricedLine expectedItems).init orders
  exact congrArg Prod.snd h

theorem widgetGadget_correlation_isolation (expectedItems : Nat) (orders : List CustomerOrder)
    (orderId : Nat) (items : List (Envelope Nat PricedLine))
    (h : AggregatorOutput.completed orderId items ∈
          ((widgetGadgetProcessor expectedItems).trace orders).2) :
    expectedItems ≤ items.length ∧ ∀ e ∈ items, e.corrId = orderId := by
  rw [widgetGadget_trace_eq_aggregator] at h
  exact aggregator_correlation_isolation expectedItems (widgetGadgetPreStages.trace orders).2 orderId items h

theorem widgetGadget_single_confirmation (expectedItems : Nat) (orders : List CustomerOrder) :
    (completedKeys ((widgetGadgetProcessor expectedItems).trace orders).2).Nodup := by
  rw [widgetGadget_trace_eq_aggregator]
  exact aggregator_no_duplicate_completion expectedItems (widgetGadgetPreStages.trace orders).2

/-! ### Contract Witness (Discharges `Spec.lean`) -/

/-- Certified witness proving `widgetGadgetProcessor` satisfies `VerifiedWidgetGadgetProcessor`. -/
def verifiedWidgetGadgetProcessor (expectedItems : Nat) :
    VerifiedWidgetGadgetProcessor expectedItems where
  processor := widgetGadgetProcessor expectedItems
  stateItemCount := wgStateItemCount
  conserves_items := widgetGadget_conserves_items expectedItems
  correlation_isolation := widgetGadget_correlation_isolation expectedItems
  single_confirmation := widgetGadget_single_confirmation expectedItems

end Integration.Examples.WidgetGadgetOrder
