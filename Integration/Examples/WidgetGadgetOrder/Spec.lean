import Integration.Core.Machine
import Integration.Core.Properties
import Integration.Components.Envelope
import Integration.Patterns.Aggregator

/-!
# Widget & Gadget Order (Composed Message Processor) — Frozen Specification (`Spec.lean`)

**HUMAN-OWNED CONTRACT.** AI agents must NOT edit this file without explicit human approval.
Any implementation in `Pipeline.lean` and proofs in `Proofs.lean` must satisfy every theorem
declared in `VerifiedWidgetGadgetProcessor` with zero `sorry` and zero custom axioms.
-/

namespace Integration.Examples.WidgetGadgetOrder

open Integration.Core
open Integration.Components
open Integration.Patterns

/-! ### Domain Types (Hohpe & Woolf Classic Widget & Gadget Scenario) -/

inductive ItemKind where
  | widget
  | gadget
  deriving DecidableEq, Repr

structure OrderLine where
  sku : String
  kind : ItemKind
  qty : Nat
  deriving DecidableEq, Repr

/-- Composite customer order: `corrId = orderId`, `payload = list of line items`. -/
abbrev CustomerOrder := Envelope Nat (List OrderLine)

structure PricedWidget where
  sku : String
  qty : Nat
  unitPriceCents : Nat
  warehouse : String
  deriving DecidableEq, Repr

structure PricedGadget where
  sku : String
  qty : Nat
  unitPriceCents : Nat
  warehouse : String
  deriving DecidableEq, Repr

abbrev PricedLine := PricedWidget ⊕ PricedGadget

/-! ### Frozen Verification Contract -/

/--
Specification contract that any implementation of the Widget & Gadget Composed Message
Processor must prove.
-/
structure VerifiedWidgetGadgetProcessor (expectedItems : Nat) where
  /-- The executable Composed Message Processor. -/
  processor : Machine CustomerOrder (AggregatorOutput Nat PricedLine)

  /-- State weight function counting buffered line items. -/
  stateItemCount : processor.State → Nat

  /--
  **Theorem 1 (Zero Line-Item Loss — Conservation):**
  Every line item in every submitted order is strictly accounted for across
  pending aggregation state and emitted outputs.
  -/
  conserves_items :
    Conserves processor
      (fun order => order.payload.length)
      stateItemCount
      (aggregatorOutputWeight (fun _ => 1))

  /--
  **Theorem 2 (Order Correlation Isolation):**
  Every completed confirmation for `orderId` contains at least `expectedItems` items
  and ONLY line items originating from that exact `orderId`.
  -/
  correlation_isolation :
    ∀ (orders : List CustomerOrder) (orderId : Nat) (items : List (Envelope Nat PricedLine)),
      AggregatorOutput.completed orderId items ∈ (processor.trace orders).2 →
      expectedItems ≤ items.length ∧ ∀ e ∈ items, e.corrId = orderId

  /--
  **Theorem 3 (At-Most-Once Order Confirmation):**
  Across ANY sequence of submitted orders (even duplicated `orderId`s),
  each `orderId` is confirmed at most once.
  -/
  single_confirmation :
    ∀ (orders : List CustomerOrder),
      (completedKeys (processor.trace orders).2).Nodup

end Integration.Examples.WidgetGadgetOrder
