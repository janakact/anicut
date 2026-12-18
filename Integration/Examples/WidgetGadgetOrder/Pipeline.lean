import Integration.Examples.WidgetGadgetOrder.Spec
import Integration.Patterns.Translator
import Integration.Patterns.Router
import Integration.Patterns.Splitter

/-!
# Widget & Gadget Order (Composed Message Processor) — Implementation (`Pipeline.lean`)

**AGENT-EDITABLE IMPLEMENTATION.** From Gregor Hohpe & Bobby Woolf,
*Enterprise Integration Patterns* (Chapter 8, "Composed Message Processor"):
```text
                                 ┌── Widget ──► Widget Inventory ──┐
Order ──► Splitter ──► Router ───┤                                 ├──► Aggregator ──► Order Confirmation
                                 └── Gadget ──► Gadget Inventory ──┘         │
                                                                             └──► Duplicate Audit
```
-/

namespace Integration.Examples.WidgetGadgetOrder

open Integration.Core
open Integration.Components
open Integration.Patterns

/-! ### Pure Inventory Processing & Routing Rules -/

def routeOrderLine (f : Fragment Nat OrderLine) :
    Envelope Nat OrderLine ⊕ Envelope Nat OrderLine :=
  match f.payload.kind with
  | .widget => Sum.inl ⟨f.corrId, f.payload⟩
  | .gadget => Sum.inr ⟨f.corrId, f.payload⟩

def priceWidget (line : OrderLine) : PricedWidget :=
  { sku := line.sku, qty := line.qty, unitPriceCents := 1000, warehouse := "WIDGET-WH" }

def priceGadget (line : OrderLine) : PricedGadget :=
  { sku := line.sku, qty := line.qty, unitPriceCents := 2500, warehouse := "GADGET-WH" }

def mergePricedLine :
    Envelope Nat PricedWidget ⊕ Envelope Nat PricedGadget → Envelope Nat PricedLine
  | .inl e => ⟨e.corrId, .inl e.payload⟩
  | .inr e => ⟨e.corrId, .inr e.payload⟩

/-! ### Composed Message Processor Assembly -/

/-- Stateless front half: `Splitter >>> Content-Based Router >>> (WidgetInv ⊕ₘ GadgetInv) >>> Merge`. -/
def widgetGadgetPreStages : Machine CustomerOrder (Envelope Nat PricedLine) :=
  envelopeSplitter (K := Nat) (fun items : List OrderLine => items) >>>
  contentBasedRouter routeOrderLine >>>
  (envelopeTranslator (K := Nat) priceWidget ⊕ₘ envelopeTranslator (K := Nat) priceGadget) >>>
  messageTranslator mergePricedLine

/--
Complete Hohpe & Woolf **Composed Message Processor** for Widget & Gadget orders:
splits each order into line items, routes Widgets vs. Gadgets to separate inventories,
and reassembles each order in the correlated Aggregator.
-/
def widgetGadgetProcessor (expectedItems : Nat) :
    Machine CustomerOrder (AggregatorOutput Nat PricedLine) :=
  widgetGadgetPreStages >>> aggregator Nat PricedLine expectedItems

end Integration.Examples.WidgetGadgetOrder
