import Lean.Data.Json
import Integration.Compile.Manifest
import Integration.Compile.Reflect
import Examples.WidgetGadgetOrder

/-!
# Widget & Gadget Order (Composed Message Processor) — Single-Source Manifest (`Manifest.lean`)

Single source of truth for Hohpe & Woolf's Chapter 8 Composed Message Processor
(`expectedItems = 2`), compiled directly into the generic Rust server & browser simulator.
-/

namespace Examples.WidgetGadgetOrder

open Integration.Core
open Integration.Components
open Integration.Patterns
open Integration.Compile
open Integration.Compile.Reflect
open Lean (Json)

/-- Concrete instantiated processor expecting 2 line items per order confirmation. -/
def widgetGadgetDemo : Machine CustomerOrder (AggregatorOutput Nat PricedLine) :=
  widgetGadgetProcessor 2

def widgetGadgetTopology : TopologyIR := {
  width := 1080
  height := 450
  nodes := [
    { id := "wg-in", kind := "source", x := 85, y := 240,
      title := "Customer Order", subtitle := "orderId + line items",
      description := "Composite customer order carrying orderId and one or more Widget/Gadget line items." },
    { id := "wg-split", kind := "splitter", x := 255, y := 240,
      title := "Splitter", subtitle := "envelopeSplitter",
      description := "Splits each composite CustomerOrder into individual correlated item fragments preserving orderId." },
    { id := "wg-router", kind := "router", x := 430, y := 240,
      title := "Item Router", subtitle := "widget ⊕ gadget",
      description := "Exclusive Content-Based Router sending Widgets to Widget Inventory and Gadgets to Gadget Inventory." },
    { id := "wg-wid", kind := "translator", x := 615, y := 130, labelPos := "above",
      title := "Widget Inventory", subtitle := "$10 · WIDGET-WH",
      description := "Priced Widget fulfillment translator assigning $10.00 unit price and WIDGET-WH warehouse." },
    { id := "wg-gad", kind := "translator", x := 615, y := 345,
      title := "Gadget Inventory", subtitle := "$25 · GADGET-WH",
      description := "Priced Gadget fulfillment translator assigning $25.00 unit price and GADGET-WH warehouse." },
    { id := "wg-agg", kind := "stateful", x := 795, y := 240,
      title := "Aggregator", subtitle := "correlate (n = 2)",
      description := "Stateful correlated Aggregator reassembling priced items by orderId with a completed ledger preventing duplicates." },
    { id := "wg-ok", kind := "sink", x := 985, y := 145, labelPos := "above", portId := "completed",
      title := "Order Confirmation", subtitle := "completed",
      description := "Emits at most one confirmation per orderId once 2 priced items for that orderId arrive." },
    { id := "wg-dup", kind := "sink", x := 985, y := 335, portId := "lateDuplicate",
      title := "Duplicate Audit", subtitle := "lateDuplicate",
      description := "Explicit audit sink capturing late or replayed line items after an orderId has already confirmed." }
  ]
  edges := [
    { id := "we-1", src := "wg-in",     dst := "wg-split",  curveOffset := -14 },
    { id := "we-2", src := "wg-split",  dst := "wg-router", curveOffset := 14, label := "fragments" },
    { id := "we-3", src := "wg-router", dst := "wg-wid",    curveOffset := -26, label := "widget" },
    { id := "we-4", src := "wg-router", dst := "wg-gad",    curveOffset := 26, label := "gadget" },
    { id := "we-5", src := "wg-wid",    dst := "wg-agg",    curveOffset := -22 },
    { id := "we-6", src := "wg-gad",    dst := "wg-agg",    curveOffset := 22 },
    { id := "we-7", src := "wg-agg",    dst := "wg-ok",     curveOffset := -18, label := "n = 2", portId := "completed" },
    { id := "we-8", src := "wg-agg",    dst := "wg-dup",    curveOffset := 18, label := "already done", portId := "lateDuplicate" }
  ]
}

def compiledWidgetGadget : CompiledMachine CustomerOrder (AggregatorOutput Nat PricedLine) :=
  { machine := widgetGadgetDemo, topology := widgetGadgetTopology }

theorem compiledWidgetGadget_eq : compiledWidgetGadget.machine = widgetGadgetProcessor 2 := rfl

def widgetGadgetManifest : PipelineManifest := {
  id := "widget-gadget"
  title := "Widget & Gadget Composed Message Processor"
  subtitle := "Hohpe & Woolf Ch. 8 — Splitter → Router → Dual Inventory → Correlated Aggregator"
  description := "Classic Enterprise Integration Patterns example: splits composite orders into Widget and Gadget line items, routes each to its specialized inventory, and reassembles correlated confirmations (threshold = 2 items) with zero loss and at-most-once completion."
  specFile := "Examples/WidgetGadgetOrder/Spec.lean"
  isStateful := true
  inputTypeName := "CustomerOrder (1-item or 2-item batch)"
  inputSchema := [
    { name := "orderId", label := "Order ID", fieldType := .nat, defaultValue := "301", description := "Correlation ID grouping line items into one order" },
    { name := "sku",     label := "Item SKU", fieldType := .string, defaultValue := "W-100", description := "Line item SKU code" },
    { name := "kind",    label := "Item Kind", fieldType := .enum ["widget", "gadget"], defaultValue := "widget", description := "Routes exclusively to Widget Inventory or Gadget Inventory" },
    { name := "qty",     label := "Quantity", fieldType := .nat, defaultValue := "2", description := "Item quantity" }
  ]
  ports := [
    { id := "completed", label := "Order Confirmation", accent := "jade",
      description := "Completed orders once 2 correlated items arrive (strict correlation isolation, at most once per orderId)." },
    { id := "lateDuplicate", label := "Duplicate Audit", accent := "azurite",
      description := "Late or replayed line items arriving for an already-confirmed orderId." }
  ]
  topology := widgetGadgetTopology
  presets := [
    { label := "+ Widget Item (#301)",
      description := "First item for order #301 (buffers in Aggregator pending count = 1)",
      inputJson := "{\"orderId\":301,\"sku\":\"W-100\",\"kind\":\"widget\",\"qty\":2}" },
    { label := "+ Gadget Item (#301)",
      description := "Second item for order #301 (completes order #301 on Order Confirmation!)",
      inputJson := "{\"orderId\":301,\"sku\":\"G-200\",\"kind\":\"gadget\",\"qty\":1}" },
    { label := "+ Interleaved Widget (#302)",
      description := "Interleaved order #302 (isolated from #301 by correlation ID)",
      inputJson := "{\"orderId\":302,\"sku\":\"W-550\",\"kind\":\"widget\",\"qty\":4}" },
    { label := "+ Replay Item (#301)",
      description := "Late duplicate for already-completed #301 → routed to Duplicate Audit",
      inputJson := "{\"orderId\":301,\"sku\":\"W-999\",\"kind\":\"widget\",\"qty\":1}" }
  ]
  sampleScenario := String.intercalate "\n" [
    "{\"orderId\":301,\"sku\":\"W-100\",\"kind\":\"widget\",\"qty\":2}",
    "{\"orderId\":302,\"sku\":\"G-500\",\"kind\":\"gadget\",\"qty\":3}",
    "weight 301",
    "{\"orderId\":301,\"sku\":\"G-200\",\"kind\":\"gadget\",\"qty\":1}",
    "{\"orderId\":302,\"sku\":\"W-550\",\"kind\":\"widget\",\"qty\":4}",
    "{\"orderId\":301,\"sku\":\"W-LATE\",\"kind\":\"widget\",\"qty\":1}"
  ]
  theorems := [
    kernelTheorem% Examples.WidgetGadgetOrder.widgetGadget_inventory_exclusivity
      "Exclusive Widget vs. Gadget Inventory Routing",
    kernelTheorem% Examples.WidgetGadgetOrder.widgetGadget_conserves_items
      "Zero Line-Item Loss (Compositional Conservation)",
    kernelTheorem% Examples.WidgetGadgetOrder.widgetGadget_correlation_isolation
      "Strict Order Correlation Isolation",
    kernelTheorem% Examples.WidgetGadgetOrder.widgetGadget_single_confirmation
      "At-Most-Once Order Confirmation",
    kernelTheorem% Examples.WidgetGadgetOrder.verifiedWidgetGadgetProcessor
      "Full Frozen Spec Witness (Spec.lean)"
  ]
}

private def itemKindFromString : String → Except String ItemKind
  | "widget" => .ok .widget
  | "gadget" => .ok .gadget
  | other    => .error s!"Unknown ItemKind `{other}` (expected `widget` or `gadget`)"

def decodeCustomerOrder (raw : String) : Except String CustomerOrder := do
  let j ← Json.parse raw
  let orderId ← j.getObjValAs? Nat "orderId"
  let sku     ← j.getObjValAs? String "sku"
  let kindStr ← j.getObjValAs? String "kind"
  let qty     ← j.getObjValAs? Nat "qty"
  let kind    ← itemKindFromString kindStr
  return ⟨orderId, [{ sku, kind, qty }]⟩

private def pricedLineToJson : PricedLine → String
  | .inl w => jsonObj [
      ("kind", jsonStr "widget"), ("sku", jsonStr w.sku),
      ("qty", toString w.qty), ("unitPriceCents", toString w.unitPriceCents),
      ("warehouse", jsonStr w.warehouse)
    ]
  | .inr g => jsonObj [
      ("kind", jsonStr "gadget"), ("sku", jsonStr g.sku),
      ("qty", toString g.qty), ("unitPriceCents", toString g.unitPriceCents),
      ("warehouse", jsonStr g.warehouse)
    ]

def encodeWidgetGadgetOutput : AggregatorOutput Nat PricedLine → RoutedOutput
  | .completed k items =>
    { port := "completed"
      payload := jsonObj [
        ("kind", jsonStr "completed"),
        ("orderId", toString k),
        ("itemCount", toString items.length),
        ("items", jsonArr (items.map fun e => pricedLineToJson e.payload))
      ]
      highlightNodes := ["wg-in", "wg-split", "wg-router", "wg-wid", "wg-gad", "wg-agg", "wg-ok"]
      highlightEdges := ["we-1", "we-2", "we-3", "we-4", "we-5", "we-6", "we-7"] }
  | .lateDuplicate env =>
    { port := "lateDuplicate"
      payload := jsonObj [
        ("kind", jsonStr "lateDuplicate"),
        ("orderId", toString env.corrId),
        ("item", pricedLineToJson env.payload)
      ]
      highlightNodes := ["wg-in", "wg-split", "wg-router", "wg-agg", "wg-dup"]
      highlightEdges := ["we-1", "we-2", "we-8"] }

def spawnWidgetGadgetLive : Unit → LivePipeline := fun _ => {
  S := widgetGadgetDemo.State
  state := widgetGadgetDemo.init
  stepJson := fun s raw => do
    let ord ← decodeCustomerOrder raw
    let (s', outs) := widgetGadgetDemo.step s ord
    return (s', outs.map encodeWidgetGadgetOutput)
  deliver := fun s _ => (s, [])
  drain := fun s => (s, [])
  inflight := fun s => wgStateItemCount s
  weightOf := fun s target =>
    match s.2.pending.lookup target with
    | some items => items.length
    | none => 0
}

def widgetGadgetRegistration : PipelineRegistration := {
  manifest := widgetGadgetManifest
  spawn := spawnWidgetGadgetLive
}

end Examples.WidgetGadgetOrder
