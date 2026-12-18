import Integration
import Integration.Tools.HtmlTemplate

/-!
# Lean 4 Proof Visualizer Generator (`integration-viz`)

Generates an interactive *Guóhuà*-themed HTML Proof Visualizer (`docs/integration-report.html`)
featuring TWO complete formally verified examples:
1. **Simple Pipeline (Start Here):** Clinical Data Anonymization Pipeline
   (`Integration/Examples/MedicalPipeline.lean` — 7 nodes, 3 stateless EIP stages, 3 crisp proofs).
2. **Advanced Stateful Pipeline:** Order & Payment Gateway
   (`Integration/Examples/OrderGateway.lean` — 13 nodes with async Scatter-Gather & Aggregator,
   4 end-to-end proofs).

Every node has a distinct boxless EIP shape (`source`, `filter`, `router`, `translator`,
`splitter`, `stateful`, `sink`), connected by curved brushstroke arcs.
-/

namespace Integration.Tools

open Integration.Core
open Integration.Components
open Integration.Patterns
open Integration.Examples.MedicalPipeline
open Integration.Examples.WidgetGadgetOrder
open Integration.Examples.OrderGateway

/--
Compile-time verification anchor: every theorem visualized across ALL THREE examples
is directly referenced and type-checked here by the Lean 4 kernel.
-/
private theorem verifiedProofAnchors : True := by
  -- Example 1 (EIP Book Classic): Widget & Gadget Order (Composed Message Processor)
  let _ := @widgetGadget_inventory_exclusivity
  let _ := @widgetGadget_conserves_items
  let _ := @widgetGadget_trace_eq_aggregator
  let _ := @widgetGadget_correlation_isolation
  let _ := @widgetGadget_single_confirmation
  -- Example 2 (Simple Stateless): Clinical Data Anonymization Pipeline
  let _ := @medicalPipeline_fuses_to_single_pass
  let _ := @medicalPipeline_trace
  let _ := @medicalPipeline_public_only_consented
  let _ := @medicalPipeline_unconsented_never_public
  let _ := @medicalPipeline_conserves_record
  let _ := @medicalPipeline_count_preserved
  -- Example 3 (Advanced Async + Rust FFI): Order & Payment Gateway
  let _ := @orderGateway_no_double_receipt
  let _ := @orderGateway_receiptIds_eq_sg
  let _ := @clientReceiptIds_map_redact
  let _ := @orderGateway_restricted_never_to_client
  let _ := @orderGateway_client_only_valid_standard
  let _ := @orderGateway_restricted_routed_to_compliance
  let _ := @orderGateway_conserves_order
  let _ := @fulfillmentSG_preserves_SGAllMatch
  let _ := @scatterGather_no_duplicate_completion
  let _ := @scatterGather_outputs_eq_aggregator_run
  let _ := @scatterGather_correlation_isolation
  let _ := @scatterGather_conserves_key
  let _ := @aggregator_no_duplicate_completion
  let _ := @aggregator_runList_completed_nodup
  let _ := @aggregator_conserves
  let _ := @lossyFilter_not_conserves
  let _ := @Conserves.seq
  let _ := @Conserves.sum
  let _ := @Conserves.loopScheduled
  trivial

private def jsonEsc (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ => acc.push c) ""

private def jsonStr (s : String) : String :=
  "\"" ++ jsonEsc s ++ "\""

private def jsonArr (items : List String) : String :=
  "[" ++ String.intercalate "," items ++ "]"

private structure GraphNode where
  id : String
  kind : String -- source | filter | router | translator | splitter | stateful | sink
  x : Nat
  y : Nat
  title : String
  subtitle : String
  labelPos : String := "below" -- below | above | right

private structure GraphEdge where
  id : String
  d : String
  label : String := ""
  lx : Nat := 0
  ly : Nat := 0

private structure PipelineGraph where
  width : Nat
  height : Nat
  groupLabel : String := ""
  gx : Nat := 0
  gy : Nat := 0
  gw : Nat := 0
  gh : Nat := 0
  nodes : List GraphNode
  edges : List GraphEdge

private structure ProofStep where
  layerTag : String
  title : String
  method : String
  location : String
  invariantLabel : String
  intuition : String
  hypotheses : List String
  goal : String
  leanCode : String
  scopeNodes : List String
  dischargedNodes : List String
  excludedNodes : List String
  scopeEdges : List String
  dischargedEdges : List String
  excludedEdges : List String
  bugTitle : String := ""
  bugDesc : String := ""
  bugError : String := ""
  bugNodes : List String := []
  bugEdges : List String := []

private structure ProofFlow where
  shortTitle : String
  theoremName : String
  proofBrief : String
  statement : String
  meaning : String
  steps : List ProofStep

private structure PipelineExample where
  tag : String
  title : String
  description : String
  flowSummary : String
  pipelineBrief : String
  graph : PipelineGraph
  flows : List ProofFlow

private def graphNodeToJson (n : GraphNode) : String :=
  "{" ++
  "\"id\":" ++ jsonStr n.id ++ "," ++
  "\"kind\":" ++ jsonStr n.kind ++ "," ++
  s!"\"x\":{n.x},\"y\":{n.y}," ++
  "\"title\":" ++ jsonStr n.title ++ "," ++
  "\"subtitle\":" ++ jsonStr n.subtitle ++ "," ++
  "\"labelPos\":" ++ jsonStr n.labelPos ++
  "}"

private def graphEdgeToJson (e : GraphEdge) : String :=
  "{" ++
  "\"id\":" ++ jsonStr e.id ++ "," ++
  "\"d\":" ++ jsonStr e.d ++ "," ++
  "\"label\":" ++ jsonStr e.label ++ "," ++
  s!"\"lx\":{e.lx},\"ly\":{e.ly}" ++
  "}"

private def pipelineGraphToJson (g : PipelineGraph) : String :=
  "{" ++
  s!"\"width\":{g.width},\"height\":{g.height}," ++
  "\"groupLabel\":" ++ jsonStr g.groupLabel ++ "," ++
  s!"\"gx\":{g.gx},\"gy\":{g.gy},\"gw\":{g.gw},\"gh\":{g.gh}," ++
  "\"nodes\":" ++ jsonArr (g.nodes.map graphNodeToJson) ++ "," ++
  "\"edges\":" ++ jsonArr (g.edges.map graphEdgeToJson) ++
  "}"

private def proofStepToJson (st : ProofStep) : String :=
  "{" ++
  "\"layerTag\":" ++ jsonStr st.layerTag ++ "," ++
  "\"title\":" ++ jsonStr st.title ++ "," ++
  "\"method\":" ++ jsonStr st.method ++ "," ++
  "\"location\":" ++ jsonStr st.location ++ "," ++
  "\"invariantLabel\":" ++ jsonStr st.invariantLabel ++ "," ++
  "\"intuition\":" ++ jsonStr st.intuition ++ "," ++
  "\"hypotheses\":" ++ jsonArr (st.hypotheses.map jsonStr) ++ "," ++
  "\"goal\":" ++ jsonStr st.goal ++ "," ++
  "\"leanCode\":" ++ jsonStr st.leanCode ++ "," ++
  "\"scopeNodes\":" ++ jsonArr (st.scopeNodes.map jsonStr) ++ "," ++
  "\"dischargedNodes\":" ++ jsonArr (st.dischargedNodes.map jsonStr) ++ "," ++
  "\"excludedNodes\":" ++ jsonArr (st.excludedNodes.map jsonStr) ++ "," ++
  "\"scopeEdges\":" ++ jsonArr (st.scopeEdges.map jsonStr) ++ "," ++
  "\"dischargedEdges\":" ++ jsonArr (st.dischargedEdges.map jsonStr) ++ "," ++
  "\"excludedEdges\":" ++ jsonArr (st.excludedEdges.map jsonStr) ++ "," ++
  "\"bugTitle\":" ++ jsonStr st.bugTitle ++ "," ++
  "\"bugDesc\":" ++ jsonStr st.bugDesc ++ "," ++
  "\"bugError\":" ++ jsonStr st.bugError ++ "," ++
  "\"bugNodes\":" ++ jsonArr (st.bugNodes.map jsonStr) ++ "," ++
  "\"bugEdges\":" ++ jsonArr (st.bugEdges.map jsonStr) ++
  "}"

private def proofFlowToJson (pf : ProofFlow) : String :=
  "{" ++
  "\"shortTitle\":" ++ jsonStr pf.shortTitle ++ "," ++
  "\"theoremName\":" ++ jsonStr pf.theoremName ++ "," ++
  "\"proofBrief\":" ++ jsonStr pf.proofBrief ++ "," ++
  "\"statement\":" ++ jsonStr pf.statement ++ "," ++
  "\"meaning\":" ++ jsonStr pf.meaning ++ "," ++
  "\"steps\":" ++ jsonArr (pf.steps.map proofStepToJson) ++
  "}"

private def exampleToJson (ex : PipelineExample) : String :=
  "{" ++
  "\"tag\":" ++ jsonStr ex.tag ++ "," ++
  "\"title\":" ++ jsonStr ex.title ++ "," ++
  "\"description\":" ++ jsonStr ex.description ++ "," ++
  "\"flowSummary\":" ++ jsonStr ex.flowSummary ++ "," ++
  "\"pipelineBrief\":" ++ jsonStr ex.pipelineBrief ++ "," ++
  "\"graph\":" ++ pipelineGraphToJson ex.graph ++ "," ++
  "\"flows\":" ++ jsonArr (ex.flows.map proofFlowToJson) ++
  "}"

/-! ### Example 1 (EIP Book Classic): Widget & Gadget Order (Hohpe & Woolf, Ch. 8) -/

private def widgetGadgetGraph : PipelineGraph :=
  { width := 1060
    height := 395
    nodes :=
      [ { id := "wg-input",    kind := "source",     x := 80,  y := 205, title := "Customer Order",    subtitle := "orderId + List OrderLine", labelPos := "below" }
      , { id := "wg-splitter", kind := "splitter",   x := 245, y := 205, title := "Splitter",          subtitle := "envelopeSplitter",         labelPos := "below" }
      , { id := "wg-router",   kind := "router",     x := 420, y := 205, title := "Content Router",    subtitle := "Widget vs Gadget",         labelPos := "below" }
      , { id := "wg-widget",   kind := "translator", x := 615, y := 118, title := "Widget Inventory",  subtitle := "WIDGET-WH ($10)",          labelPos := "above" }
      , { id := "wg-gadget",   kind := "translator", x := 615, y := 292, title := "Gadget Inventory",  subtitle := "GADGET-WH ($25)",          labelPos := "below" }
      , { id := "wg-agg",      kind := "stateful",   x := 805, y := 205, title := "Aggregator",        subtitle := "correlates orderId",       labelPos := "below" }
      , { id := "wg-confirm",  kind := "sink",       x := 975, y := 132, title := "Order Confirmation",subtitle := "completed order",          labelPos := "above" }
      , { id := "wg-dup",      kind := "sink",       x := 975, y := 282, title := "Duplicate Audit",   subtitle := "lateDuplicate",            labelPos := "below" }
      ]
    edges :=
      [ { id := "wg-e-in-split",     d := "M 96 205 Q 168 188, 229 205" }
      , { id := "wg-e-split-route",  d := "M 261 205 Q 336 222, 404 205", label := "fragments",    lx := 312, ly := 228 }
      , { id := "wg-e-route-widget", d := "M 434 196 Q 515 132, 599 120", label := "Widget",       lx := 490, ly := 136 }
      , { id := "wg-e-route-gadget", d := "M 434 214 Q 515 278, 599 290", label := "Gadget",       lx := 490, ly := 282 }
      , { id := "wg-e-widget-agg",   d := "M 631 122 Q 722 142, 792 195", label := "PricedWidget", lx := 692, ly := 136 }
      , { id := "wg-e-gadget-agg",   d := "M 631 288 Q 722 268, 792 215", label := "PricedGadget", lx := 692, ly := 282 }
      , { id := "wg-e-agg-confirm",  d := "M 821 198 Q 898 160, 959 136", label := "completed",    lx := 868, ly := 152 }
      , { id := "wg-e-agg-dup",      d := "M 821 212 Q 898 250, 959 278", label := "duplicate",    lx := 868, ly := 268 }
      ] }

private def wgExclusivityFlow : ProofFlow :=
  { shortTitle := "1. Exclusive Widget / Gadget Routing"
    theoremName := "widgetGadget_inventory_exclusivity"
    proofBrief := "Widgets route exclusively to Widget Inventory (Sum.inl) and Gadgets exclusively to Gadget Inventory (Sum.inr). Proved by disjoint Sum coproduct reduction on `routeOrderLine`."
    statement := "theorem widgetGadget_inventory_exclusivity (f : Fragment Nat OrderLine) :\n    (f.payload.kind = .widget → ((contentBasedRouter routeOrderLine).step () f).2 = [Sum.inl ⟨f.corrId, f.payload⟩]) ∧\n    (f.payload.kind = .gadget → ((contentBasedRouter routeOrderLine).step () f).2 = [Sum.inr ⟨f.corrId, f.payload⟩])"
    meaning := "In Hohpe & Woolf's classic Composed Message Processor, Widgets are routed EXCLUSIVELY to Widget Inventory and Gadgets EXCLUSIVELY to Gadget Inventory — never misrouted or duplicated."
    steps :=
      [ { layerTag := "Widget Branch"
          title := "Widget Fragments Route Exclusively to Left Branch"
          method := "Branch Reduction"
          location := "Integration/Examples/WidgetGadgetOrder.lean:114-123"
          invariantLabel := "kind = .widget ⇒ [Sum.inl ...] (Gadget Inventory receives 0)"
          intuition := "When a split fragment has `kind = .widget`, `routeOrderLine` reduces deterministically to `Sum.inl`. Because `Sum` is a disjoint algebraic coproduct, `envelopeTranslator priceGadget` on the right branch cannot be triggered."
          hypotheses :=
            [ "f : Fragment Nat OrderLine"
            , "hw : f.payload.kind = ItemKind.widget" ]
          goal := "⊢ ((contentBasedRouter routeOrderLine).step () f).2 = [Sum.inl ⟨f.corrId, f.payload⟩]"
          leanCode := "intro hw\nsimp [contentBasedRouter, routeOrderLine, Machine.lift, Machine.liftMany, hw]"
          scopeNodes := ["wg-router", "wg-widget"]
          dischargedNodes := []
          excludedNodes := ["wg-gadget"]
          scopeEdges := ["wg-e-route-widget", "wg-e-widget-agg"]
          dischargedEdges := []
          excludedEdges := ["wg-e-route-gadget", "wg-e-gadget-agg"] }
      , { layerTag := "Gadget Branch (QED)"
          title := "Gadget Fragments Route Exclusively to Right Branch"
          method := "Branch Reduction"
          location := "Integration/Examples/WidgetGadgetOrder.lean:124-126"
          invariantLabel := "kind = .gadget ⇒ [Sum.inr ...] (Widget Inventory receives 0)"
          intuition := "Symmetrically, when `kind = .gadget`, `routeOrderLine` reduces to `Sum.inr`, dispatching exclusively to Gadget Inventory (`GADGET-WH`). Together both halves prove strict inventory separation. Zero goals remain (QED)!"
          hypotheses :=
            [ "f : Fragment Nat OrderLine"
            , "hg : f.payload.kind = ItemKind.gadget" ]
          goal := "⊢ ((contentBasedRouter routeOrderLine).step () f).2 = [Sum.inr ⟨f.corrId, f.payload⟩]\n✓ 0 goals remaining (QED!)"
          leanCode := "intro hg\nsimp [contentBasedRouter, routeOrderLine, Machine.lift, Machine.liftMany, hg]"
          scopeNodes := ["wg-router", "wg-gadget"]
          dischargedNodes := ["wg-widget"]
          excludedNodes := []
          scopeEdges := ["wg-e-route-gadget", "wg-e-gadget-agg"]
          dischargedEdges := ["wg-e-route-widget", "wg-e-widget-agg"]
          excludedEdges := [] }
      ]
  }

private def wgConservationFlow : ProofFlow :=
  { shortTitle := "2. Zero Line-Item Loss (Conservation)"
    theoremName := "widgetGadget_conserves_items"
    proofBrief := "Total line items submitted always equals pending items in Aggregator + confirmed items + duplicate audits. Proved purely by snapping local `Conserves` lemmas together via `Conserves.seq` and `Conserves.sum`."
    statement := "theorem widgetGadget_conserves_items (expectedItems : Nat) :\n    Conserves (widgetGadgetProcessor expectedItems)\n      (fun order => order.payload.length)\n      wgStateItemCount\n      (aggregatorOutputWeight (fun _ => 1))"
    meaning := "Every single Widget or Gadget line item inside every submitted order is strictly accounted for across Splitter → Router → Inventories → Aggregator (total items in = pending + confirmed + duplicate audits)."
    steps :=
      [ { layerTag := "Stage 1: Split"
          title := "Splitter Conserves Line-Item Count"
          method := "Pattern Conservation (`envelopeSplitter_conserves`)"
          location := "Integration/Examples/WidgetGadgetOrder.lean:141-149"
          invariantLabel := "order.payload.length = ∑ (fragments emitted)"
          intuition := "First, `envelopeSplitter_conserves` proves that decomposing an order's `List OrderLine` into sequenced `Fragment`s emits exactly `order.payload.length` fragments of weight 1 each—no line item is dropped during splitting."
          hypotheses :=
            [ "order : CustomerOrder  (contains `order.payload.length` line items)"
            , "listWeight (fun _ => 1) items = items.length" ]
          goal := "⊢ Conserves (envelopeSplitter id) (fun o => o.payload.length) (fun _ => 0) (fun _ => 1)"
          leanCode := "have hSplit := envelopeSplitter_conserves Nat id List.length (fun _ => 1) ...\n-- Proves 1 order of N items = N fragments of weight 1"
          scopeNodes := ["wg-input", "wg-splitter"]
          dischargedNodes := []
          excludedNodes := []
          scopeEdges := ["wg-e-in-split", "wg-e-split-route"]
          dischargedEdges := []
          excludedEdges := [] }
      , { layerTag := "Stage 2–3: Route & Price"
          title := "Router & Parallel Inventories Conserve Each Fragment"
          method := "Compositional `Conserves.sum` + `Conserves.seq`"
          location := "Integration/Examples/WidgetGadgetOrder.lean:150-169"
          invariantLabel := "1 fragment in = 1 priced line out (WidgetInv ⊕ₘ GadgetInv)"
          intuition := "`contentBasedRouter_conserves` preserves weight 1 across `Sum.inl`/`Sum.inr`, and `Conserves.sum` lifts the two pure inventory translators (`priceWidget ⊕ₘ priceGadget`) automatically without touching their internals."
          hypotheses :=
            [ "hRoute : Conserves (contentBasedRouter routeOrderLine) ..."
            , "hInv : Conserves (envelopeTranslator priceWidget ⊕ₘ envelopeTranslator priceGadget) ..."
            , "hPre := Conserves.seq hSplit (Conserves.seq hRoute (Conserves.seq hInv hMerge))" ]
          goal := "⊢ Conserves widgetGadgetPreStages (fun o => o.payload.length) (fun _ => 0) (fun _ => 1)"
          leanCode := "have hInv := Conserves.sum (messageTranslator_conserves ...) (messageTranslator_conserves ...)\nhave hPre := Conserves.seq hSplit (Conserves.seq hRoute (Conserves.seq hInv hMerge))"
          scopeNodes := ["wg-router", "wg-widget", "wg-gadget"]
          dischargedNodes := ["wg-input", "wg-splitter"]
          excludedNodes := []
          scopeEdges := ["wg-e-route-widget", "wg-e-route-gadget", "wg-e-widget-agg", "wg-e-gadget-agg"]
          dischargedEdges := ["wg-e-in-split", "wg-e-split-route"]
          excludedEdges := [] }
      , { layerTag := "Stage 4: Aggregate (QED)"
          title := "Snap Aggregator On via `Conserves.seq`"
          method := "Compositional Lifting (`Conserves.seq`)"
          location := "Integration/Examples/WidgetGadgetOrder.lean:170-183"
          invariantLabel := "∑ items submitted = pending items + confirmed items + duplicate audits"
          intuition := "Finally, `Conserves.seq hPre hAgg` snaps our verified `aggregator_conserves` theorem onto the end of the pipeline! Every line item is mathematically accounted for across pending buckets, completed confirmations, and duplicate audits. Zero goals remain (QED)!"
          hypotheses :=
            [ "hPre : Conserves widgetGadgetPreStages ..."
            , "hAgg : Conserves (aggregator Nat PricedLine expectedItems) (fun _ => 1) ..."
            , "hAll := Conserves.seq hPre hAgg" ]
          goal := "⊢ Conserves (widgetGadgetProcessor expectedItems) (fun o => o.payload.length) wgStateItemCount ...\n✓ 0 goals remaining (QED!)"
          leanCode := "have hAgg := aggregator_conserves (K := Nat) (P := PricedLine) expectedItems (fun _ => 1)\nhave hAll := Conserves.seq hPre hAgg\n-- Closes step_conserves in 1 line via `omega`!"
          scopeNodes := ["wg-agg", "wg-confirm", "wg-dup"]
          dischargedNodes := ["wg-input", "wg-splitter", "wg-router", "wg-widget", "wg-gadget"]
          excludedNodes := []
          scopeEdges := ["wg-e-agg-confirm", "wg-e-agg-dup"]
          dischargedEdges := ["wg-e-in-split", "wg-e-split-route", "wg-e-route-widget", "wg-e-route-gadget", "wg-e-widget-agg", "wg-e-gadget-agg"]
          excludedEdges := [] }
      ]
  }

private def wgCorrelationFlow : ProofFlow :=
  { shortTitle := "3. Order Correlation & Single Confirmation"
    theoremName := "widgetGadget_correlation_isolation & widgetGadget_single_confirmation"
    proofBrief := "No confirmation ever mixes line items from distinct orderIds, and each orderId confirms at most once. Factors the pipeline with `Machine.seq_runList` and reuses Aggregator's isolation & `Nodup` theorems directly."
    statement := "theorem widgetGadget_correlation_isolation : completed orderId items ∈ outs → ∀ e ∈ items, e.corrId = orderId\ntheorem widgetGadget_single_confirmation  : (completedKeys ((widgetGadgetProcessor n).trace orders).2).Nodup"
    meaning := "Lines from Order #1 and Order #2 can NEVER be mixed inside an Order Confirmation, and every orderId is confirmed at most once — proved in just 2 steps by `Machine.seq_runList`!"
    steps :=
      [ { layerTag := "Step 1"
          title := "Factor Pipeline Trace with `Machine.seq_runList`"
          method := "Category / Sequential Projection"
          location := "Integration/Examples/WidgetGadgetOrder.lean:188-193"
          invariantLabel := "trace (preStages >>> aggregator) = trace aggregator (trace preStages)"
          intuition := "Because `widgetGadgetProcessor n = widgetGadgetPreStages >>> aggregator n`, our core theorem `Machine.seq_runList` factors the entire pipeline in 2 lines: the final outputs are literally the outputs of `aggregator n` fed the stream produced by `widgetGadgetPreStages`."
          hypotheses :=
            [ "orders : List CustomerOrder"
            , "Machine.seq_runList : (a >>> b).runList (sA, sB) xs = ..." ]
          goal := "⊢ ((widgetGadgetProcessor n).trace orders).2 = ((aggregator n).trace (widgetGadgetPreStages.trace orders).2).2"
          leanCode := "theorem widgetGadget_trace_eq_aggregator (expectedItems : Nat) (orders : List CustomerOrder) :\n    ((widgetGadgetProcessor expectedItems).trace orders).2 =\n      ((aggregator Nat PricedLine expectedItems).trace (widgetGadgetPreStages.trace orders).2).2 := by\n  have h := Machine.seq_runList widgetGadgetPreStages (aggregator Nat PricedLine expectedItems) ...\n  exact congrArg Prod.snd h"
          scopeNodes := ["wg-input", "wg-splitter", "wg-router", "wg-widget", "wg-gadget"]
          dischargedNodes := ["wg-agg"]
          excludedNodes := []
          scopeEdges := ["wg-e-in-split", "wg-e-split-route", "wg-e-route-widget", "wg-e-route-gadget", "wg-e-widget-agg", "wg-e-gadget-agg"]
          dischargedEdges := []
          excludedEdges := [] }
      , { layerTag := "Step 2 (QED)"
          title := "Apply Aggregator's Verified Isolation & Nodup Theorems"
          method := "Theorem Reuse"
          location := "Integration/Examples/WidgetGadgetOrder.lean:200-217"
          invariantLabel := "∀ e ∈ items, e.corrId = orderId  ∧  (completedKeys outs).Nodup"
          intuition := "Once factored, BOTH end-to-end properties close in a single line each by reusing `aggregator_correlation_isolation` and `aggregator_no_duplicate_completion`—zero re-proving needed! This shows the power of compositional verification."
          hypotheses :=
            [ "aggregator_correlation_isolation : completed k items → ∀ e ∈ items, e.corrId = k"
            , "aggregator_no_duplicate_completion : (completedKeys (aggregator.trace xs).2).Nodup" ]
          goal := "⊢ (∀ e ∈ items, e.corrId = orderId) ∧ (completedKeys outs).Nodup\n✓ 0 goals remaining (QED!)"
          leanCode := "rw [widgetGadget_trace_eq_aggregator] at h\nexact aggregator_correlation_isolation expectedItems _ orderId items h\n-- And for single confirmation:\nrw [widgetGadget_trace_eq_aggregator]\nexact aggregator_no_duplicate_completion expectedItems _"
          scopeNodes := []
          dischargedNodes := ["wg-input", "wg-splitter", "wg-router", "wg-widget", "wg-gadget", "wg-agg", "wg-confirm"]
          excludedNodes := ["wg-dup"]
          scopeEdges := []
          dischargedEdges := ["wg-e-in-split", "wg-e-split-route", "wg-e-route-widget", "wg-e-route-gadget", "wg-e-widget-agg", "wg-e-gadget-agg", "wg-e-agg-confirm"]
          excludedEdges := ["wg-e-agg-dup"] }
      ]
  }

private def widgetGadgetExample : PipelineExample :=
  { tag := "EIP Book Classic · Start Here (Hohpe & Woolf, Ch. 8)"
    title := "Widget & Gadget Order (Composed Message Processor)"
    description := "The iconic EIP book example: split multi-item orders, route Widgets vs. Gadgets to separate inventories, and reassemble per orderId."
    flowSummary := "Order → Splitter → Router → (Widget ∥ Gadget Inv.) → Aggregator → Confirm / Audit"
    pipelineBrief := "A multi-item CustomerOrder (orderId + List OrderLine) enters the Splitter, which emits sequenced Fragments preserving orderId. The Content-Based Router sends Widget items exclusively to Widget Inventory (WIDGET-WH, $10) and Gadget items to Gadget Inventory (GADGET-WH, $25). Priced lines converge into the stateful Aggregator, which buffers items by orderId in `pending` until `expectedItems` arrive, then emits one Order Confirmation and logs orderId in `completed` (routing any extra items to Duplicate Audit)."
    graph := widgetGadgetGraph
    flows := [wgExclusivityFlow, wgConservationFlow, wgCorrelationFlow] }

/-! ### Example 2 (Simple Stateless): Clinical Data Anonymization Pipeline -/

private def medicalGraph : PipelineGraph :=
  { width := 1040
    height := 395
    nodes :=
      [ { id := "med-input",   kind := "source",     x := 95,  y := 225, title := "Patient Record",        subtitle := "name, nationalId, age",   labelPos := "below" }
      , { id := "med-filter",  kind := "filter",     x := 290, y := 225, title := "Validator Filter",      subtitle := "0 < age",                 labelPos := "below" }
      , { id := "med-invalid", kind := "sink",       x := 445, y := 88,  title := "Invalid Audit Log",     subtitle := "invalidAudit",            labelPos := "above" }
      , { id := "med-router",  kind := "router",     x := 505, y := 225, title := "Consent Router",        subtitle := "consented ∧ ¬restricted", labelPos := "below" }
      , { id := "med-vault",   kind := "sink",       x := 685, y := 88,  title := "Private Hospital Vault",subtitle := "hospitalVault",           labelPos := "above" }
      , { id := "med-anon",    kind := "translator", x := 725, y := 245, title := "PII Anonymizer",        subtitle := "strips name & nationalId",labelPos := "below" }
      , { id := "med-public",  kind := "sink",       x := 930, y := 195, title := "Public Research Feed",  subtitle := "AnonymizedRecord",        labelPos := "below" }
      ]
    edges :=
      [ { id := "med-e-in-filter",      d := "M 111 225 Q 198 206, 273 225" }
      , { id := "med-e-filter-invalid", d := "M 297 210 Q 332 124, 429 92", label := "age = 0", lx := 304, ly := 136 }
      , { id := "med-e-filter-router",  d := "M 307 225 Q 400 244, 488 225", label := "valid", lx := 386, ly := 215 }
      , { id := "med-e-router-vault",   d := "M 514 210 Q 562 122, 668 92", label := "unconsented / restricted", lx := 518, ly := 134 }
      , { id := "med-e-router-anon",    d := "M 521 227 Q 618 250, 709 245", label := "consented & public", lx := 574, ly := 258 }
      , { id := "med-e-anon-public",    d := "M 741 242 Q 836 232, 913 199", label := "anonymized", lx := 802, ly := 206 }
      ] }

private def medPrivacyFlow : ProofFlow :=
  { shortTitle := "1. Privacy & Consent Non-Leakage"
    theoremName := "medicalPipeline_public_only_consented"
    proofBrief := "Every record reaching Public Research Feed must originate from a valid (age > 0), consented, non-restricted record with PII structurally stripped. Eliminates invalid/private branches by constructor disjointness."
    statement := "theorem medicalPipeline_public_only_consented (xs : List PatientRecord) (anon : AnonymizedRecord)\n    (h : PipelineOutput.publicResearch anon ∈ (medicalPipeline.trace xs).2) :\n    ∃ r ∈ xs, 0 < r.age ∧ r.consented = true ∧ r.restricted = false ∧ anon = anonymizeRecord r"
    meaning := "Every single record reaching the Public Research Feed MUST come from a valid, consented, non-restricted patient record and have its name & nationalId stripped."
    steps :=
      [ { layerTag := "Step 1"
          title := "Fuse Pipeline to Exact Trace Map"
          method := "Bisimulation Rewrite"
          location := "Integration/Examples/MedicalPipeline.lean:162-167"
          invariantLabel := "(medicalPipeline.trace xs).2 = xs.map fusedMedicalStep"
          intuition := "First we rewrite `(medicalPipeline.trace xs).2` using our verified fusion theorem `medicalPipeline_trace`. That immediately tells Lean: if `.publicResearch anon` appeared in the output, there must be some original input `r ∈ xs` such that `fusedMedicalStep r = .publicResearch anon`."
          hypotheses :=
            [ "xs : List PatientRecord  (any list of patient records)"
            , "h : PipelineOutput.publicResearch anon ∈ (medicalPipeline.trace xs).2"
            , "after rewrite: ∃ r ∈ xs, fusedMedicalStep r = .publicResearch anon" ]
          goal := "⊢ 0 < r.age ∧ r.consented = true ∧ r.restricted = false ∧ anon = anonymizeRecord r"
          leanCode := "rw [medicalPipeline_trace] at h\nrcases List.mem_map.mp h with ⟨r, hrMem, hEq⟩\nunfold fusedMedicalStep at hEq"
          scopeNodes := ["med-input", "med-public"]
          dischargedNodes := []
          excludedNodes := []
          scopeEdges := ["med-e-in-filter"]
          dischargedEdges := []
          excludedEdges := [] }
      , { layerTag := "Step 2"
          title := "Filter & Router Eliminate Invalid and Private Cases"
          method := "Branch Elimination (`by_cases`)"
          location := "Integration/Examples/MedicalPipeline.lean:168-177"
          invariantLabel := "Invalid → .invalidAudit ≠ .publicResearch · Private → .hospitalVault ≠ .publicResearch"
          intuition := "Now Lean checks the 2 guards along the pipeline: if `isValidRecord r = false`, the output is `.invalidAudit r` (impossible to equal `.publicResearch anon`!). If `isPublicEligible r = false`, the output is `.hospitalVault r` (also impossible!). Both non-public branches close automatically by constructor disjointness."
          hypotheses :=
            [ "hv : isValidRecord r = true   (otherwise `.invalidAudit r = .publicResearch anon` is impossible)"
            , "he : isPublicEligible r = true (otherwise `.hospitalVault r = .publicResearch anon` is impossible)" ]
          goal := "⊢ 0 < r.age ∧ r.consented = true ∧ r.restricted = false ∧ anon = anonymizeRecord r"
          leanCode := "by_cases hv : isValidRecord r = true\n· by_cases he : isPublicEligible r = true\n  · ... -- only remaining branch!\n  · simp [hv, he] at hEq   -- contradiction: hospitalVault ≠ publicResearch\n· simp [hv] at hEq         -- contradiction: invalidAudit ≠ publicResearch"
          scopeNodes := ["med-filter", "med-router"]
          dischargedNodes := []
          excludedNodes := ["med-invalid", "med-vault"]
          scopeEdges := ["med-e-filter-router", "med-e-router-anon"]
          dischargedEdges := []
          excludedEdges := ["med-e-filter-invalid", "med-e-router-vault"]
          bugTitle := "Router forgets to check `!r.restricted`"
          bugDesc := "If a developer changes `isPublicEligible` to only check `r.consented`, restricted VIP/psychiatric records can slip into `Public Research Feed`."
          bugError := "error: Integration/Examples/MedicalPipeline.lean:173: cannot prove `r.restricted = false` from `r.consented = true`"
          bugNodes := ["med-router", "med-public"]
          bugEdges := ["med-e-router-anon", "med-e-anon-public"] }
      , { layerTag := "Step 3 (QED)"
          title := "Extract Consent, Validity & Anonymized Output"
          method := "Boolean Unfolding + Injectivity"
          location := "Integration/Examples/MedicalPipeline.lean:170-175"
          invariantLabel := "0 < r.age ∧ consented = true ∧ restricted = false ∧ PII structurally absent"
          intuition := "On the sole surviving branch, `isValidRecord r = true` yields `0 < r.age`, `isPublicEligible r = true` splits into `r.consented = true` and `r.restricted = false`, and constructor injectivity gives `anon = anonymizeRecord r` (which structurally omits `patientName` and `nationalId`). Zero goals remain (QED)!"
          hypotheses :=
            [ "hage : 0 < r.age"
            , "hcons : r.consented = true"
            , "hrest : r.restricted = false"
            , "hEq : anonymizeRecord r = anon" ]
          goal := "⊢ ∃ r ∈ xs, 0 < r.age ∧ r.consented = true ∧ r.restricted = false ∧ anon = anonymizeRecord r\n✓ 0 goals remaining (QED!)"
          leanCode := "have hage : 0 < r.age := by simpa [isValidRecord] using hv\nhave ⟨hcons, hrest⟩ : r.consented = true ∧ r.restricted = false := by\n  simpa [isPublicEligible, Bool.and_eq_true] using he\nexact ⟨r, hrMem, hage, hcons, hrest, hEq.symm⟩"
          scopeNodes := []
          dischargedNodes := ["med-input", "med-filter", "med-router", "med-anon", "med-public"]
          excludedNodes := ["med-invalid", "med-vault"]
          scopeEdges := []
          dischargedEdges := ["med-e-in-filter", "med-e-filter-router", "med-e-router-anon", "med-e-anon-public"]
          excludedEdges := ["med-e-filter-invalid", "med-e-router-vault"] }
      ]
  }

private def medConservationFlow : ProofFlow :=
  { shortTitle := "2. Zero Record Loss (Conservation)"
    theoremName := "medicalPipeline_conserves_record"
    proofBrief := "Every submitted patient record exits on exactly one channel (`outputs.length = inputs.length`). Composed in 1 line via `Conserves.seq` + `Conserves.sum`, contrasted against `lossyFilter_not_conserves`."
    statement := "theorem medicalPipeline_conserves_record :\n    Conserves medicalPipeline (fun _ => 1) (fun _ => 0) (fun _ => 1)\n-- Trace corollary: (medicalPipeline.trace xs).2.length = xs.length"
    meaning := "Every single patient record submitted into the pipeline is guaranteed to exit on exactly one output channel (Invalid Audit, Private Vault, or Public Research) — nothing silently vanishes."
    steps :=
      [ { layerTag := "Stage 1 & 2"
          title := "Filter & Router Each Conserve Weight = 1"
          method := "Local Pattern Conservation"
          location := "Integration/Examples/MedicalPipeline.lean:199-207"
          invariantLabel := "1 record in = 1 record out (accepted ⊕ discarded; invalid ⊕ vault ⊕ research)"
          intuition := "`messageFilter_conserves` proves the Filter never drops invalid records (it tags them `.discarded`). `contentBasedRouter_conserves` proves the Router sends every record down exactly one branch."
          hypotheses :=
            [ "h1 : Conserves medicalFilter (fun _ => 1) (fun _ => 0) (fun _ => 1)"
            , "h2 : Conserves medicalRouter (fun _ => 1) (fun _ => 0) (Sum.elim ...)" ]
          goal := "⊢ Compose with Stage 3 (Anonymizer) and Stage 4 (Merge)"
          leanCode := "have h1 := messageFilter_conserves isValidRecord (fun _ => 1)\nhave h2 : Conserves medicalRouter ... := by\n  apply contentBasedRouter_conserves\n  intro out; cases out with | discarded _ => rfl | accepted r => cases h : isPublicEligible r <;> simp [h]"
          scopeNodes := ["med-filter", "med-invalid", "med-router", "med-vault"]
          dischargedNodes := []
          excludedNodes := []
          scopeEdges := ["med-e-in-filter", "med-e-filter-invalid", "med-e-filter-router", "med-e-router-vault"]
          dischargedEdges := []
          excludedEdges := []
          bugTitle := "Replace lossless `messageFilter` with silent-drop `lossyFilter`"
          bugDesc := "If invalid records (`age = 0`) are silently dropped (`[]`) instead of routed to `Invalid Audit Log`, record conservation becomes mathematically impossible."
          bugError := "Refuted by `lossyFilter_not_conserves` (Filter.lean:73):\n  pred r = false ∧ 0 < 1  ⊢  ¬ Conserves (lossyFilter isValidRecord) (fun _ => 1) (fun _ => 0) (fun _ => 1)"
          bugNodes := ["med-filter", "med-invalid"]
          bugEdges := ["med-e-filter-invalid"] }
      , { layerTag := "Stage 3 & 4 (QED)"
          title := "Compose Automatically with `Conserves.seq` & `Conserves.sum`"
          method := "Compositional Lifting"
          location := "Integration/Examples/MedicalPipeline.lean:208-228"
          invariantLabel := "Conserves.seq h1 (Conserves.seq h2 (Conserves.seq h3 h4)) ⇒ outputs.length = inputs.length"
          intuition := "Because `Conserves` is preserved by `>>>` and `⊕ₘ`, we snap all 4 local proofs together in ONE line (`Conserves.seq h1 (Conserves.seq h2 (Conserves.seq h3 h4))`). Zero custom induction needed — Lean proves `(medicalPipeline.trace xs).2.length = xs.length` automatically!"
          hypotheses :=
            [ "h3 : Conserves (id ⊕ₘ messageTranslator anonymizeRecord) ..."
            , "h4 : Conserves (messageTranslator mergeMedicalPorts) ..."
            , "hComp := Conserves.seq h1 (Conserves.seq h2 (Conserves.seq h3 h4))" ]
          goal := "⊢ Conserves medicalPipeline (fun _ => 1) (fun _ => 0) (fun _ => 1)\n✓ 0 goals remaining (QED!)"
          leanCode := "have h3 := Conserves.sum (Conserves.id _) (messageTranslator_conserves anonymizeRecord _ _ (fun _ => rfl))\nhave h4 := messageTranslator_conserves mergeMedicalPorts _ _ (by rintro ((_ | _) | _) <;> rfl)\nhave hComp := Conserves.seq h1 (Conserves.seq h2 (Conserves.seq h3 h4))"
          scopeNodes := []
          dischargedNodes := ["med-input", "med-filter", "med-invalid", "med-router", "med-vault", "med-anon", "med-public"]
          excludedNodes := []
          scopeEdges := []
          dischargedEdges := ["med-e-in-filter", "med-e-filter-invalid", "med-e-filter-router", "med-e-router-vault", "med-e-router-anon", "med-e-anon-public"]
          excludedEdges := [] }
      ]
  }

private def medFusionFlow : ProofFlow :=
  { shortTitle := "3. Verified Pipeline Fusion (`Bisim`)"
    theoremName := "medicalPipeline_fuses_to_single_pass"
    proofBrief := "Proves the 4-stage modular pipeline is observationally identical (`Bisim`) to a single fused function `fusedMedicalStep` across all 3 decision branches — justifying zero-allocation compiler fusion."
    statement := "def medicalPipeline_fuses_to_single_pass :\n    Bisim medicalPipeline (Machine.lift fusedMedicalStep)"
    meaning := "Proves a compiler optimization: the 4-stage modular EIP pipeline is observationally IDENTICAL on every input sequence to a single zero-allocation fused pass."
    steps :=
      [ { layerTag := "Step 1"
          title := "Establish State Bisimulation Relation"
          method := "Bisimulation (`Bisim`)"
          location := "Integration/Examples/MedicalPipeline.lean:133-141"
          invariantLabel := "rel _ _ := True  (both machines are stateless)"
          intuition := "Every stage in `medicalPipeline` (`Filter`, `Router`, `Anonymizer`, `Merge`) is stateless, so its combined state is just nested `Unit`s. To prove `Bisim`, Lean only needs us to show both machines emit the EXACT same output list for every input `r : PatientRecord`."
          hypotheses :=
            [ "s = (u1, u2, (u3, u4), u5) : medicalPipeline.State"
            , "r : PatientRecord  (arbitrary patient record)" ]
          goal := "⊢ (medicalPipeline.step s r).2 = [fusedMedicalStep r]"
          leanCode := "def medicalPipeline_fuses_to_single_pass :\n    Bisim medicalPipeline (Machine.lift fusedMedicalStep) where\n  rel _ _ := True\n  init_rel := trivial\n  step_rel s _ r _ := by ..."
          scopeNodes := ["med-filter", "med-router", "med-anon"]
          dischargedNodes := []
          excludedNodes := []
          scopeEdges := ["med-e-in-filter", "med-e-filter-router", "med-e-router-anon", "med-e-anon-public"]
          dischargedEdges := []
          excludedEdges := [] }
      , { layerTag := "Step 2 (QED)"
          title := "Verify All 3 Paths Match Identically"
          method := "Exhaustive Case Split"
          location := "Integration/Examples/MedicalPipeline.lean:142-153"
          invariantLabel := "Invalid = Invalid · Vault = Vault · Public = Public ⇒ identical traces!"
          intuition := "Lean splits on `isValidRecord r` and `isPublicEligible r` and symbolically executes all 4 composed stages in each of the 3 outcomes. Every branch simplifies identically to `[fusedMedicalStep r]`. By `Bisim.trace_outputs_eq`, the fused code is guaranteed 100% behaviorally equivalent!"
          hypotheses :=
            [ "Case 1 (age = 0): both emit [.invalidAudit r]"
            , "Case 2 (unconsented / restricted): both emit [.hospitalVault r]"
            , "Case 3 (valid & consented): both emit [.publicResearch (anonymizeRecord r)]" ]
          goal := "⊢ (medicalPipeline.step s r).2 = [fusedMedicalStep r]\n✓ 0 goals remaining (QED!)"
          leanCode := "by_cases hv : isValidRecord r = true\n· by_cases he : isPublicEligible r = true <;>\n  · simp [medicalPipeline, ..., fusedMedicalStep, hv, he]\n· simp [medicalPipeline, ..., fusedMedicalStep, hv]"
          scopeNodes := []
          dischargedNodes := ["med-input", "med-filter", "med-invalid", "med-router", "med-vault", "med-anon", "med-public"]
          excludedNodes := []
          scopeEdges := []
          dischargedEdges := ["med-e-in-filter", "med-e-filter-invalid", "med-e-filter-router", "med-e-router-vault", "med-e-router-anon", "med-e-anon-public"]
          excludedEdges := [] }
      ]
  }

private def medicalExample : PipelineExample :=
  { tag := "Simple Stateless Example · Privacy (7 nodes)"
    title := "Clinical Data Anonymization Pipeline"
    description := "Minimal 3-stage stateless pipeline proving consent non-leakage, zero record loss, and verified single-pass fusion."
    flowSummary := "PatientRecord → Filter → Consent Router → Anonymizer → Public / Vault / Audit"
    pipelineBrief := "A PatientRecord carrying direct PII (patientName, nationalId, age, diagnosisCode, consented, restricted) enters the lossless Validator Filter (0 < age); zero-age records exit to Invalid Audit Log. Valid records enter the Consent Router: unconsented or restricted records route to Private Hospital Vault, while only consented, non-restricted records pass through the PII Anonymizer — structurally stripping patientName, nationalId, and recordId into AnonymizedRecord (ageBand, diagnosisCode) on Public Research Feed. Every stage is stateless (State = Unit)."
    graph := medicalGraph
    flows := [medPrivacyFlow, medConservationFlow, medFusionFlow] }

/-! ### Example 2 (Advanced): Order & Payment Integration Gateway -/

private def orderGraph : PipelineGraph :=
  { width := 1100
    height := 480
    groupLabel := "Layer 2 · Composed Scatter-Gather (loopScheduled)"
    gx := 496, gy := 132, gw := 368, gh := 306
    nodes :=
      [ { id := "node-input",      kind := "source",     x := 75,   y := 255, title := "Incoming Order",    subtitle := "OrderRequest",       labelPos := "below" }
      , { id := "node-filter",     kind := "filter",     x := 225,  y := 255, title := "Message Filter",    subtitle := "0 < amountCents",    labelPos := "below" }
      , { id := "node-dlq",        kind := "sink",       x := 355,  y := 88,  title := "Invalid Order DLQ", subtitle := "invalidOrder",       labelPos := "above" }
      , { id := "node-router",     kind := "router",     x := 380,  y := 255, title := "Content Router",    subtitle := "risk == standard",   labelPos := "below" }
      , { id := "node-compliance", kind := "sink",       x := 545,  y := 88,  title := "Compliance Queue",  subtitle := "complianceReview",   labelPos := "above" }
      , { id := "node-scatter",    kind := "splitter",   x := 545,  y := 235, title := "Scatter Fan-Out",   subtitle := "liftMany [A, B]",    labelPos := "above" }
      , { id := "node-buffer",     kind := "stateful",   x := 575,  y := 365, title := "Async Buffer",      subtitle := "arbitrary reorder",  labelPos := "below" }
      , { id := "node-svcA",       kind := "translator", x := 755,  y := 178, title := "Payment Service",   subtitle := "+bankSecretToken",   labelPos := "right" }
      , { id := "node-svcB",       kind := "translator", x := 755,  y := 275, title := "Inventory Service", subtitle := "+warehouseBin",      labelPos := "right" }
      , { id := "node-aggregator", kind := "stateful",   x := 775,  y := 382, title := "Aggregator (2)",    subtitle := "s.completed ledger", labelPos := "below" }
      , { id := "node-redactor",   kind := "translator", x := 945,  y := 260, title := "Client Redactor",   subtitle := "strips secrets",     labelPos := "right" }
      , { id := "node-client",     kind := "sink",       x := 1015, y := 138, title := "Client Receipt",    subtitle := "clientReceipt",      labelPos := "above" }
      , { id := "node-audit",      kind := "sink",       x := 995,  y := 392, title := "Duplicate Audit",   subtitle := "duplicateAudit",     labelPos := "below" }
      ]
    edges :=
      [ { id := "edge-in-filter",         d := "M 91 255 Q 150 241, 209 255" }
      , { id := "edge-filter-dlq",        d := "M 232 240 Q 254 134, 339 92", label := "amount = 0", lx := 224, ly := 145 }
      , { id := "edge-filter-router",     d := "M 241 255 Q 304 270, 364 255", label := "valid", lx := 290, ly := 246 }
      , { id := "edge-router-compliance", d := "M 388 240 Q 434 138, 529 92", label := "highRisk / sanctioned / test", lx := 378, ly := 134 }
      , { id := "edge-router-scatter",    d := "M 396 252 Q 463 230, 529 236", label := "standard", lx := 446, ly := 226 }
      , { id := "edge-scatter-buffer",    d := "M 548 250 Q 546 310, 568 349" }
      , { id := "edge-buffer-svcA",       d := "M 584 350 Q 636 226, 739 182" }
      , { id := "edge-svcA-buffer",       d := "M 742 188 Q 684 286, 588 356" }
      , { id := "edge-buffer-svcB",       d := "M 590 361 Q 664 300, 739 277" }
      , { id := "edge-svcB-buffer",       d := "M 742 286 Q 682 344, 590 367" }
      , { id := "edge-buffer-agg",        d := "M 591 370 Q 676 398, 759 384" }
      , { id := "edge-agg-redactor",      d := "M 788 373 Q 878 338, 935 271" }
      , { id := "edge-redactor-client",   d := "M 953 246 Q 996 200, 1011 154" }
      , { id := "edge-agg-audit",         d := "M 791 385 Q 886 410, 979 394" }
      ] }

private def noDoubleReceiptFlow : ProofFlow :=
  { shortTitle := "1. No Duplicate Client Receipt"
    theoremName := "orderGateway_no_double_receipt"
    proofBrief := "No orderId can ever receive two ClientReceipts under any duplicate replay or delivery reordering. Uses a 3-layer trace reduction (Gateway → ScatterGather → Aggregator) + 4-part induction on the monotonic `s.completed` ledger closing by contradiction."
    statement := "theorem orderGateway_no_double_receipt (inputs : List GatewayInput) :\n    (clientReceiptIds (orderGateway.trace inputs).2).Nodup"
    meaning := "For EVERY possible finite sequence of orders, duplicate replays, and arbitrary delivery reorderings, no orderId can ever appear twice on the ClientReceipt port."
    steps :=
      [ { layerTag := "Layer 3"
          title := "Strip Filter, Router & Redactor"
          method := "Trace Reduction"
          location := "Integration/Examples/OrderGateway.lean:748-810"
          invariantLabel := "clientReceiptIds (gateway) = completedKeys (ScatterGather)"
          intuition := "Invalid and Compliance branches emit zero ClientReceipts. Meanwhile, `clientReceiptIds_map_redact` proves the Redactor maps each `.completed k _` to exactly one `ClientReceipt` with `orderId = k` and `.lateDuplicate` to zero receipts. So proving Nodup for the whole gateway reduces to proving Nodup for `fulfillmentSG`."
          hypotheses :=
            [ "inputs : List GatewayInput  (arbitrary trace of orders + delivery steps)"
            , "hEq : clientReceiptIds (orderGateway.trace inputs).2 = completedKeys (fulfillmentSG.trace sgInputs).2"
            , "clientReceiptIds_map_redact : clientReceiptIds (xs.map redactAggOutput) = completedKeys xs" ]
          goal := "⊢ (completedKeys (fulfillmentSG.trace sgInputs).2).Nodup"
          leanCode := "theorem orderGateway_no_double_receipt (inputs : List GatewayInput) :\n    (clientReceiptIds (orderGateway.trace inputs).2).Nodup := by\n  rcases orderGateway_receiptIds_eq_sg orderGateway.init inputs with ⟨sgInputs, hEq⟩\n  change (clientReceiptIds (orderGateway.runList orderGateway.init inputs).2).Nodup\n  rw [hEq]\n  exact scatterGather_no_duplicate_completion paymentService inventoryService sgInputs"
          scopeNodes := ["node-input", "node-filter", "node-router", "node-redactor", "node-client"]
          dischargedNodes := ["node-scatter", "node-buffer", "node-svcA", "node-svcB", "node-aggregator"]
          excludedNodes := ["node-dlq", "node-compliance", "node-audit"]
          scopeEdges := ["edge-in-filter", "edge-filter-router", "edge-router-scatter", "edge-agg-redactor", "edge-redactor-client"]
          dischargedEdges := ["edge-scatter-buffer", "edge-buffer-svcA", "edge-buffer-svcB", "edge-svcA-buffer", "edge-svcB-buffer", "edge-buffer-agg"]
          excludedEdges := ["edge-filter-dlq", "edge-router-compliance", "edge-agg-audit"]
          bugTitle := "Redactor emits two ClientReceipts for one completed order"
          bugDesc := "If a developer changed `redactAggOutput` to emit duplicate client notifications (or emitted a receipt on `.lateDuplicate`), the 1-to-1 correspondence lemma breaks immediately."
          bugError := "error: Integration/Examples/OrderGateway.lean:745: type mismatch in `clientReceiptIds_map_redact` — LHS produces [k, k] while RHS produces [k]"
          bugNodes := ["node-redactor", "node-client"]
          bugEdges := ["edge-agg-redactor", "edge-redactor-client"] }
      , { layerTag := "Layer 2"
          title := "Strip Async Fan-Out, Services & Reordering"
          method := "Simulation Lemma"
          location := "Integration/Patterns/ScatterGather.lean:335-438"
          invariantLabel := "outputs (ScatterGather) = outputs (Aggregator replies)"
          intuition := "Could concurrent interleavings or out-of-order service replies break deduplication? No: `scatterGather_outputs_eq_aggregator_run` proves by induction that Scatter Fan-Out, PaymentService, and InventoryService emit ZERO external outputs and never touch Aggregator state. Only `toAggregator` deliveries emit outputs—so every interleaved Scatter-Gather trace equals some direct run of `Aggregator`."
          hypotheses :=
            [ "sgInputs : List (SGInput Nat OrderRequest)"
            , "replies : List (Envelope Nat ServiceReply)  (extracted sequence of replies delivered to Aggregator)"
            , "hOut : (fulfillmentSG.trace sgInputs).2 = ((aggregator Nat ServiceReply 2).trace replies).2" ]
          goal := "⊢ (completedKeys ((aggregator Nat ServiceReply 2).trace replies).2).Nodup"
          leanCode := "theorem scatterGather_no_duplicate_completion (inputs : List (SGInput K Req)) :\n    (completedKeys ((scatterGather svcA svcB).trace inputs).2).Nodup := by\n  rcases scatterGather_outputs_eq_aggregator_run svcA svcB init inputs with ⟨reps, _, hOut⟩\n  rw [hOut]\n  exact aggregator_no_duplicate_completion 2 reps"
          scopeNodes := ["node-scatter", "node-buffer", "node-svcA", "node-svcB"]
          dischargedNodes := ["node-aggregator"]
          excludedNodes := ["node-input", "node-filter", "node-router", "node-dlq", "node-compliance", "node-redactor", "node-client", "node-audit"]
          scopeEdges := ["edge-scatter-buffer", "edge-buffer-svcA", "edge-buffer-svcB", "edge-svcA-buffer", "edge-svcB-buffer", "edge-buffer-agg"]
          dischargedEdges := []
          excludedEdges := [] }
      , { layerTag := "Layer 1a"
          title := "Strengthen Induction on Aggregator (4-Part Invariant)"
          method := "List Induction"
          location := "Integration/Patterns/Aggregator.lean:151-164"
          invariantLabel := "Nodup ∧ Freshness (k ∉ s.completed) ∧ Monotonicity ∧ Recording"
          intuition := "Proving `Nodup` alone by induction fails: knowing the tail `rest` has no duplicates doesn't prove the newly emitted head key won't appear again in `rest`. So we strengthen the induction hypothesis to prove 4 facts simultaneously from ANY starting state `s`—most importantly Freshness: no key emitted later was already in `s.completed`."
          hypotheses :=
            [ "s : AggregatorState K P   (arbitrary starting state)"
            , "xs = msg :: rest          (induction on incoming reply list)"
            , "ih : ∀ s₁, (1) Nodup ∧ (2) Freshness (k ∉ s₁.completed) ∧ (3) Monotonicity ∧ (4) Recording  for `rest`" ]
          goal := "⊢ (1) (completedKeys outs).Nodup ∧\n  (2) (∀ k ∈ completedKeys outs, k ∉ s.completed) ∧\n  (3) (∀ k ∈ s.completed, k ∈ s_final.completed) ∧\n  (4) (∀ k ∈ completedKeys outs, k ∈ s_final.completed)"
          leanCode := "theorem aggregator_runList_completed_nodup (expectedCount : Nat)\n    (s : AggregatorState K P) (xs : List (Envelope K P)) :\n    let res := (aggregator K P expectedCount).runList s xs\n    (completedKeys res.2).Nodup ∧\n    (∀ k ∈ completedKeys res.2, k ∉ s.completed) ∧\n    (∀ k ∈ s.completed, k ∈ res.1.completed) ∧\n    (∀ k ∈ completedKeys res.2, k ∈ res.1.completed) := by\n  induction xs generalizing s with\n  | nil => refine ⟨List.nodup_nil, ...⟩\n  | cons msg rest ih => ..."
          scopeNodes := ["node-aggregator"]
          dischargedNodes := []
          excludedNodes := ["node-input", "node-filter", "node-router", "node-dlq", "node-compliance", "node-scatter", "node-buffer", "node-svcA", "node-svcB", "node-redactor", "node-client"]
          scopeEdges := []
          dischargedEdges := []
          excludedEdges := [] }
      , { layerTag := "Layer 1b"
          title := "Case 1 & 3: Already Completed or Still Buffering"
          method := "Case Split (`by_cases`)"
          location := "Integration/Patterns/Aggregator.lean:173-177, 211-219"
          invariantLabel := "k ∈ s.completed ⇒ emit [.lateDuplicate] (0 completions)"
          intuition := "When `msg` arrives, if `msg.corrId ∈ s.completed`, the Aggregator refuses to complete it again and diverts it to `DuplicateAudit` (`completedKeys` adds `[]`). If `updated.length < 2`, it buffers in `pending` and emits `[]`. In both cases, `ih` closes all 4 goals immediately."
          hypotheses :=
            [ "hmem : msg.corrId ∈ s.completed"
            , "hstep : (aggregator 2).step s msg = (s, [.lateDuplicate msg])"
            , "completedKeys [.lateDuplicate msg] = []"
            , "ih s : all 4 facts hold for `rest` from state `s`" ]
          goal := "⊢ all 4 facts hold for `msg :: rest`  (closed directly by `ih s`)"
          leanCode := "by_cases hmem : msg.corrId ∈ s.completed\n· have hstep : (aggregator K P expectedCount).step s msg = (s, [.lateDuplicate msg]) := by\n    simp [aggregator, hmem]\n  rw [hstep]\n  simpa [completedKeys] using ih s"
          scopeNodes := ["node-aggregator", "node-audit"]
          dischargedNodes := []
          excludedNodes := ["node-redactor", "node-client"]
          scopeEdges := ["edge-agg-audit"]
          dischargedEdges := []
          excludedEdges := ["edge-agg-redactor", "edge-redactor-client"]
          bugTitle := "Developer deletes `if msg.corrId ∈ s.completed` guard"
          bugDesc := "If the Aggregator stops checking `s.completed`, a duplicate reply falls through to completion and re-emits a key already in `s.completed`."
          bugError := "error: Integration/Patterns/Aggregator.lean:201: cannot prove `msg.corrId ∉ s.completed` (Freshness violated!)"
          bugNodes := ["node-aggregator", "node-client"]
          bugEdges := ["edge-agg-redactor", "edge-redactor-client"] }
      , { layerTag := "Layer 1c (QED)"
          title := "Case 2: First Completion → Contradiction Closes Nodup!"
          method := "Proof by Contradiction"
          location := "Integration/Patterns/Aggregator.lean:180-210"
          invariantLabel := "s₁.completed = msg.corrId :: s.completed ⇒ msg.corrId ∉ rest_outs"
          intuition := "THE HEART OF THE PROOF: When `msg.corrId` completes for the first time, the Aggregator records `s₁.completed = msg.corrId :: s.completed`. Applying `ih s₁` gives `hfresh`: NO key emitted in `rest` can belong to `s₁.completed`. Assuming `msg.corrId` appeared again in `rest` yields `msg.corrId ∉ (msg.corrId :: s.completed)` — a direct mathematical contradiction! Zero goals remain (QED)."
          hypotheses :=
            [ "s₁.completed = msg.corrId :: s.completed"
            , "hnodup : (completedKeys rest_outs).Nodup   (from `ih s₁`)"
            , "hfresh : ∀ k ∈ completedKeys rest_outs, k ∉ (msg.corrId :: s.completed)   (from `ih s₁`)"
            , "hdup : msg.corrId ∈ completedKeys rest_outs   (assumed for contradiction)" ]
          goal := "⊢ False\n\nProof: `hfresh msg.corrId hdup` gives `¬(msg.corrId ∈ msg.corrId :: s.completed)`,\nwhich contradicts `List.Mem.head s.completed`.  ✓ 0 goals remaining (QED!)"
          leanCode := "have ⟨hnodup, hfresh, hmono, hrec⟩ := ih s₁\nrw [List.nodup_cons]\nrefine ⟨?_, hnodup⟩\nintro hdup\nhave hnot := hfresh msg.corrId hdup\nexact hnot (List.Mem.head s.completed)"
          scopeNodes := []
          dischargedNodes := ["node-input", "node-filter", "node-router", "node-scatter", "node-buffer", "node-svcA", "node-svcB", "node-aggregator", "node-redactor", "node-client"]
          excludedNodes := ["node-dlq", "node-compliance", "node-audit"]
          scopeEdges := []
          dischargedEdges := ["edge-in-filter", "edge-filter-router", "edge-router-scatter", "edge-scatter-buffer", "edge-buffer-svcA", "edge-buffer-svcB", "edge-svcA-buffer", "edge-svcB-buffer", "edge-buffer-agg", "edge-agg-redactor", "edge-redactor-client"]
          excludedEdges := ["edge-filter-dlq", "edge-router-compliance", "edge-agg-audit"]
          bugTitle := "Developer forgets to record `msg.corrId :: s.completed`"
          bugDesc := "If the state transition leaves `completed := s.completed` unchanged instead of prepending `msg.corrId`, `s₁.completed` no longer contains `msg.corrId`, so the contradiction fails."
          bugError := "error: Integration/Patterns/Aggregator.lean:198: type mismatch\n  List.Mem.head s.completed : msg.corrId ∈ msg.corrId :: s.completed\nexpected:\n  msg.corrId ∈ s.completed"
          bugNodes := ["node-aggregator"]
          bugEdges := ["edge-agg-redactor", "edge-redactor-client"] }
      ]
  }

private def nonLeakageFlow : ProofFlow :=
  { shortTitle := "2. Restricted Orders Never Reach Client"
    theoremName := "orderGateway_restricted_never_to_client"
    proofBrief := "No highRisk, sanctioned, internalTest, or zero-amount order can ever produce a ClientReceipt, and backend secrets are structurally stripped. Proved via trace-parameterized provenance invariant `SGAllMatch ValidSource` across the entire async interior."
    statement := "theorem orderGateway_restricted_never_to_client (inputs : List GatewayInput) (targetId : Nat)\n    (hRestricted : ∀ o, Sum.inl o ∈ inputs → o.orderId = targetId → o.amountCents = 0 ∨ o.risk ≠ .standard) :\n    ∀ r, GatewayOutput.clientReceipt r ∈ (orderGateway.trace inputs).2 → r.orderId ≠ targetId"
    meaning := "No highRisk, sanctioned, internalTest, or zero-amount order can EVER produce a ClientReceipt under any concurrent interleaving or delivery schedule. Backend secrets are also structurally stripped."
    steps :=
      [ { layerTag := "Step 1"
          title := "Define Trace-Parameterized Provenance Invariant"
          method := "State Invariant (`SGAllMatch`)"
          location := "Integration/Examples/OrderGateway.lean:241-252, 661-680"
          invariantLabel := "ValidSource o := Sum.inl o ∈ inputs ∧ 0 < o.amountCents ∧ o.risk = .standard"
          intuition := "Fix any input trace `inputs`. We attach an invariant `SGAllMatch ValidSource` to the ENTIRE interior of `Scatter-Gather`: every message in `Async Buffer` AND every reply stored in `Aggregator.pending` must carry an original order from `inputs` with `0 < amountCents` and `risk = .standard`. At `init`, buffer and pending map are empty, so the invariant holds vacuously."
          hypotheses :=
            [ "inputs : List GatewayInput"
            , "ValidSource o := Sum.inl o ∈ inputs ∧ 0 < o.amountCents ∧ o.risk = .standard"
            , "init state has buffer = [] and aggregator.pending = []" ]
          goal := "⊢ SGAllMatch ValidSource orderGateway.init.2.1.2.1"
          leanCode := "def SGAllMatch (P : OrderRequest → Prop) (s : fulfillmentSG.State) : Prop :=\n  AggregatorCorrInv s.1.2.2 ∧\n  (∀ msg ∈ s.2, ... ∧ P payloadOrder) ∧\n  KVMap.AllEntries (fun k items => ∀ e ∈ items, e.corrId = k ∧ ... ∧ P (replyOrder e.payload)) s.1.2.2.pending"
          scopeNodes := ["node-buffer", "node-svcA", "node-svcB", "node-aggregator"]
          dischargedNodes := []
          excludedNodes := ["node-dlq", "node-compliance"]
          scopeEdges := ["edge-buffer-svcA", "edge-buffer-svcB", "edge-svcA-buffer", "edge-svcB-buffer", "edge-buffer-agg"]
          dischargedEdges := []
          excludedEdges := [] }
      , { layerTag := "Step 2"
          title := "Ingress Gate Enforces Boundary Condition"
          method := "Filter + Router Case Analysis"
          location := "Integration/Examples/OrderGateway.lean:562-615"
          invariantLabel := "Only (0 < amountCents ∧ risk = .standard) can cross into Scatter-Gather"
          intuition := "In `orderGateway_runList_provenance`, whenever an order `o` enters the gateway, `orderGateway_step_inl` splits on `isValidOrder o` and `isStandardRisk o`. Invalid orders go to `Invalid DLQ` and restricted orders go to `Compliance Queue` WITHOUT modifying `Scatter-Gather` state. Only valid `.standard` orders enter `Scatter-Gather`—discharging `ValidSource o` right at the boundary!"
          hypotheses :=
            [ "hv : isValidOrder o = true   ⇒  0 < o.amountCents"
            , "hs : isStandardRisk o = true ⇒  o.risk = .standard"
            , "hmem : Sum.inl o ∈ inputs" ]
          goal := "⊢ ValidSource o  (establishes precondition to enter `fulfillmentSG`)"
          leanCode := "by_cases hv : isValidOrder o = true\n· by_cases hs : isStandardRisk o = true\n  · have hamt : 0 < o.amountCents := by simpa [isValidOrder] using hv\n    have hrsk : o.risk = .standard := by simpa [isStandardRisk] using hs\n    have hPo : P o := hxs o (List.Mem.head _) hamt hrsk"
          scopeNodes := ["node-input", "node-filter", "node-router"]
          dischargedNodes := []
          excludedNodes := ["node-dlq", "node-compliance"]
          scopeEdges := ["edge-in-filter", "edge-filter-router", "edge-router-scatter"]
          dischargedEdges := []
          excludedEdges := ["edge-filter-dlq", "edge-router-compliance"]
          bugTitle := "Router accidentally lets `highRisk` orders enter Scatter-Gather"
          bugDesc := "If someone changed `isStandardRisk` to allow `.highRisk` into fulfillment, `hrsk : o.risk = .standard` can no longer be proved."
          bugError := "error: Integration/Examples/OrderGateway.lean:581: `simp` failed to derive `o.risk = RiskTier.standard`"
          bugNodes := ["node-router", "node-scatter"]
          bugEdges := ["edge-router-scatter"] }
      , { layerTag := "Step 3"
          title := "Async Services & Aggregator Preserve Provenance"
          method := "Invariant Preservation"
          location := "Integration/Examples/OrderGateway.lean:276-445"
          invariantLabel := "Every in-flight reply and completed group still satisfies ValidSource"
          intuition := "`fulfillmentSG_preserves_SGAllMatch` checks every possible internal transition: `Scatter Fan-Out` copies a `ValidSource` order; `PaymentService` and `InventoryService` attach internal secrets but keep the same `order` field; `removeAt` only pulls elements already in the buffer (`removeAt_mem`); and `Aggregator` only merges entries already satisfying `ValidSource`."
          hypotheses :=
            [ "hinv : SGAllMatch ValidSource s"
            , "removeAt_mem : removeAt buf idx = some (msg, buf') → msg ∈ buf ∧ buf' ⊆ buf"
            , "replyOrder (paymentService o) = o  ∧  replyOrder (inventoryService o) = o" ]
          goal := "⊢ SGAllMatch ValidSource s' ∧ ∀ (.completed k items) ∈ outs, ∀ e ∈ items, ValidSource (replyOrder e.payload)"
          leanCode := "theorem fulfillmentSG_preserves_SGAllMatch (P : OrderRequest → Prop) ...\n  -- 1. Sum.inl env (Scatter Fan-Out)\n  -- 2. removeAt = none (no-op)\n  -- 3. toServiceA (PaymentService)\n  -- 4. toServiceB (InventoryService)\n  -- 5. toAggregator (Aggregator)"
          scopeNodes := ["node-scatter", "node-buffer", "node-svcA", "node-svcB", "node-aggregator"]
          dischargedNodes := ["node-filter", "node-router"]
          excludedNodes := ["node-dlq", "node-compliance"]
          scopeEdges := ["edge-scatter-buffer", "edge-buffer-svcA", "edge-buffer-svcB", "edge-svcA-buffer", "edge-svcB-buffer", "edge-buffer-agg"]
          dischargedEdges := ["edge-in-filter", "edge-filter-router", "edge-router-scatter"]
          excludedEdges := ["edge-filter-dlq", "edge-router-compliance"] }
      , { layerTag := "Step 4 (QED)"
          title := "Provenance Contradiction + Structural Secret Redaction"
          method := "Contradiction + Typed Redaction"
          location := "Integration/Examples/OrderGateway.lean:661-695"
          invariantLabel := "No restricted orderId in ClientReceipt · No secret fields in ClientReceipt type"
          intuition := "Every emitted `ClientReceipt r` comes from a non-empty completed group (`2 ≤ items.length`), so `orderGateway_client_only_valid_standard` extracts a real submitted order `o ∈ inputs` with `o.orderId = r.orderId`, `0 < o.amountCents`, and `o.risk = .standard`. If `targetId` only had invalid/restricted orders, that directly contradicts `hRestricted`!"
          hypotheses :=
            [ "hr : GatewayOutput.clientReceipt r ∈ (orderGateway.trace inputs).2"
            , "from provenance: ∃ o ∈ inputs, o.orderId = r.orderId ∧ 0 < o.amountCents ∧ o.risk = .standard"
            , "hRestricted : o.orderId = targetId → o.amountCents = 0 ∨ o.risk ≠ .standard"
            , "heq : r.orderId = targetId  (assumed for contradiction)" ]
          goal := "⊢ False  (either `0 < 0` closed by `omega`, or `hne hrsk`)\n✓ 0 goals remaining (QED!)"
          leanCode := "theorem orderGateway_restricted_never_to_client ... := by\n  intro r hr heq\n  rcases orderGateway_client_only_valid_standard inputs r hr with ⟨o, hmem, hid, hamt, hrsk⟩\n  have hbad := hRestricted o hmem (hid.trans heq)\n  rcases hbad with hzero | hne\n  · omega\n  · exact hne hrsk"
          scopeNodes := []
          dischargedNodes := ["node-input", "node-filter", "node-router", "node-scatter", "node-buffer", "node-svcA", "node-svcB", "node-aggregator", "node-redactor", "node-client"]
          excludedNodes := ["node-dlq", "node-compliance", "node-audit"]
          scopeEdges := []
          dischargedEdges := ["edge-in-filter", "edge-filter-router", "edge-router-scatter", "edge-scatter-buffer", "edge-buffer-svcA", "edge-buffer-svcB", "edge-svcA-buffer", "edge-svcB-buffer", "edge-buffer-agg", "edge-agg-redactor", "edge-redactor-client"]
          excludedEdges := ["edge-filter-dlq", "edge-router-compliance", "edge-agg-audit"] }
      ]
  }

private def conservationFlow : ProofFlow :=
  { shortTitle := "3. Zero Order Loss (Conservation)"
    theoremName := "orderGateway_conserves_order"
    proofBrief := "For every orderId and every trace (even mid-flight), 2 × (# submitted orders) = inFlight/pending state weight + output weight across all 4 ports. Composes `Conserves.loopScheduled` with `scatterGather_correlation_isolation` across the Redactor."
    statement := "theorem orderGateway_conserves_order (target : Nat) (inputs : List GatewayInput) :\n    listWeight (gatewayInputWeight target) inputs =\n      gatewayStateWeight target (orderGateway.trace inputs).1 +\n      listWeight (gatewayOutputWeight target) (orderGateway.trace inputs).2"
    meaning := "For ANY orderId `target` and ANY trace (even stopped mid-flight), total submitted order weight strictly equals remaining in-flight/pending state weight plus accounted output weight across all 4 ports."
    steps :=
      [ { layerTag := "Core Algebra"
          title := "Compositional Conservation Laws on `Machine`"
          method := "Algebraic Lifting"
          location := "Integration/Core/Properties.lean:190-330"
          invariantLabel := "μS s + μI i = μS s' + ∑ μO os  (preserved by >>>, ⊕ₘ, dimap, loopScheduled)"
          intuition := "Instead of proving conservation from scratch for every system, we prove ONCE in the core library that if components conserve a weight measure `μ`, then their sequential pipeline (`>>>`), parallel sum (`⊕ₘ`), interface adaptation (`dimap`), and asynchronous reordering feedback (`loopScheduled`) ALL conserve `μ` automatically!"
          hypotheses :=
            [ "Conserves.seq : Conserves a μI μSA μJ → Conserves b μJ μSB μK → Conserves (a >>> b) ..."
            , "Conserves.sum : Conserves a ... → Conserves b ... → Conserves (a ⊕ₘ b) ..."
            , "Conserves.loopScheduled : uses `listWeight_removeAt` + `listWeight_partitionSum`" ]
          goal := "⊢ Any network built from conserving components conserves information across arbitrary traces"
          leanCode := "structure Conserves (m : Machine I O) (μI : I → Nat) (μS : m.State → Nat) (μO : O → Nat) : Prop where\n  step_conserves : ∀ s i, μS s + μI i = μS (m.step s i).1 + listWeight μO (m.step s i).2"
          scopeNodes := ["node-scatter", "node-buffer", "node-svcA", "node-svcB"]
          dischargedNodes := []
          excludedNodes := []
          scopeEdges := ["edge-scatter-buffer", "edge-buffer-svcA", "edge-buffer-svcB", "edge-svcA-buffer", "edge-svcB-buffer", "edge-buffer-agg"]
          dischargedEdges := []
          excludedEdges := [] }
      , { layerTag := "Components"
          title := "Every EIP Pattern Proves Local Conservation"
          method := "Per-Pattern Conservation"
          location := "Filter.lean:61 · Aggregator.lean:234 · ScatterGather.lean:244"
          invariantLabel := "Filter (lossless) + Router + Translator + Aggregator ⇒ ScatterGather"
          intuition := "Each pattern proves its own local balance equation: `messageFilter` keeps discarded orders as `.discarded`; `aggregator_conserves` uses `KVMap.weight_take_some` / `weight_upsert_some` so pending buckets move cleanly into `.completed` or `.lateDuplicate`. Composing them yields `scatterGather_conserves_key` automatically!"
          hypotheses :=
            [ "messageFilter_conserves : accepted + discarded weight = input weight"
            , "aggregator_conserves : pending weight + incoming = pending' + completed + lateDuplicate"
            , "scatterGather_conserves_key : 2 * reqs = inFlight + pending + completed + lateDuplicates" ]
          goal := "⊢ Conserves (scatterGather paymentService inventoryService) (sgInputKeyWeight target) ..."
          leanCode := "theorem scatterGather_conserves_key (svcA : Req → RespA) (svcB : Req → RespB) (target : K) :\n    Conserves (scatterGather svcA svcB)\n      (sgInputKeyWeight target) (sgStateKeyWeight svcA svcB target) (sgOutputKeyWeight target) := by\n  have h := Conserves.loopScheduled (scatterGatherBody_conserves_key svcA svcB target)"
          scopeNodes := ["node-filter", "node-dlq", "node-router", "node-compliance", "node-aggregator", "node-audit"]
          dischargedNodes := ["node-scatter", "node-buffer", "node-svcA", "node-svcB"]
          excludedNodes := []
          scopeEdges := ["edge-filter-dlq", "edge-router-compliance", "edge-agg-audit"]
          dischargedEdges := ["edge-scatter-buffer", "edge-buffer-svcA", "edge-buffer-svcB", "edge-svcA-buffer", "edge-svcB-buffer", "edge-buffer-agg"]
          excludedEdges := []
          bugTitle := "Developer replaces lossless `messageFilter` with silent-drop `lossyFilter`"
          bugDesc := "If invalid orders are silently dropped (`[]`) instead of routed to `Invalid DLQ`, conservation becomes mathematically FALSE — proved by our negative theorem `lossyFilter_not_conserves`!"
          bugError := "Proven impossible by Filter.lean:73 (`lossyFilter_not_conserves`):\n  pred m = false ∧ 0 < μ m  ⊢  ¬ Conserves (lossyFilter pred) μ (fun _ => 0) μ"
          bugNodes := ["node-filter", "node-dlq"]
          bugEdges := ["edge-filter-dlq"] }
      , { layerTag := "Redaction"
          title := "Correlation Isolation Bridges Redactor Weight"
          method := "Invariant-Guarded Equivalence"
          location := "Integration/Examples/OrderGateway.lean:800-822"
          invariantLabel := "∀ e ∈ items, e.corrId = k  ⇒  weight (ClientReceipt) = weight (items)"
          intuition := "The Redactor collapses a list of replies `items` into a single `ClientReceipt` carrying `confirmedServices := items.length`. Because `scatterGather_correlation_isolation` guarantees EVERY item in `items` has `e.corrId = k`, collapsing them preserves exact per-key weight!"
          hypotheses :=
            [ "hcorr : ∀ e ∈ items, e.corrId = k   (from `scatterGather_correlation_isolation`)"
            , "listWeight_envelopeKey_of_all_eq : listWeight (envelopeKeyWeight target) items = if k == target then items.length else 0" ]
          goal := "⊢ gatewayOutputWeight target (redactAggOutput out) = sgOutputKeyWeight target out"
          leanCode := "theorem redactAggOutput_conserves_under_corr (target : Nat) (out : AggregatorOutput Nat ServiceReply)\n    (hcorr : ...) : gatewayOutputWeight target (redactAggOutput out) = sgOutputKeyWeight target out := by\n  cases out with\n  | lateDuplicate env => rfl\n  | completed k items => rw [listWeight_envelopeKey_of_all_eq target k items hcorr]"
          scopeNodes := ["node-redactor", "node-client"]
          dischargedNodes := ["node-aggregator"]
          excludedNodes := []
          scopeEdges := ["edge-agg-redactor", "edge-redactor-client"]
          dischargedEdges := ["edge-buffer-agg"]
          excludedEdges := [] }
      , { layerTag := "End-to-End (QED)"
          title := "Full Gateway Trace Conservation Balance"
          method := "Induction + `omega`"
          location := "Integration/Examples/OrderGateway.lean:832-975"
          invariantLabel := "2 × (# submitted orders for k) = inFlight/pending(k) + allOutputs(k)"
          intuition := "Combining all 4 branches (invalid = 2, compliance = 2, standard = 2, delivery = 0) with `hInitW : gatewayStateWeight target init = 0`, linear arithmetic (`omega`) closes the global trace conservation equation across the entire gateway! Zero goals remain (QED)."
          hypotheses :=
            [ "hInitCorr : AggregatorCorrInv orderGateway.init.2.1.2.1.1.2.2"
            , "hInitW : gatewayStateWeight target orderGateway.init = 0"
            , "hSGCons : scatterGather_conserves_key paymentService inventoryService target" ]
          goal := "⊢ listWeight (gatewayInputWeight target) inputs =\n    gatewayStateWeight target (orderGateway.trace inputs).1 +\n    listWeight (gatewayOutputWeight target) (orderGateway.trace inputs).2\n✓ 0 goals remaining (QED!)"
          leanCode := "have hFinal := hStep orderGateway.init inputs hInitCorr\nrw [hInitW, Nat.zero_add] at hFinal\nexact hFinal"
          scopeNodes := []
          dischargedNodes := ["node-input", "node-filter", "node-router", "node-dlq", "node-compliance", "node-scatter", "node-buffer", "node-svcA", "node-svcB", "node-aggregator", "node-redactor", "node-client", "node-audit"]
          excludedNodes := []
          scopeEdges := []
          dischargedEdges := ["edge-in-filter", "edge-filter-dlq", "edge-filter-router", "edge-router-compliance", "edge-router-scatter", "edge-scatter-buffer", "edge-buffer-svcA", "edge-buffer-svcB", "edge-svcA-buffer", "edge-svcB-buffer", "edge-buffer-agg", "edge-agg-redactor", "edge-redactor-client", "edge-agg-audit"]
          excludedEdges := [] }
      ]
  }

private def complianceFlow : ProofFlow :=
  { shortTitle := "4. Mandatory Compliance Escalation"
    theoremName := "orderGateway_restricted_routed_to_compliance"
    proofBrief := "Every valid non-standard order (highRisk, sanctioned, internalTest) is guaranteed to appear on Compliance Queue. Proved by list induction + deterministic step unfolding independent of internal Scatter-Gather state."
    statement := "theorem orderGateway_restricted_routed_to_compliance (inputs : List GatewayInput) (o : OrderRequest)\n    (hmem : Sum.inl o ∈ inputs) (hamt : 0 < o.amountCents) (hne : o.risk ≠ .standard) :\n    GatewayOutput.complianceReview o ∈ (orderGateway.trace inputs).2"
    meaning := "Not only do restricted orders never reach the client—every valid highRisk, sanctioned, or internalTest order is mathematically GUARANTEED to be emitted to the Compliance Queue."
    steps :=
      [ { layerTag := "Step 1"
          title := "Inductive Search Over Input Trace"
          method := "List Induction"
          location := "Integration/Examples/OrderGateway.lean:705-715"
          invariantLabel := "Sum.inl o ∈ xs  ⇒  .complianceReview o ∈ outputs"
          intuition := "We prove `orderGateway_runList_compliance` by induction on `xs = inp :: rest` from ANY starting state `s`. Either `o` is the head element `inp`, or `o` is somewhere inside `rest` (handled directly by the induction hypothesis + `List.mem_append_right`)."
          hypotheses :=
            [ "hmem : Sum.inl o ∈ inp :: rest"
            , "hamt : 0 < o.amountCents"
            , "hne : o.risk ≠ .standard"
            , "ih : Sum.inl o ∈ rest → .complianceReview o ∈ (runList s₁ rest).2" ]
          goal := "⊢ GatewayOutput.complianceReview o ∈ p.2 ++ q.2"
          leanCode := "rcases List.mem_cons.mp hmem with rfl | htail\n· apply List.mem_append_left\n  ...\n· exact List.mem_append_right _ (ih (orderGateway.step s inp).1 htail)"
          scopeNodes := ["node-input"]
          dischargedNodes := []
          excludedNodes := ["node-scatter", "node-buffer", "node-svcA", "node-svcB", "node-aggregator", "node-redactor", "node-client", "node-audit"]
          scopeEdges := ["edge-in-filter"]
          dischargedEdges := []
          excludedEdges := ["edge-router-scatter"] }
      , { layerTag := "Step 2 (QED)"
          title := "Deterministic Routing Regardless of Internal State"
          method := "Step Unfolding"
          location := "Integration/Examples/OrderGateway.lean:716-735"
          invariantLabel := "isValidOrder o = true ∧ isStandardRisk o = false ⇒ emit [.complianceReview o]"
          intuition := "When `Sum.inl o` is processed at the head, `orderGateway_step_inl` evaluates `isValidOrder o = true` and `isStandardRisk o = false`, immediately emitting `[.complianceReview o]`—completely independent of what is queued inside `Scatter-Gather`! Zero goals remain (QED)."
          hypotheses :=
            [ "hv : isValidOrder o = true   (from `hamt`)"
            , "hs : isStandardRisk o = false (from `hne`)"
            , "hOut : (orderGateway.step s (Sum.inl o)).2 = [.complianceReview o]" ]
          goal := "⊢ GatewayOutput.complianceReview o ∈ [GatewayOutput.complianceReview o]\n✓ 0 goals remaining (QED!)"
          leanCode := "have ⟨_, hOut⟩ := orderGateway_step_inl s o\nrw [hOut]\nhave hv : isValidOrder o = true := by simp [isValidOrder, hamt]\nhave hs : isStandardRisk o = false := by simp [isStandardRisk, hne]\nsimp [hv, hs]"
          scopeNodes := []
          dischargedNodes := ["node-input", "node-filter", "node-router", "node-compliance"]
          excludedNodes := ["node-dlq", "node-scatter", "node-buffer", "node-svcA", "node-svcB", "node-aggregator", "node-redactor", "node-client", "node-audit"]
          scopeEdges := []
          dischargedEdges := ["edge-in-filter", "edge-filter-router", "edge-router-compliance"]
          excludedEdges := ["edge-filter-dlq", "edge-router-scatter"] }
      ]
  }

private def orderGatewayExample : PipelineExample :=
  { tag := "Advanced Example · Stateful Async (13 nodes · Rust FFI)"
    title := "Order & Payment Integration Gateway"
    description := "Full asynchronous Scatter-Gather + Aggregator gateway compiled to Rust via C FFI, with 4 end-to-end safety & conservation proofs."
    flowSummary := "Order → Filter → Router → Async Scatter-Gather (Pay ∥ Inv → Agg) → Redactor → Client"
    pipelineBrief := "An OrderRequest (orderId, amountCents, risk) passes a Message Filter (0 < amountCents; zero-amount orders go to Invalid Order DLQ) and Content Router (highRisk / sanctioned / internalTest go to Compliance Queue; only .standard proceeds). Standard orders enter an asynchronous Scatter-Gather (loopScheduled), fanning out into a reorderable Async Buffer feeding Payment Service (+bankSecretToken) and Inventory Service (+warehouseBin). Replies return out-of-order to the Aggregator (expected = 2), which completes each orderId once (diverting duplicates to Duplicate Audit) and passes completed pairs to the Client Redactor to strip internal secrets before emitting ClientReceipt. Compiled directly into the native Rust runtime via C FFI."
    graph := orderGraph
    flows := [noDoubleReceiptFlow, nonLeakageFlow, conservationFlow, complianceFlow] }

private def taxonomyJson : String :=
  let row (cls alg comb pats stat : String) : String :=
    "{" ++
    "\"className\":" ++ jsonStr cls ++ "," ++
    "\"algebra\":" ++ jsonStr alg ++ "," ++
    "\"combinator\":" ++ jsonStr comb ++ "," ++
    "\"patterns\":" ++ jsonStr pats ++ "," ++
    "\"status\":" ++ jsonStr stat ++
    "}"
  jsonArr
    [ row "1. Data / Envelope Algebra" "Envelope K P, Fragment K P" "Typed records & indicators" "Message, Correlation ID, Message Sequence, Envelope Wrapper" "Verified"
    , row "2. Pure Morphisms" "I → O" "Machine.lift" "Message Translator, PII Anonymizer, Client Redactor" "Verified"
    , row "3. Exclusive Choice Morphisms" "I → A ⊕ B / Sigma Out" "Machine.lift (coproduct)" "Message Filter (lossless), Content-Based Router (2-way & N-way)" "Verified"
    , row "4. Multi-Output Kleisli" "I → List O" "Machine.liftMany" "Splitter, Scatter Fan-Out, Multicast, Wire Tap" "Verified"
    , row "5. Buffering / Channels" "Stateful List M queue/bag" "fifoChannel / reorderingChannel" "Message Channel, Point-to-Point Channel, Dead Letter Channel" "Verified"
    , row "6. Stateful Correlation" "KVMap K (List E) × List K" "aggregator K P n" "Aggregator (with late-duplicate accounting)" "Verified"
    , row "7. Orchestrated Networks" ">>>, ⊕ₘ, dimap, loopScheduled" "Composed Machine" "Clinical Anonymization Pipeline, Scatter-Gather, Order Gateway" "Verified + Rust FFI"
    ]

def main (args : List String) : IO Unit := do
  let _ := verifiedProofAnchors
  let outPath := args.headD "docs/integration-report.html"
  let examples := [widgetGadgetExample, medicalExample, orderGatewayExample]
  let examplesJson := jsonArr (examples.map exampleToJson)
  let html := renderProofVisualizer examplesJson taxonomyJson
  IO.FS.writeFile outPath html
  IO.println s!"Generated Guóhuà Lean 4 Proof Visualizer at: {outPath}"
  IO.println s!"  - Example 1 (EIP Book Classic): Widget & Gadget Order — Composed Message Processor (8 nodes, 3 proofs)"
  IO.println s!"  - Example 2 (Simple Stateless): Clinical Data Anonymization Pipeline (7 nodes, 3 proofs)"
  IO.println s!"  - Example 3 (Advanced Async):   Order & Payment Gateway (13 nodes, 4 proofs)"

end Integration.Tools

def main (args : List String) : IO Unit :=
  Integration.Tools.main args
