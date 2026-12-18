import Lean.Data.Json
import Integration.Core.Manifest
import Integration.Core.Reflect
import Integration.Examples.OrderGateway

/-!
# Order & Payment Integration Gateway — Single-Source Compiled Manifest (`Manifest.lean`)

Single source of truth for:
- Compiled 13-node async `TopologyIR` paired with the exact proved `orderGateway` (`rfl` witness).
- Kernel-reflected theorems (`kernelTheorem%`) pulling real docstrings, formal statements,
  and `Lean.collectAxioms` verification straight from the Lean 4 kernel.
- Lean-side JSON decoder (`decodeOrderRequest`) eliminating Rust enum/field drift.
-/

namespace Integration.Examples.OrderGateway

open Integration.Core
open Integration.Core.Reflect
open Lean (Json)

/-! ### Compiled Topology IR (Single Source for Auto-Generated Guóhuà UI) -/

def orderGatewayTopology : TopologyIR := {
  width := 1120
  height := 470
  groups := [
    { label := "Async Scatter-Gather", x := 488, y := 108, w := 402, h := 340 }
  ]
  nodes := [
    { id := "n-in", kind := "source", x := 70, y := 250,
      title := "Order", subtitle := "OrderRequest",
      description := "Incoming customer order carrying orderId, customerId, item, amountCents, and RiskTier." },
    { id := "n-flt", kind := "filter", x := 215, y := 250,
      title := "Filter", subtitle := "0 < amount",
      description := "Lossless Message Filter diverting zero-amount orders to Invalid DLQ." },
    { id := "n-dlq", kind := "sink", x := 345, y := 84, labelPos := "above", portId := "invalidOrder",
      title := "Invalid DLQ", subtitle := "invalidOrder",
      description := "Dead-Letter sink for invalid zero-amount orders (never silently dropped)." },
    { id := "n-rtr", kind := "router", x := 370, y := 250,
      title := "Router", subtitle := "risk == standard",
      description := "Exclusive Content-Based Router escalating highRisk, sanctioned, and internalTest orders to Compliance." },
    { id := "n-cmp", kind := "sink", x := 535, y := 78, labelPos := "above", portId := "complianceReview",
      title := "Compliance", subtitle := "complianceReview",
      description := "Mandatory compliance escalation sink for every valid non-standard order." },
    { id := "n-sct", kind := "splitter", x := 535, y := 240, labelPos := "above",
      title := "Scatter", subtitle := "fan-out A, B",
      description := "Splits each standard order into parallel Payment and Inventory backend requests." },
    { id := "n-buf", kind := "stateful", x := 570, y := 358,
      title := "Async Buffer", subtitle := "reorderable",
      description := "Explicitly scheduled in-flight network buffer allowing arbitrary message reordering." },
    { id := "n-svcA", kind := "translator", x := 750, y := 174, labelPos := "right",
      title := "Payment Svc", subtitle := "+secretToken",
      description := "Internal Payment Service returning approval status plus sensitive bankSecretToken." },
    { id := "n-svcB", kind := "translator", x := 750, y := 268, labelPos := "right",
      title := "Inventory Svc", subtitle := "+warehouseBin",
      description := "Internal Inventory Service returning reservation status plus warehouseInternalBin." },
    { id := "n-agg", kind := "stateful", x := 770, y := 374,
      title := "Aggregator", subtitle := "completed ledger",
      description := "Correlated stateful Aggregator with completed-key ledger enforcing at-most-once completion." },
    { id := "n-red", kind := "translator", x := 940, y := 254, labelPos := "right",
      title := "Redactor", subtitle := "strips secrets",
      description := "Message Translator stripping bankSecretToken and warehouseInternalBin into ClientReceipt." },
    { id := "n-cli", kind := "sink", x := 1012, y := 128, labelPos := "above", portId := "clientReceipt",
      title := "Client Receipt", subtitle := "clientReceipt",
      description := "Client-safe receipt channel proved to emit at most one receipt per valid standard order." },
    { id := "n-aud", kind := "sink", x := 992, y := 382, portId := "duplicateAudit",
      title := "Audit", subtitle := "duplicateAudit",
      description := "Audit sink capturing late duplicate replies after an order has already completed." }
  ]
  edges := [
    { id := "e1",  src := "n-in",   dst := "n-flt",  curveOffset := -14 },
    { id := "e2",  src := "n-flt",  dst := "n-dlq",  curveOffset := -34, portId := "invalidOrder" },
    { id := "e3",  src := "n-flt",  dst := "n-rtr",  curveOffset := 14 },
    { id := "e4",  src := "n-rtr",  dst := "n-cmp",  curveOffset := -34, portId := "complianceReview" },
    { id := "e5",  src := "n-rtr",  dst := "n-sct",  curveOffset := -14 },
    { id := "e6",  src := "n-sct",  dst := "n-buf",  curveOffset := -10 },
    { id := "e7",  src := "n-buf",  dst := "n-svcA", curveOffset := -26 },
    { id := "e8",  src := "n-svcA", dst := "n-buf",  curveOffset := -18 },
    { id := "e9",  src := "n-buf",  dst := "n-svcB", curveOffset := -16 },
    { id := "e10", src := "n-svcB", dst := "n-buf",  curveOffset := -18 },
    { id := "e11", src := "n-buf",  dst := "n-agg",  curveOffset := 16 },
    { id := "e12", src := "n-agg",  dst := "n-red",  curveOffset := 16, portId := "clientReceipt" },
    { id := "e13", src := "n-red",  dst := "n-cli",  curveOffset := 14, portId := "clientReceipt" },
    { id := "e14", src := "n-agg",  dst := "n-aud",  curveOffset := 16, portId := "duplicateAudit" }
  ]
}

/-- Dual shallow+deep compiled machine certified identical to the proved `orderGateway`. -/
def compiledOrderGateway : CompiledMachine GatewayInput GatewayOutput :=
  { machine := orderGateway, topology := orderGatewayTopology }

theorem compiledOrderGateway_eq : compiledOrderGateway.machine = orderGateway := rfl

/-! ### Complete Compiled Manifest (All UI Text, Forms, Ports & Kernel Theorems) -/

def orderGatewayManifest : PipelineManifest := {
  id := "order-gateway"
  title := "Order & Payment Integration Gateway"
  subtitle := "Stateful 13-Node Async Scatter-Gather Gateway (Compiled from Lean 4)"
  description := "Composes lossless filtering, risk-based compliance routing, asynchronous reorderable Scatter-Gather, correlated deduplicating aggregation, and secret redaction — with 5 kernel-verified guarantees."
  specFile := "Integration/Examples/OrderGateway/Spec.lean"
  isStateful := true
  inputTypeName := "OrderRequest"
  inputSchema := [
    { name := "orderId",     label := "Order ID",       fieldType := .nat,    defaultValue := "601",      description := "Unique correlation ID for this order" },
    { name := "amountCents", label := "Amount (cents)", fieldType := .nat,    defaultValue := "125000",   description := "Order amount in cents (0 routes to Invalid DLQ)" },
    { name := "customerId",  label := "Customer ID",    fieldType := .string, defaultValue := "alice",    description := "Submitting customer identifier" },
    { name := "item",        label := "Item",           fieldType := .string, defaultValue := "thinkpad", description := "Item SKU (OUT_OF_STOCK fails inventory check)" },
    { name := "risk",        label := "Risk Tier",      fieldType := .enum ["standard", "highRisk", "sanctioned", "internalTest"], defaultValue := "standard", description := "Only standard orders enter automated fulfillment" }
  ]
  ports := [
    { id := "clientReceipt",    label := "ClientReceipt", accent := "jade",
      description := "Redacted client receipts (valid standard orders only, at most once per orderId)." },
    { id := "complianceReview", label := "ComplianceReview", accent := "plum",
      description := "Mandatory escalation channel for highRisk, sanctioned, and internalTest orders." },
    { id := "invalidOrder",     label := "InvalidOrder DLQ", accent := "ochre",
      description := "Dead-letter queue capturing zero-amount orders without silent loss." },
    { id := "duplicateAudit",   label := "DuplicateAudit", accent := "azurite",
      description := "Audit channel recording late duplicate replies after order completion." }
  ]
  topology := orderGatewayTopology
  presets := [
    { label := "+ Valid Standard",
      description := "Valid standard order → enters Async Scatter-Gather",
      inputJson := "{\"orderId\":601,\"customerId\":\"alice\",\"item\":\"laptop\",\"amountCents\":125000,\"risk\":\"standard\"}" },
    { label := "+ Sanctioned",
      description := "Sanctioned order → immediately escalated to ComplianceReview",
      inputJson := "{\"orderId\":602,\"customerId\":\"mallory\",\"item\":\"gold-bar\",\"amountCents\":950000,\"risk\":\"sanctioned\"}" },
    { label := "+ High Risk",
      description := "High-risk order → immediately escalated to ComplianceReview",
      inputJson := "{\"orderId\":603,\"customerId\":\"riskbot\",\"item\":\"luxury-watch\",\"amountCents\":750000,\"risk\":\"highRisk\"}" },
    { label := "+ Zero-Amount Bug",
      description := "Invalid amount=0 → routed to InvalidOrder DLQ",
      inputJson := "{\"orderId\":604,\"customerId\":\"bob\",\"item\":\"zero-bug\",\"amountCents\":0,\"risk\":\"standard\"}" }
  ]
  sampleScenario := String.intercalate "\n" [
    "{\"orderId\":501,\"customerId\":\"alice\",\"item\":\"thinkpad\",\"amountCents\":180000,\"risk\":\"standard\"}",
    "{\"orderId\":502,\"customerId\":\"mallory\",\"item\":\"sanctioned-tx\",\"amountCents\":950000,\"risk\":\"sanctioned\"}",
    "{\"orderId\":503,\"customerId\":\"riskbot\",\"item\":\"luxury-watch\",\"amountCents\":750000,\"risk\":\"highRisk\"}",
    "{\"orderId\":504,\"customerId\":\"qabot\",\"item\":\"smoke-test\",\"amountCents\":100,\"risk\":\"internalTest\"}",
    "{\"orderId\":505,\"customerId\":\"bob\",\"item\":\"zero-bug\",\"amountCents\":0,\"risk\":\"standard\"}",
    "{\"orderId\":506,\"customerId\":\"carol\",\"item\":\"mech-keyboard\",\"amountCents\":18500,\"risk\":\"standard\"}",
    "deliver 3",
    "deliver 2",
    "deliver 3",
    "deliver 2",
    "weight 501",
    "drain",
    "{\"orderId\":501,\"customerId\":\"alice\",\"item\":\"thinkpad\",\"amountCents\":180000,\"risk\":\"standard\"}",
    "drain"
  ]
  theorems := [
    kernelTheorem% Integration.Examples.OrderGateway.orderGateway_client_only_valid_standard
      "Client Non-Leakage (Valid Standard Only)",
    kernelTheorem% Integration.Examples.OrderGateway.orderGateway_restricted_routed_to_compliance
      "Mandatory Compliance Escalation",
    kernelTheorem% Integration.Examples.OrderGateway.orderGateway_no_double_receipt
      "At-Most-Once Fulfillment (No Duplicate Receipts)",
    kernelTheorem% Integration.Examples.OrderGateway.orderGateway_conserves_order
      "Zero Order Loss (Strict Weight Conservation)",
    kernelTheorem% Integration.Examples.OrderGateway.verifiedOrderGateway
      "Full Frozen Spec Witness (Spec.lean)"
  ]
}

/-! ### Lean-Side Typed JSON Decoder & Output Router (Zero Rust Enum/Schema Drift) -/

private def riskFromString : String → Except String RiskTier
  | "standard"     => .ok .standard
  | "highRisk"     => .ok .highRisk
  | "sanctioned"   => .ok .sanctioned
  | "internalTest" => .ok .internalTest
  | other          => .error s!"Unknown RiskTier `{other}`"

private def riskToStr : RiskTier → String
  | .standard     => "standard"
  | .highRisk     => "highRisk"
  | .sanctioned   => "sanctioned"
  | .internalTest => "internalTest"

def decodeOrderRequest (raw : String) : Except String OrderRequest := do
  let j ← Json.parse raw
  let orderId     ← j.getObjValAs? Nat "orderId"
  let customerId  ← j.getObjValAs? String "customerId"
  let item        ← j.getObjValAs? String "item"
  let amountCents ← j.getObjValAs? Nat "amountCents"
  let riskStr     ← j.getObjValAs? String "risk"
  let risk        ← riskFromString riskStr
  return { orderId, customerId, item, amountCents, risk }

def encodeGatewayOutput : GatewayOutput → RoutedOutput
  | .clientReceipt r =>
    { port := "clientReceipt"
      payload := jsonObj [
        ("kind", jsonStr "clientReceipt"),
        ("orderId", toString r.orderId),
        ("customerId", jsonStr r.customerId),
        ("item", jsonStr r.item),
        ("amountCents", toString r.amountCents),
        ("paymentOk", jsonBool r.paymentOk),
        ("inventoryOk", jsonBool r.inventoryOk),
        ("confirmedServices", toString r.confirmedServices)
      ]
      highlightNodes := ["n-buf", "n-svcA", "n-svcB", "n-agg", "n-red", "n-cli"]
      highlightEdges := ["e7", "e8", "e9", "e10", "e11", "e12", "e13"] }
  | .complianceReview o =>
    { port := "complianceReview"
      payload := jsonObj [
        ("kind", jsonStr "complianceReview"),
        ("orderId", toString o.orderId),
        ("customerId", jsonStr o.customerId),
        ("item", jsonStr o.item),
        ("amountCents", toString o.amountCents),
        ("risk", jsonStr (riskToStr o.risk))
      ]
      highlightNodes := ["n-in", "n-flt", "n-rtr", "n-cmp"]
      highlightEdges := ["e1", "e3", "e4"] }
  | .invalidOrder o =>
    { port := "invalidOrder"
      payload := jsonObj [
        ("kind", jsonStr "invalidOrder"),
        ("orderId", toString o.orderId),
        ("customerId", jsonStr o.customerId),
        ("item", jsonStr o.item),
        ("amountCents", toString o.amountCents),
        ("risk", jsonStr (riskToStr o.risk))
      ]
      highlightNodes := ["n-in", "n-flt", "n-dlq"]
      highlightEdges := ["e1", "e2"] }
  | .duplicateAudit oid =>
    { port := "duplicateAudit"
      payload := jsonObj [
        ("kind", jsonStr "duplicateAudit"),
        ("orderId", toString oid)
      ]
      highlightNodes := ["n-buf", "n-agg", "n-aud"]
      highlightEdges := ["e11", "e14"] }

private def drainLoop (fuel : Nat) (s : orderGateway.State) (acc : List GatewayOutput) :
    orderGateway.State × List GatewayOutput :=
  match fuel with
  | 0 => (s, acc)
  | fuel' + 1 =>
    if s.2.1.2.1.2.isEmpty then (s, acc)
    else
      let (s', outs) := orderGateway.step s (.inr 0)
      drainLoop fuel' s' (acc ++ outs)

def spawnOrderGatewayLive : Unit → LivePipeline := fun _ => {
  S := orderGateway.State
  state := orderGateway.init
  stepJson := fun s raw => do
    let req ← decodeOrderRequest raw
    let (s', outs) := orderGateway.step s (.inl req)
    return (s', outs.map encodeGatewayOutput)
  deliver := fun s idx =>
    let (s', outs) := orderGateway.step s (.inr idx)
    (s', outs.map encodeGatewayOutput)
  drain := fun s =>
    let (s', outs) := drainLoop 2048 s []
    (s', outs.map encodeGatewayOutput)
  inflight := fun s => s.2.1.2.1.2.length
  weightOf := fun s target => gatewayStateWeight target s
}

def orderGatewayRegistration : PipelineRegistration := {
  manifest := orderGatewayManifest
  spawn := spawnOrderGatewayLive
}

end Integration.Examples.OrderGateway
