import Anicut.Compile.Json
import Anicut.Compile.Manifest
import Anicut.Compile.Reflect
import Examples.OfflinePosSync

/-!
# Offline-First Retail POS + Digital Ledger — Single-Source Manifest (`Manifest.lean`)

Exports `offlinePosRegistration` over the universal 8-symbol C ABI, using our zero-dependency
recursive JSON parser (`Anicut.Compile.Json`) to accept nested `LineItem` carts, `EventEnvelope`
sync batches, refunds, and restocks.

Egress ports:
- `syncAck` (`jade`): confirmed sales, refunds, restocks, and idempotent duplicate ACKs
- `oversellAudit` (`ochre`): deterministic offline oversell variance alerts
- `rejected` (`vermilion`): role/PIN rejections, stale sequences, and buffered out-of-order notices
-/

namespace Examples.OfflinePosSync

open Anicut.Core
open Anicut.Patterns
open Anicut.Compile
open Anicut.Compile.Reflect

def offlinePosTopology : TopologyIR := {
  width := 1120
  height := 460
  nodes := [
    { id := "pos-in", kind := "source", x := 85, y := 230,
      title := "Offline Terminal Sync", subtitle := "EventEnvelope (device, seq)",
      description := "Receives batched offline POS commands (completeSale with nested LineItems, refundSale, restock) over flaky networks." },
    { id := "pos-idem", kind := "stateful", x := 325, y := 230,
      title := "Idempotent Causal Gate", subtitle := "dedup + per-device seq",
      description := "Deduplicates retry storms by eventId and sequences per-device commands strictly by monotonic seq." },
    { id := "pos-core", kind := "stateful", x := 605, y := 230,
      title := "Verified POS Core", subtitle := "Int stock + Double-Entry",
      description := "Enforces manager role guards, computes exact integer pricing matching TS client kernel, and preserves signed inventory and ledger conservation." },
    { id := "pos-ack", kind := "sink", x := 960, y := 115, labelPos := "above", portId := "syncAck",
      title := "Sync ACK & Ledger", subtitle := "syncAck",
      description := "Authoritative saleRecorded, refundRecorded, restocked, and cached duplicate ACKs returned to terminals." },
    { id := "pos-ov", kind := "sink", x := 960, y := 235, portId := "oversellAudit",
      title := "Oversell Variance", subtitle := "oversellAudit",
      description := "Non-loss offline conflict reconciliation: emits variance audit records whenever disconnected registers oversell past 0." },
    { id := "pos-rej", kind := "sink", x := 960, y := 355, portId := "rejected",
      title := "Guard / Out-of-Order", subtitle := "rejected",
      description := "Role/PIN rejections (cashier refund or >15% discount), stale seq drops, and buffered future-seq notifications." }
  ]
  edges := [
    { id := "pe-1", src := "pos-in",   dst := "pos-idem", curveOffset := 0,   label := "EventEnvelope" },
    { id := "pe-2", src := "pos-idem", dst := "pos-core", curveOffset := 0,   label := "in-order fresh" },
    { id := "pe-3", src := "pos-idem", dst := "pos-ack",  curveOffset := -42, label := "cached duplicate ACK", portId := "syncAck" },
    { id := "pe-4", src := "pos-core", dst := "pos-ack",  curveOffset := -14, label := "recorded", portId := "syncAck" },
    { id := "pe-5", src := "pos-core", dst := "pos-ov",   curveOffset := 0,   label := "stock < 0 variance", portId := "oversellAudit" },
    { id := "pe-6", src := "pos-core", dst := "pos-rej",  curveOffset := 20,  label := "guard / buffered", portId := "rejected" }
  ]
}

private def lineItemFields : List FieldSpec := [
  { name := "sku", label := "SKU", fieldType := .nat, defaultValue := "1" },
  { name := "qty", label := "Qty", fieldType := .nat, defaultValue := "2" },
  { name := "unitPriceCents", label := "Unit Price (cents)", fieldType := .nat, defaultValue := "1250" }
]

def offlinePosSyncManifest : SyncManifest := {
  clientCommands := [
    { name := "kind", label := "Action", fieldType := .enum ["completeSale", "refundSale", "restock"], defaultValue := "completeSale" },
    { name := "items", label := "Cart Line Items", fieldType := .list (.object lineItemFields), defaultValue := "[{\"sku\":1,\"qty\":2,\"unitPriceCents\":1250}]" }
  ]
  syncPushSchema := [
    { name := "deviceId", label := "Device ID", fieldType := .nat, defaultValue := "1" },
    { name := "seq", label := "Causal Seq", fieldType := .nat, defaultValue := "0" },
    { name := "eventId", label := "Event ID", fieldType := .nat, defaultValue := "1001" }
  ]
  syncPullSchema := [
    { name := "cursor", label := "Sync Cursor", fieldType := .nat, defaultValue := "0" }
  ]
  sharedKernelExports := [
    "lineSubtotal", "cartSubtotal", "discountCents", "taxCents",
    "grandTotalCents", "canAuthorizeDiscount", "canAuthorizeRefund", "rebaseSkuStock"
  ]
}

def offlinePosManifest : PipelineManifest := {
  id := "offline-pos-sync"
  title := "Offline-First Retail POS & Digital Ledger"
  subtitle := "Idempotent Causal Sync, Signed Int Inventory Conservation & Shared Lean -> TS Kernel"
  description := "Distributed multi-register retail POS backend. Proves exact integer pricing, signed Int inventory conservation across offline oversells, double-entry payment ledger balance, idempotent retry safety, at-most-once refunds, and manager role guards."
  specFile := "Examples/OfflinePosSync/Spec.lean"
  isStateful := true
  inputTypeName := "EventEnvelope Nat Nat PosAction"
  inputSchema := [
    { name := "kind", label := "Command",
      fieldType := .enum ["completeSale", "refundSale", "restock"],
      defaultValue := "completeSale",
      description := "POS command wrapped inside a causal idempotent envelope" },
    { name := "deviceId", label := "Device ID", fieldType := .nat, defaultValue := "1" },
    { name := "seq", label := "Device Seq", fieldType := .nat, defaultValue := "0" },
    { name := "eventId", label := "Event ID", fieldType := .nat, defaultValue := "1001" },
    { name := "saleId", label := "Sale ID", fieldType := .nat, defaultValue := "5001" },
    { name := "items", label := "Line Items",
      fieldType := .list (.object lineItemFields),
      defaultValue := "[{\"sku\":1,\"qty\":2,\"unitPriceCents\":1250}]" },
    { name := "discountPct", label := "Discount %", fieldType := .nat, defaultValue := "10" },
    { name := "taxPct", label := "Tax %", fieldType := .nat, defaultValue := "8" },
    { name := "payment", label := "Payment", fieldType := .enum ["cash", "card", "credit"], defaultValue := "cash" },
    { name := "role", label := "Role", fieldType := .enum ["cashier", "manager"], defaultValue := "cashier" }
  ]
  ports := [
    { id := "syncAck", label := "Sync ACK & Ledger", accent := "jade",
      description := "Authoritative committed sales, refunds, restocks, and idempotent duplicate ACKs." },
    { id := "oversellAudit", label := "Oversell Variance", accent := "ochre",
      description := "Deterministic variance audit emitted when offline sales drive SKU stock negative." },
    { id := "rejected", label := "Guard / Out-of-Order", accent := "vermilion",
      description := "Manager role rejections, buffered out-of-order sequences, and stale packets." }
  ]
  topology := offlinePosTopology
  presets := [
    { label := "Offline Sale (Cashier, 10% off)",
      description := "Complete a 2x SKU#1 sale ($12.50 each) with 10% discount and 8% tax",
      inputJson := "{\"kind\":\"completeSale\",\"deviceId\":1,\"seq\":0,\"eventId\":1001,\"saleId\":5001,\"items\":[{\"sku\":1,\"qty\":2,\"unitPriceCents\":1250}],\"discountPct\":10,\"taxPct\":8,\"payment\":\"cash\",\"role\":\"cashier\"}" },
    { label := "Retry Storm (Duplicate Event 1001)",
      description := "Re-send eventId=1001; returns cached duplicate ACK without mutating stock or cash",
      inputJson := "{\"kind\":\"completeSale\",\"deviceId\":1,\"seq\":0,\"eventId\":1001,\"saleId\":5001,\"items\":[{\"sku\":1,\"qty\":2,\"unitPriceCents\":1250}],\"discountPct\":10,\"taxPct\":8,\"payment\":\"cash\",\"role\":\"cashier\"}" },
    { label := "Offline Oversell (25x SKU#1)",
      description := "Disconnected terminal sells 25 units (stock drops negative with variance audit)",
      inputJson := "{\"kind\":\"completeSale\",\"deviceId\":2,\"seq\":0,\"eventId\":2001,\"saleId\":6001,\"items\":[{\"sku\":1,\"qty\":25,\"unitPriceCents\":1250}],\"discountPct\":0,\"taxPct\":8,\"payment\":\"card\",\"role\":\"cashier\"}" },
    { label := "Cashier Refund Blocked",
      description := "Cashier attempts refundSale — rejected by verified role guard",
      inputJson := "{\"kind\":\"refundSale\",\"deviceId\":1,\"seq\":1,\"eventId\":1002,\"saleId\":5001,\"role\":\"cashier\"}" },
    { label := "Manager Refund Approved",
      description := "Manager executes at-most-once refundSale restoring stock and reversing ledger",
      inputJson := "{\"kind\":\"refundSale\",\"deviceId\":1,\"seq\":2,\"eventId\":1003,\"saleId\":5001,\"role\":\"manager\"}" }
  ]
  sampleScenario := String.intercalate "\n" [
    "# 1. Offline cashier completes sale #5001 (2x SKU#1, 10% off, 8% tax)",
    "{\"kind\":\"completeSale\",\"deviceId\":1,\"seq\":0,\"eventId\":1001,\"saleId\":5001,\"items\":[{\"sku\":1,\"qty\":2,\"unitPriceCents\":1250}],\"discountPct\":10,\"taxPct\":8,\"payment\":\"cash\",\"role\":\"cashier\"}",
    "# 2. Mobile retry storm duplicates eventId=1001 (idempotent ACK, zero mutation)",
    "{\"kind\":\"completeSale\",\"deviceId\":1,\"seq\":0,\"eventId\":1001,\"saleId\":5001,\"items\":[{\"sku\":1,\"qty\":2,\"unitPriceCents\":1250}],\"discountPct\":10,\"taxPct\":8,\"payment\":\"cash\",\"role\":\"cashier\"}",
    "# 3. Disconnected Terminal #2 oversells 25x SKU#1 (negative stock + oversellAudit)",
    "{\"kind\":\"completeSale\",\"deviceId\":2,\"seq\":0,\"eventId\":2001,\"saleId\":6001,\"items\":[{\"sku\":1,\"qty\":25,\"unitPriceCents\":1250}],\"discountPct\":0,\"taxPct\":8,\"payment\":\"card\",\"role\":\"cashier\"}",
    "# 4. Cashier attempts refund on #5001 (blocked by verified role guard)",
    "{\"kind\":\"refundSale\",\"deviceId\":1,\"seq\":1,\"eventId\":1002,\"saleId\":5001,\"role\":\"cashier\"}",
    "# 5. Manager executes at-most-once refund on #5001 (restores stock + ledger)",
    "{\"kind\":\"refundSale\",\"deviceId\":1,\"seq\":2,\"eventId\":1003,\"saleId\":5001,\"role\":\"manager\"}"
  ]
  theorems := [
    kernelTheorem% Examples.OfflinePosSync.pos_signed_inventory_conservation
      "Signed Inventory Conservation Across Offline Partitions",
    kernelTheorem% Examples.OfflinePosSync.pos_ledger_conservation
      "Double-Entry Cash / Card / Credit Ledger Conservation",
    kernelTheorem% Examples.OfflinePosSync.pos_idempotent_sync_noop
      "Idempotent Offline Sync (Duplicate Retry No-Op)",
    kernelTheorem% Examples.OfflinePosSync.pos_single_refund_per_sale
      "At-Most-Once Refund per Sale",
    kernelTheorem% Examples.OfflinePosSync.pos_role_guard_cashier
      "Role Guard Blocking Cashier Refunds and >15% Discounts",
    kernelTheorem% Examples.OfflinePosSync.pos_causal_and_rebase
      "Per-Device Causal Ordering & Client Rebase Convergence"
  ]
  sync := some offlinePosSyncManifest
}

/-! ### Nested JSON Decoder & LivePipeline Runtime Adapter -/

private def parseRole (s : String) : Role :=
  if s == "manager" then .manager else .cashier

private def parsePayment (s : String) : PaymentMethod :=
  if s == "card" then .card
  else if s == "credit" then .credit
  else .cash

private def parseLineItem (j : JsonVal) : Except String LineItem := do
  let sku ← j.getNat "sku"
  let qty ← j.getNat "qty"
  let price ← j.getNat "unitPriceCents"
  .ok { sku := sku, qty := qty, unitPriceCents := price }

private def parseLineItems : List JsonVal → Except String (List LineItem)
  | [] => .ok []
  | j :: rest => do
    let it ← parseLineItem j
    let more ← parseLineItems rest
    .ok (it :: more)

private def parsePosEventJson (inputJson : String) : Except String PosEvent := do
  let root ← parseJson inputJson
  let kind := root.getStrD "kind" "completeSale"
  let deviceId := root.getNatD "deviceId" 1
  let seq := root.getNatD "seq" 0
  let eventId := root.getNatD "eventId" 1
  let action ←
    if kind == "completeSale" then do
      let saleId := root.getNatD "saleId" eventId
      let itemsRaw := (root.getField? "items" >>= JsonVal.asArr?).getD []
      let items ← parseLineItems itemsRaw
      let disc := root.getNatD "discountPct" 0
      let tax := root.getNatD "taxPct" 0
      let pay := parsePayment (root.getStrD "payment" "cash")
      let role := parseRole (root.getStrD "role" "cashier")
      .ok (.completeSale saleId items disc tax pay role)
    else if kind == "refundSale" then do
      let saleId := root.getNatD "saleId" 0
      let role := parseRole (root.getStrD "role" "cashier")
      .ok (.refundSale saleId role)
    else if kind == "restock" then do
      let sku := root.getNatD "sku" 1
      let qty := root.getNatD "qty" 10
      .ok (.restock sku qty)
    else
      .error s!"Unknown POS command kind `{kind}`"
  .ok { deviceId := deviceId, seq := seq, eventId := eventId, payload := action }

private def renderPosOut (s : PosState) (eid : Nat) (isDup : Bool) (o : PosServerOut) : List RoutedOutput :=
  let stateSummary := [
    ("eventId", jsonNat eid),
    ("duplicate", jsonBool isDup),
    ("cashTotal", jsonInt s.cashTotal),
    ("cardTotal", jsonInt s.cardTotal),
    ("creditTotal", jsonInt s.creditTotal),
    ("netSalesCents", jsonInt s.netSalesCents),
    ("sku1Stock", jsonInt (s.stock 1)),
    ("sku2Stock", jsonInt (s.stock 2)),
    ("oversellCount", jsonNat s.oversellCount)
  ]
  match o with
  | .saleRecorded sid total oversell =>
    let ack : RoutedOutput := {
      port := "syncAck"
      payload := jsonObj ([
        ("event", jsonStr "saleRecorded"),
        ("saleId", jsonNat sid),
        ("totalCents", jsonNat total),
        ("oversellVariance", jsonBool oversell)
      ] ++ stateSummary)
      highlightNodes := ["pos-in", "pos-idem", "pos-core", "pos-ack"]
      highlightEdges := ["pe-1", "pe-2", "pe-4"]
    }
    if oversell && !isDup then
      let audit : RoutedOutput := {
        port := "oversellAudit"
        payload := jsonObj ([
          ("event", jsonStr "oversellVariance"),
          ("saleId", jsonNat sid)
        ] ++ stateSummary)
        highlightNodes := ["pos-core", "pos-ov"]
        highlightEdges := ["pe-5"]
      }
      [ack, audit]
    else
      [ack]
  | .refundRecorded sid amt =>
    [{
      port := "syncAck"
      payload := jsonObj ([
        ("event", jsonStr "refundRecorded"),
        ("saleId", jsonNat sid),
        ("amountCents", jsonNat amt)
      ] ++ stateSummary)
      highlightNodes := ["pos-in", "pos-idem", "pos-core", "pos-ack"]
      highlightEdges := ["pe-1", "pe-2", "pe-4"]
    }]
  | .restocked sku qty =>
    [{
      port := "syncAck"
      payload := jsonObj ([
        ("event", jsonStr "restocked"),
        ("sku", jsonNat sku),
        ("qty", jsonNat qty),
        ("skuStock", jsonInt (s.stock sku))
      ] ++ stateSummary)
      highlightNodes := ["pos-in", "pos-idem", "pos-core", "pos-ack"]
      highlightEdges := ["pe-1", "pe-2", "pe-4"]
    }]
  | .rejected reason =>
    [{
      port := "rejected"
      payload := jsonObj ([
        ("event", jsonStr "rejected"),
        ("reason", jsonStr reason)
      ] ++ stateSummary)
      highlightNodes := ["pos-in", "pos-idem", "pos-core", "pos-rej"]
      highlightEdges := ["pe-1", "pe-2", "pe-6"]
    }]

private def renderReceiverOuts (s : PosState) : List (ReceiverOut Nat PosServerOut) → List RoutedOutput
  | [] => []
  | r :: rest =>
    let cur := match r with
      | .fresh eid outs =>
        (outs.map (renderPosOut s eid false)).flatten
      | .duplicate eid cached =>
        let rendered := (cached.map (renderPosOut s eid true)).flatten
        if rendered.isEmpty then
          [{
            port := "syncAck"
            payload := jsonObj [("event", jsonStr "duplicateAck"), ("eventId", jsonNat eid), ("duplicate", "true")]
            highlightNodes := ["pos-in", "pos-idem", "pos-ack"]
            highlightEdges := ["pe-1", "pe-3"]
          }]
        else rendered
      | .buffered eid seq =>
        [{
          port := "rejected"
          payload := jsonObj [("event", jsonStr "bufferedOutOfOrder"), ("eventId", jsonNat eid), ("seq", jsonNat seq)]
          highlightNodes := ["pos-in", "pos-idem", "pos-rej"]
          highlightEdges := ["pe-1", "pe-6"]
        }]
      | .stale eid seq =>
        [{
          port := "rejected"
          payload := jsonObj [("event", jsonStr "staleSeq"), ("eventId", jsonNat eid), ("seq", jsonNat seq)]
          highlightNodes := ["pos-in", "pos-idem", "pos-rej"]
          highlightEdges := ["pe-1", "pe-6"]
        }]
    cur ++ renderReceiverOuts s rest

def spawnOfflinePos : Unit → LivePipeline := fun () => {
  S        := posServer.State
  state    := posServer.init
  stepJson := fun s inputJson => do
    let env ← parsePosEventJson inputJson
    let (s', routs) := posServer.step s env
    .ok (s', renderReceiverOuts s'.inner routs)
  deliver  := fun s _ => (s, [])
  drain    := fun s => (s, [])
  inflight := fun s => s.pending.length
  weightOf := fun s sku =>
    let v := s.inner.stock sku
    if v ≥ 0 then v.toNat else 0
}

def offlinePosRegistration : PipelineRegistration := {
  manifest := offlinePosManifest
  spawn    := spawnOfflinePos
}

end Examples.OfflinePosSync
