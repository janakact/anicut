import Integration

/-!
# Executable Demonstration of Composed Enterprise Integration Patterns

Demonstrates all six formally verified EIP patterns running through the exact same
generic `Machine.trace` simulator:
1. Message Translator
2. Message Filter (lossless explicit discard)
3. Content-Based Router
4. Envelope Splitter
5. Aggregator (with duplicate handling)
6. Composed Scatter-Gather (normal order, interleaved/reordered replies, and conservation checks)
-/

open Integration.Core
open Integration.Components
open Integration.Patterns

def quoteServiceA (item : String) : String := s!"VendorA:{item}=$100"
def quoteServiceB (item : String) : String := s!"VendorB:{item}=$95"

def main : IO Unit := do
  IO.println "=== 1. Message Translator ==="
  let translator := envelopeTranslator (K := Nat) (fun s : String => s.toUpper)
  let tOut := (translator.trace [⟨1, "order-alpha"⟩, ⟨2, "order-beta"⟩]).2
  IO.println s!"Translated: {repr tOut}"

  IO.println "\n=== 2. Message Filter (Lossless) ==="
  let filt := messageFilter (fun n : Nat => n ≥ 10)
  let fOut := (filt.trace [5, 12, 3, 25]).2
  IO.println s!"Filtered: {repr fOut}"

  IO.println "\n=== 3. Content-Based Router ==="
  let router := contentBasedRouter (fun n : Nat =>
    if n % 2 == 0 then Sum.inl s!"even:{n}" else Sum.inr s!"odd:{n}")
  let rOut := (router.trace [1, 2, 3, 4]).2
  IO.println s!"Routed: {repr rOut}"

  IO.println "\n=== 4. Envelope Splitter ==="
  let split := envelopeSplitter (K := Nat) (fun items : List String => items)
  let sOut := (split.trace [⟨10, ["cpu", "ram", "ssd"]⟩]).2
  IO.println s!"Split fragments: {repr sOut}"

  IO.println "\n=== 5. Aggregator (Interleaved + Duplicate Reply) ==="
  let agg := aggregator Nat String 2
  let aggTrace : List (Envelope Nat String) :=
    [ ⟨1, "r1-A"⟩, ⟨2, "r2-B"⟩, ⟨1, "r1-B"⟩, ⟨1, "r1-DUPLICATE"⟩, ⟨2, "r2-A"⟩ ]
  let (aggState, aggOut) := agg.trace aggTrace
  IO.println s!"Aggregator outputs: {repr aggOut}"
  IO.println s!"Aggregator remaining pending buckets: {aggState.pending.length}"

  IO.println "\n=== 6a. Composed Scatter-Gather (Normal FIFO Schedule) ==="
  let sg := scatterGather (K := Nat) quoteServiceA quoteServiceB
  let req1 : Envelope Nat String := ⟨1, "laptop"⟩
  let req2 : Envelope Nat String := ⟨2, "monitor"⟩
  let fifoTrace : List (SGInput Nat String) :=
    [ .inl req1, .inl req2,
      .inr 0, .inr 0, .inr 0, .inr 0,
      .inr 0, .inr 0, .inr 0, .inr 0 ]
  let (stFifo, outFifo) := sg.trace fifoTrace
  IO.println s!"FIFO outputs: {repr outFifo}"
  IO.println s!"FIFO remaining in-flight buffer: {stFifo.2.length}"

  IO.println "\n=== 6b. Composed Scatter-Gather (Reordered / Interleaved Schedule) ==="
  -- Submit req1 and req2 concurrently: buffer has [A1, B1, A2, B2].
  -- Deliver B2 (idx 3), then A1 (idx 0), then B1 (idx 0), then A2 (idx 0),
  -- then deliver replies in reverse order so req2 completes before req1!
  let interleavedTrace : List (SGInput Nat String) :=
    [ .inl req1, .inl req2,
      .inr 3, -- B2 runs -> buffer: [A1, B1, A2, respB2]
      .inr 2, -- A2 runs -> buffer: [A1, B1, respB2, respA2]
      .inr 3, -- respA2 to aggregator
      .inr 2, -- respB2 to aggregator -> req2 completes FIRST!
      .inr 1, -- B1 runs -> buffer: [A1, respB1]
      .inr 0, -- A1 runs -> buffer: [respB1, respA1]
      .inr 1, -- respA1 to aggregator
      .inr 0  -- respB1 to aggregator -> req1 completes SECOND!
    ]
  let (stInt, outInt) := sg.trace interleavedTrace
  IO.println s!"Interleaved outputs: {repr outInt}"
  IO.println s!"Interleaved remaining in-flight buffer: {stInt.2.length}"
  IO.println s!"Completed keys (Nodup verified): {repr (completedKeys outInt)}"

  IO.println "\n=== 6c. Conservation Check (Partial / Unfinished Trace) ==="
  -- Only deliver 2 messages so req1 and req2 are partially in-flight / pending
  let partialTrace : List (SGInput Nat String) :=
    [ .inl req1, .inl req2, .inr 0, .inr 2 ]
  let (stPart, outPart) := sg.trace partialTrace
  let inW1 := listWeight (sgInputKeyWeight 1) partialTrace
  let stW1 := sgStateKeyWeight quoteServiceA quoteServiceB 1 stPart
  let outW1 := listWeight (sgOutputKeyWeight 1) outPart
  IO.println s!"Key 1 accounting: inputWeight={inW1}, stateWeight={stW1}, outputWeight={outW1} (conserved: {inW1 == stW1 + outW1})"

  IO.println "\n=== 7. Practical Example: Order & Payment Gateway ==="
  let openGate := Integration.Examples.OrderGateway.orderGateway
  let o1 : Integration.Examples.OrderGateway.OrderRequest :=
    { orderId := 101, customerId := "alice", item := "laptop", amountCents := 120000, risk := .standard }
  let o2 : Integration.Examples.OrderGateway.OrderRequest :=
    { orderId := 102, customerId := "mallory", item := "gold-bar", amountCents := 900000, risk := .sanctioned }
  let o3 : Integration.Examples.OrderGateway.OrderRequest :=
    { orderId := 103, customerId := "qa-bot", item := "probe", amountCents := 100, risk := .internalTest }
  let o4 : Integration.Examples.OrderGateway.OrderRequest :=
    { orderId := 104, customerId := "bob", item := "zero-price-bug", amountCents := 0, risk := .standard }
  let o5 : Integration.Examples.OrderGateway.OrderRequest :=
    { orderId := 105, customerId := "carol", item := "keyboard", amountCents := 15000, risk := .standard }
  let gwTrace : List Integration.Examples.OrderGateway.GatewayInput :=
    [ .inl o1, .inl o2, .inl o3, .inl o4, .inl o5,
      -- Interleave delivery so order 105 finishes before order 101:
      .inr 3, .inr 2, .inr 3, .inr 2,
      .inr 1, .inr 0, .inr 1, .inr 0 ]
  let (_, gwOuts) := openGate.trace gwTrace
  IO.println s!"Gateway outputs:"
  for out in gwOuts do
    IO.println s!"  - {repr out}"
  IO.println s!"Client receipt orderIds (only valid standard orders, Nodup): {repr (Integration.Examples.OrderGateway.clientReceiptIds gwOuts)}"
