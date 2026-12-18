import Integration.Examples.OrderGateway

/-!
# C FFI Boundary for the Verified Order & Payment Gateway

Exports the formally verified `orderGateway` state machine over a narrow C ABI
so a Rust runtime can initialize, submit orders, drive asynchronous delivery
steps, inspect in-flight counts, and query conservation state weights without
duplicating any integration or routing logic in Rust.
-/

namespace Integration.FFI

open Integration.Core
open Integration.Examples.OrderGateway

private def escapeJsonString (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ => acc.push c) ""

private def riskToString : RiskTier → String
  | .standard => "standard"
  | .highRisk => "highRisk"
  | .sanctioned => "sanctioned"
  | .internalTest => "internalTest"

private def riskFromCode (code : UInt8) : RiskTier :=
  match code.toNat with
  | 0 => .standard
  | 1 => .highRisk
  | 2 => .sanctioned
  | _ => .internalTest

private def gatewayOutputToJson : GatewayOutput → String
  | .clientReceipt r =>
      "{\"kind\":\"clientReceipt\"" ++
      s!",\"orderId\":{r.orderId}" ++
      s!",\"customerId\":\"{escapeJsonString r.customerId}\"" ++
      s!",\"item\":\"{escapeJsonString r.item}\"" ++
      s!",\"amountCents\":{r.amountCents}" ++
      s!",\"paymentOk\":{r.paymentOk}" ++
      s!",\"inventoryOk\":{r.inventoryOk}" ++
      s!",\"confirmedServices\":{r.confirmedServices}" ++ "}"
  | .complianceReview o =>
      "{\"kind\":\"complianceReview\"" ++
      s!",\"orderId\":{o.orderId}" ++
      s!",\"customerId\":\"{escapeJsonString o.customerId}\"" ++
      s!",\"item\":\"{escapeJsonString o.item}\"" ++
      s!",\"amountCents\":{o.amountCents}" ++
      s!",\"risk\":\"{riskToString o.risk}\"" ++ "}"
  | .invalidOrder o =>
      "{\"kind\":\"invalidOrder\"" ++
      s!",\"orderId\":{o.orderId}" ++
      s!",\"customerId\":\"{escapeJsonString o.customerId}\"" ++
      s!",\"item\":\"{escapeJsonString o.item}\"" ++
      s!",\"amountCents\":{o.amountCents}" ++
      s!",\"risk\":\"{riskToString o.risk}\"" ++ "}"
  | .duplicateAudit orderId =>
      "{\"kind\":\"duplicateAudit\"" ++
      s!",\"orderId\":{orderId}" ++ "}"

private def outputsToNdjson (outs : List GatewayOutput) : String :=
  String.intercalate "\n" (outs.map gatewayOutputToJson)

/-- Create the initial state of the formally verified `orderGateway`. -/
@[export lean_gateway_init]
def gatewayInit (_ : Unit) : orderGateway.State :=
  orderGateway.init

/-- Submit an `OrderRequest` into `orderGateway`, returning `(nextState, ndjsonOutputs)`. -/
@[export lean_gateway_submit_order]
def gatewaySubmitOrder (s : orderGateway.State) (orderId : UInt64) (customerId : String)
    (item : String) (amountCents : UInt64) (riskCode : UInt8) : orderGateway.State × String :=
  let req : OrderRequest := {
    orderId := orderId.toNat
    customerId := customerId
    item := item
    amountCents := amountCents.toNat
    risk := riskFromCode riskCode
  }
  let (s', outs) := orderGateway.step s (Sum.inl req)
  (s', outputsToNdjson outs)

/-- Drive one asynchronous delivery step at buffer index `idx`, returning `(nextState, ndjsonOutputs)`. -/
@[export lean_gateway_deliver]
def gatewayDeliver (s : orderGateway.State) (idx : UInt64) : orderGateway.State × String :=
  let (s', outs) := orderGateway.step s (Sum.inr idx.toNat)
  (s', outputsToNdjson outs)

/-- Return the number of in-flight messages currently queued inside `scatterGather`. -/
@[export lean_gateway_inflight_count]
def gatewayInFlightCount (s : orderGateway.State) : UInt64 :=
  s.2.1.2.1.2.length.toUInt64

/-- Return the formal conservation state weight for `targetOrderId`. -/
@[export lean_gateway_state_weight]
def gatewayStateWeightFFI (s : orderGateway.State) (targetOrderId : UInt64) : UInt64 :=
  (gatewayStateWeight targetOrderId.toNat s).toUInt64

end Integration.FFI
