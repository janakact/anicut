import Integration.Examples.OrderGateway.Spec
import Integration.Patterns.Translator
import Integration.Patterns.Filter
import Integration.Patterns.Router
import Integration.Patterns.Aggregator
import Integration.Patterns.ScatterGather

/-!
# Order & Payment Integration Gateway — Implementation (`Pipeline.lean`)

**AGENT-EDITABLE IMPLEMENTATION.** Composes five verified EIP patterns into an
asynchronous enterprise gateway:
```text
                         ┌── Invalid ──────────────────────────────► InvalidOrder (DLQ)
                         │
OrderRequest ─► Filter ──┼── HighRisk / Sanctioned / InternalTest ─► ComplianceReview
                         │
                         └── Valid + Standard ─► Scatter-Gather ──► Redactor ─► ClientReceipt
                                                  ├─ PaymentSvc  (with bankSecretToken)
                                                  └─ InventorySvc (with warehouseInternalBin)
```
-/

namespace Integration.Examples.OrderGateway

open Integration.Core
open Integration.Components
open Integration.Patterns

/-! ### Pure Business Rules & Backend Service Models -/

def isValidOrder (o : OrderRequest) : Bool :=
  decide (0 < o.amountCents)

def isStandardRisk (o : OrderRequest) : Bool :=
  decide (o.risk = .standard)

def paymentService (o : OrderRequest) : PaymentInternalResp :=
  { order := o
    approved := decide (o.amountCents ≤ 500000)
    bankSecretToken := s!"BANK_SECRET_TOKEN_{o.orderId}" }

def inventoryService (o : OrderRequest) : InventoryInternalResp :=
  { order := o
    reserved := decide (o.item != "OUT_OF_STOCK")
    warehouseInternalBin := s!"INTERNAL_BIN_{o.item}" }

/-- Redact aggregated internal service replies into a client-safe `ClientReceipt`. -/
def redactAggOutput : AggregatorOutput Nat ServiceReply → GatewayOutput
  | .lateDuplicate env => .duplicateAudit env.corrId
  | .completed k items =>
    let firstOrder := match items with
      | e :: _ => replyOrder e.payload
      | [] => { orderId := k, customerId := "", item := "", amountCents := 0, risk := .internalTest }
    let payOk := items.any (fun e => match e.payload with | .inl p => p.approved | .inr _ => false)
    let invOk := items.any (fun e => match e.payload with | .inr i => i.reserved | .inl _ => false)
    .clientReceipt {
      orderId := k
      customerId := firstOrder.customerId
      item := firstOrder.item
      amountCents := firstOrder.amountCents
      paymentOk := payOk
      inventoryOk := invOk
      confirmedServices := items.length
    }

/-! ### Composed Gateway Assembly (Pure Composition of EIP Patterns) -/

/--
Ingress pipeline:
1. `messageFilter isValidOrder` separates invalid orders (amount = 0) to Dead-Letter.
2. `contentBasedRouter` diverts `highRisk` / `sanctioned` / `internalTest` orders to Compliance,
   letting only valid `.standard` orders proceed to automated fulfillment.
-/
def ingressPipeline :
    Machine OrderRequest ((OrderRequest ⊕ OrderRequest) ⊕ Envelope Nat OrderRequest) :=
  Machine.seq (messageFilter isValidOrder)
    (contentBasedRouter (fun outcome =>
      match outcome with
      | FilterOutcome.discarded o => Sum.inl (Sum.inl o)
      | FilterOutcome.accepted o =>
        if isStandardRisk o then Sum.inr (Envelope.mk o.orderId o)
        else Sum.inl (Sum.inr o)))

/-- Asynchronous Scatter-Gather over PaymentService and InventoryService. -/
def fulfillmentSG :
    Machine (SGInput Nat OrderRequest) (SGOutput Nat PaymentInternalResp InventoryInternalResp) :=
  scatterGather (K := Nat) paymentService inventoryService

def gatewayIngress :
    Machine GatewayInput ((OrderRequest ⊕ OrderRequest) ⊕ SGInput Nat OrderRequest) :=
  (ingressPipeline ⊕ₘ Machine.id Nat).dimap id (fun x =>
    match x with
    | .inl (.inl bypass) => .inl bypass
    | .inl (.inr env) => .inr (.inl env)
    | .inr idx => .inr (.inr idx))

def gatewayProcessing :
    Machine ((OrderRequest ⊕ OrderRequest) ⊕ SGInput Nat OrderRequest)
            ((OrderRequest ⊕ OrderRequest) ⊕ GatewayOutput) :=
  Machine.id (OrderRequest ⊕ OrderRequest) ⊕ₘ
    (fulfillmentSG >>> messageTranslator redactAggOutput)

def mergeGatewayPorts : (OrderRequest ⊕ OrderRequest) ⊕ GatewayOutput → GatewayOutput
  | .inl (.inl inv) => .invalidOrder inv
  | .inl (.inr comp) => .complianceReview comp
  | .inr out => out

/--
Full Order & Payment Gateway built purely via `>>>`, `⊕ₘ`, and `dimap`
from `messageFilter`, `contentBasedRouter`, `scatterGather`, and `messageTranslator`.
-/
def orderGateway : Machine GatewayInput GatewayOutput :=
  gatewayIngress >>> gatewayProcessing >>> messageTranslator mergeGatewayPorts

/-- State weight for conservation: delegates directly to `fulfillmentSG`'s state weight. -/
def gatewayStateWeight (target : Nat) (s : orderGateway.State) : Nat :=
  sgStateKeyWeight paymentService inventoryService target s.2.1.2.1

end Integration.Examples.OrderGateway
