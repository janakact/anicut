import Integration.Core.Machine
import Integration.Core.Properties
import Integration.Components.Envelope

/-!
# Order & Payment Integration Gateway — Frozen Specification (`Spec.lean`)

**HUMAN-OWNED CONTRACT.** AI agents must NOT edit this file without explicit human approval.
Any implementation in `Pipeline.lean` and proofs in `Proofs.lean` must satisfy every theorem
declared in `VerifiedOrderGateway` with zero `sorry` and zero custom axioms.
-/

namespace Integration.Examples.OrderGateway

open Integration.Core
open Integration.Components

/-! ### Domain Types -/

/-- Risk & sensitivity classification of an incoming order. -/
inductive RiskTier where
  | standard
  | highRisk
  | sanctioned
  | internalTest
  deriving DecidableEq, Repr

/-- Incoming order submitted to the enterprise gateway. -/
structure OrderRequest where
  orderId : Nat
  customerId : String
  item : String
  amountCents : Nat
  risk : RiskTier
  deriving DecidableEq, Repr

/-- Internal response from Payment Service (contains sensitive `bankSecretToken`). -/
structure PaymentInternalResp where
  order : OrderRequest
  approved : Bool
  bankSecretToken : String
  deriving DecidableEq, Repr

/-- Internal response from Inventory Service (contains sensitive `warehouseInternalBin`). -/
structure InventoryInternalResp where
  order : OrderRequest
  reserved : Bool
  warehouseInternalBin : String
  deriving DecidableEq, Repr

/--
Client-safe redacted receipt.
Structurally omits internal backend fields (`bankSecretToken`, `warehouseInternalBin`).
-/
structure ClientReceipt where
  orderId : Nat
  customerId : String
  item : String
  amountCents : Nat
  paymentOk : Bool
  inventoryOk : Bool
  confirmedServices : Nat
  deriving DecidableEq, Repr

/-- Tagged output ports of the Order & Payment Gateway. -/
inductive GatewayOutput where
  | clientReceipt (receipt : ClientReceipt)
  | complianceReview (order : OrderRequest)
  | invalidOrder (order : OrderRequest)
  | duplicateAudit (orderId : Nat)
  deriving DecidableEq, Repr

/-- Inputs driving the gateway: either a new `OrderRequest` or a network delivery step `Nat`. -/
abbrev GatewayInput := OrderRequest ⊕ Nat

abbrev ServiceReply := PaymentInternalResp ⊕ InventoryInternalResp

/-- Extract the originating `OrderRequest` from either backend service reply. -/
def replyOrder : ServiceReply → OrderRequest
  | .inl p => p.order
  | .inr i => i.order

/-! ### Canonical Observable Extractors & Accounting Weights -/

/-- Extract the `orderId` of every `ClientReceipt` emitted in an output trace. -/
def clientReceiptIds : List GatewayOutput → List Nat
  | [] => []
  | .clientReceipt r :: rest => r.orderId :: clientReceiptIds rest
  | .complianceReview _ :: rest => clientReceiptIds rest
  | .invalidOrder _ :: rest => clientReceiptIds rest
  | .duplicateAudit _ :: rest => clientReceiptIds rest

/-- Input weight for conservation: each submitted order with `orderId == target` has weight 2. -/
def gatewayInputWeight (target : Nat) : GatewayInput → Nat
  | .inl o => 2 * keyIndicator target o.orderId
  | .inr _ => 0

/-- Output weight for conservation: accounts for every output port. -/
def gatewayOutputWeight (target : Nat) : GatewayOutput → Nat
  | .clientReceipt r => if r.orderId == target then r.confirmedServices else 0
  | .complianceReview o => 2 * keyIndicator target o.orderId
  | .invalidOrder o => 2 * keyIndicator target o.orderId
  | .duplicateAudit k => keyIndicator target k

/-! ### Frozen Verification Contract -/

/--
Specification contract that any implementation of the Order & Payment Gateway must prove
across ALL concurrent orders and ALL asynchronous delivery/reordering schedules.
-/
structure VerifiedOrderGateway where
  /-- The executable Order & Payment Gateway state machine. -/
  gateway : Machine GatewayInput GatewayOutput

  /-- State weight function counting in-flight/pending items for a target `orderId`. -/
  stateWeight : Nat → gateway.State → Nat

  /--
  **Theorem 1 (Non-Leakage to Client):**
  Every `ClientReceipt` emitted on the client channel must originate from a submitted order
  with `0 < amountCents` and `risk = .standard`.
  -/
  client_only_valid_standard :
    ∀ (inputs : List GatewayInput) (r : ClientReceipt),
      GatewayOutput.clientReceipt r ∈ (gateway.trace inputs).2 →
      ∃ o : OrderRequest,
        Sum.inl o ∈ inputs ∧ o.orderId = r.orderId ∧ 0 < o.amountCents ∧ o.risk = .standard

  /--
  **Theorem 2 (Restricted Orders Never Reach Client):**
  `highRisk`, `sanctioned`, `internalTest`, and zero-amount orders can NEVER produce a
  `ClientReceipt` under any asynchronous delivery schedule.
  -/
  restricted_never_to_client :
    ∀ (inputs : List GatewayInput) (targetId : Nat),
      (∀ o, Sum.inl o ∈ inputs → o.orderId = targetId →
        o.amountCents = 0 ∨ o.risk ≠ .standard) →
      ∀ r, GatewayOutput.clientReceipt r ∈ (gateway.trace inputs).2 → r.orderId ≠ targetId

  /--
  **Theorem 3 (Mandatory Escalation to Compliance):**
  Every valid non-standard order is guaranteed to be routed to `complianceReview`.
  -/
  restricted_routed_to_compliance :
    ∀ (inputs : List GatewayInput) (o : OrderRequest),
      Sum.inl o ∈ inputs → 0 < o.amountCents → o.risk ≠ .standard →
      GatewayOutput.complianceReview o ∈ (gateway.trace inputs).2

  /--
  **Theorem 4 (At-Most-Once Fulfillment / No Duplicate Client Receipts):**
  Across ANY trace of concurrent orders and arbitrary delivery interleavings,
  no `orderId` can ever receive more than one `ClientReceipt`.
  -/
  no_double_receipt :
    ∀ (inputs : List GatewayInput),
      (clientReceiptIds (gateway.trace inputs).2).Nodup

  /--
  **Theorem 5 (Zero Order Loss / Strict Accounting Conservation):**
  For ANY target `orderId` and ANY trace:
  `2 * (# submitted orders for target) = inFlightAndPending(target) + accountedOutputs(target)`.
  -/
  conserves_order :
    ∀ (target : Nat) (inputs : List GatewayInput),
      listWeight (gatewayInputWeight target) inputs =
        stateWeight target (gateway.trace inputs).1 +
        listWeight (gatewayOutputWeight target) (gateway.trace inputs).2

end Integration.Examples.OrderGateway
