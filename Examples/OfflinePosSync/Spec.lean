import Anicut.Core.Machine
import Anicut.Core.Properties
import Anicut.Patterns.IdempotentReceiver
import Anicut.Distributed.Reconcile

/-!
# Offline-First Retail POS + Digital Ledger — Specification Contract (`Spec.lean`)

**HUMAN-OWNED CONTRACT.** Once reviewed and locked, AI agents must NOT weaken these theorems.
Any implementation in `Pipeline.lean` and proofs in `Proofs.lean` must discharge every field
of `VerifiedOfflinePos` with zero `sorry` and only standard Lean axioms.

Covers 6 real-world distributed retail POS guarantees:
1. Exact integer cart, discount, and tax math (shared pure kernel: client = server)
2. Signed `Int` inventory conservation across offline partitions (including oversell variance!)
3. Double-entry cash / card / credit ledger conservation across sales and refunds
4. Idempotent offline batch sync (duplicate retry storms never double-charge or mutate state)
5. At-most-once refund per `saleId`
6. Role/PIN guard blocking cashiers from voids/refunds and >15% discounts
7. Per-device causal ordering & client rebase convergence
-/

namespace Examples.OfflinePosSync

open Anicut.Core
open Anicut.Patterns
open Anicut.Distributed

/-! ### Domain Types -/

inductive Role where
  | cashier
  | manager
  deriving Repr, DecidableEq

inductive PaymentMethod where
  | cash
  | card
  | credit
  deriving Repr, DecidableEq

structure LineItem where
  sku            : Nat
  qty            : Nat
  unitPriceCents : Nat
  deriving Repr, DecidableEq

/-- Domain commands created offline on a POS terminal and synced in causal batches. -/
inductive PosAction where
  | completeSale (saleId : Nat) (items : List LineItem) (discountPct : Nat)
                 (taxPct : Nat) (payment : PaymentMethod) (role : Role)
  | refundSale   (saleId : Nat) (role : Role)
  | restock      (sku : Nat) (qty : Nat)
  deriving Repr, DecidableEq

/-- Wire envelope sent from mobile/web POS terminals over unreliable networks. -/
abbrev PosEvent := EventEnvelope Nat Nat PosAction

/-- Authoritative outputs emitted by the POS server machine. -/
inductive PosServerOut where
  | saleRecorded   (saleId : Nat) (totalCents : Nat) (oversellVariance : Bool)
  | refundRecorded (saleId : Nat) (amountCents : Nat)
  | restocked      (sku : Nat) (qty : Nat)
  | rejected       (reason : String)
  deriving Repr, DecidableEq

/-! ### Shared Pure Pricing & Authorization Kernel (Identical on Client and Server) -/

def lineSubtotal (item : LineItem) : Nat :=
  item.qty * item.unitPriceCents

def cartSubtotal (items : List LineItem) : Nat :=
  items.foldl (fun acc it => acc + lineSubtotal it) 0

def discountCents (subtotal discountPct : Nat) : Nat :=
  let clampedPct := if discountPct > 100 then 100 else discountPct
  (subtotal * clampedPct) / 100

def taxCents (taxable taxPct : Nat) : Nat :=
  (taxable * taxPct) / 100

def grandTotalCents (items : List LineItem) (discountPct taxPct : Nat) : Nat :=
  let sub := cartSubtotal items
  let disc := discountCents sub discountPct
  let net := sub - disc
  net + taxCents net taxPct

/-- Maximum discount percentage allowed for a `.cashier` without manager approval. -/
def maxCashierDiscountPct : Nat := 15

def canAuthorizeDiscount (role : Role) (discountPct : Nat) : Bool :=
  match role with
  | .manager => discountPct ≤ 100
  | .cashier => discountPct ≤ maxCashierDiscountPct

def canAuthorizeRefund (role : Role) : Bool :=
  match role with
  | .manager => true
  | .cashier => false

/-! ### Authoritative Server Accounting Projection -/

/-- Observable accounting snapshot extracted from any server state for formal invariants. -/
structure PosSnapshot where
  stock          : Nat → Int    -- current authoritative stock per SKU (may go < 0 on offline oversell!)
  soldNet        : Nat → Int    -- cumulative net sold units per SKU (sales - refunds)
  restockedTotal : Nat → Int    -- cumulative restocked units per SKU
  cashTotal      : Int          -- net cash collected (cents)
  cardTotal      : Int          -- net card collected (cents)
  creditTotal    : Int          -- net store credit collected (cents)
  netSalesCents  : Int          -- cumulative net revenue (sales - refunds, cents)
  refundedIds    : List Nat     -- list of refunded `saleId`s (for at-most-once refund)

/-- Extract `saleId` of every `refundRecorded` emitted across an output trace. -/
def refundedOutIds : List (ReceiverOut Nat PosServerOut) → List Nat
  | [] => []
  | r :: rest =>
    let ids := (freshOutputs r).filterMap fun
      | .refundRecorded sid _ => some sid
      | _ => none
    ids ++ refundedOutIds rest

/-! ### Frozen Verification Contract -/

structure VerifiedOfflinePos where
  /-- Core inner POS server machine (wrapped by `idempotentCausalReceiver` for network sync). -/
  innerServer : Machine PosAction PosServerOut

  /-- Observable accounting snapshot of the inner server state. -/
  snapshot : innerServer.State → PosSnapshot

  /-- Initial authoritative stock per SKU. -/
  initialStock : Nat → Int

  /-- Client-server rebase contract for offline speculative terminals. -/
  reconcile : Reconcilable innerServer.State (Nat → Int) (Nat × Int)

  /-- Law 1 (Pricing Soundness): `grandTotalCents` never exceeds untaxed subtotal + tax on full subtotal. -/
  pricing_bounded :
    ∀ (items : List LineItem) (disc tax : Nat),
      grandTotalCents items disc tax ≤ cartSubtotal items + taxCents (cartSubtotal items) tax

  /-- Law 2 (Signed Inventory Conservation):
      Across ANY sequence of offline sales, oversells, refunds, restocks, duplicates, and out-of-order
      deliveries, for EVERY SKU `k`:
      `stock k + soldNet k = initialStock k + restockedTotal k`. -/
  signed_inventory_conservation :
    ∀ (events : List PosEvent) (k : Nat),
      let snap := snapshot ((idempotentCausalReceiver (DeviceId := Nat) (EventId := Nat) innerServer).trace events).1.inner
      snap.stock k + snap.soldNet k = initialStock k + snap.restockedTotal k

  /-- Law 3 (Double-Entry Payment Ledger Conservation):
      Across ANY trace of sales, refunds, duplicates, and reorderings,
      `cashTotal + cardTotal + creditTotal = netSalesCents`. -/
  ledger_conservation :
    ∀ (events : List PosEvent),
      let snap := snapshot ((idempotentCausalReceiver (DeviceId := Nat) (EventId := Nat) innerServer).trace events).1.inner
      snap.cashTotal + snap.cardTotal + snap.creditTotal = snap.netSalesCents

  /-- Law 4 (Idempotent Offline Sync):
      Re-submitting any already-processed `PosEvent` envelope (e.g., mobile retry storm)
      leaves inner server state unchanged and returns a `.duplicate` ACK. -/
  idempotent_sync_noop :
    ∀ (s : (idempotentCausalReceiver (DeviceId := Nat) (EventId := Nat) innerServer).State)
      (env : PosEvent) (cached : List PosServerOut),
      lookupSeen s.seen env.eventId = some cached →
      (idempotentCausalReceiver (DeviceId := Nat) (EventId := Nat) innerServer).step s env =
        (s, [.duplicate env.eventId cached])

  /-- Law 5 (At-Most-Once Refund per Sale):
      Across ANY trace of events, no `saleId` can ever appear twice in `refundedIds`. -/
  single_refund_per_sale :
    ∀ (events : List PosEvent),
      (snapshot ((idempotentCausalReceiver (DeviceId := Nat) (EventId := Nat) innerServer).trace events).1.inner).refundedIds.Nodup

  /-- Law 6 (Role Guard for Refunds & High Discounts):
      A `.cashier` can NEVER execute a refund or apply a discount > 15% (state unchanged, rejected). -/
  role_guard_cashier :
    (∀ s sid,
      innerServer.step s (.refundSale sid .cashier) = (s, [.rejected "manager_required"])) ∧
    (∀ s sid items disc tax pay,
      disc > maxCashierDiscountPct →
      innerServer.step s (.completeSale sid items disc tax pay .cashier) =
        (s, [.rejected "discount_requires_manager"]))

  /-- Law 7 (Per-Device Causal Ordering & Rebase Convergence):
      Every device executes strictly in increasing `seq` order, and once unacked outbox is empty,
      rebased client state equals authoritative server projection. -/
  causal_and_rebase_convergence :
    (∀ (events : List PosEvent),
      CausalOrdered ((idempotentCausalReceiver (DeviceId := Nat) (EventId := Nat) innerServer).trace events).1) ∧
    (∀ (s : innerServer.State), reconcile.rebase s [] = reconcile.project s)

end Examples.OfflinePosSync
