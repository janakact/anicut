import Examples.OfflinePosSync.Spec
import Anicut.Compile.KernelIR

/-!
# Offline-First Retail POS + Digital Ledger — Implementation (`Pipeline.lean`)

Implements the pure POS server state machine (`posInnerServer`), production idempotent
causal server (`posServer`), client speculative rebase contract (`posReconcile`), and
shared `KernelIR` module (`posKernelModule`) emitted directly to TypeScript clients.
-/

namespace Examples.OfflinePosSync

open Anicut.Core
open Anicut.Patterns
open Anicut.Distributed
open Anicut.Compile

/-- Recorded completed sale stored for exact idempotent refunds. -/
structure SaleRecord where
  saleId     : Nat
  items      : List LineItem
  totalCents : Nat
  payment    : PaymentMethod
  refunded   : Bool
  deriving Repr, DecidableEq

/-- Authoritative internal state of a single POS tenant/branch. -/
structure PosState where
  stock          : Nat → Int
  soldNet        : Nat → Int
  restockedTotal : Nat → Int
  cashTotal      : Int
  cardTotal      : Int
  creditTotal    : Int
  netSalesCents  : Int
  sales          : List SaleRecord
  refundedIds    : List Nat
  oversellCount  : Nat

/-- Initial seeded stock for demo SKUs (SKU 1..10 start with 20 units; others 0). -/
def posInitialStock (sku : Nat) : Int :=
  if 1 ≤ sku ∧ sku ≤ 10 then 20 else 0

/-- Count total quantity of SKU `k` across a list of `LineItem`s. -/
def qtyForSku (k : Nat) : List LineItem → Nat
  | [] => 0
  | it :: rest => (if it.sku = k then it.qty else 0) + qtyForSku k rest

/-- Check if completing `items` drives any SKU below 0 (offline oversell variance flag). -/
def hasOversell (stock : Nat → Int) (items : List LineItem) : Bool :=
  items.any fun it => stock it.sku - Int.ofNat (qtyForSku it.sku items) < 0

/-- Find a recorded sale by `saleId`. -/
def findSale? (sales : List SaleRecord) (sid : Nat) : Option SaleRecord :=
  sales.find? (fun r => r.saleId == sid)

/-- Mark a recorded sale as refunded. -/
def markSaleRefunded (sales : List SaleRecord) (sid : Nat) : List SaleRecord :=
  sales.map fun r => if r.saleId == sid then { r with refunded := true } else r

/-- Apply a signed payment delta to the exact payment bucket. -/
def addPaymentDelta (s : PosState) (pm : PaymentMethod) (delta : Int) : PosState :=
  match pm with
  | .cash   => { s with cashTotal   := s.cashTotal + delta,   netSalesCents := s.netSalesCents + delta }
  | .card   => { s with cardTotal   := s.cardTotal + delta,   netSalesCents := s.netSalesCents + delta }
  | .credit => { s with creditTotal := s.creditTotal + delta, netSalesCents := s.netSalesCents + delta }

/-- Pure deterministic POS server state machine. -/
def posInnerServer : Machine PosAction PosServerOut where
  State := PosState
  init  := {
    stock          := posInitialStock
    soldNet        := fun _ => 0
    restockedTotal := fun _ => 0
    cashTotal      := 0
    cardTotal      := 0
    creditTotal    := 0
    netSalesCents  := 0
    sales          := []
    refundedIds    := []
    oversellCount  := 0
  }
  step := fun s action =>
    match action with
    | .completeSale sid items disc tax pay role =>
      if !canAuthorizeDiscount role disc then
        (s, [.rejected "discount_requires_manager"])
      else if (findSale? s.sales sid).isSome then
        (s, [.rejected "duplicate_sale_id"])
      else
        let total := grandTotalCents items disc tax
        let oversell := hasOversell s.stock items
        let recEntry : SaleRecord := {
          saleId     := sid
          items      := items
          totalCents := total
          payment    := pay
          refunded   := false
        }
        let s1 : PosState := {
          s with
          stock         := fun k => s.stock k - Int.ofNat (qtyForSku k items)
          soldNet       := fun k => s.soldNet k + Int.ofNat (qtyForSku k items)
          sales         := recEntry :: s.sales
          oversellCount := if oversell then s.oversellCount + 1 else s.oversellCount
        }
        let s2 := addPaymentDelta s1 pay (Int.ofNat total)
        (s2, [.saleRecorded sid total oversell])

    | .refundSale sid role =>
      if !canAuthorizeRefund role then
        (s, [.rejected "manager_required"])
      else if sid ∈ s.refundedIds then
        (s, [.rejected "already_refunded"])
      else
        match findSale? s.sales sid with
        | none => (s, [.rejected "sale_not_found"])
        | some recEntry =>
          let s1 : PosState := {
            s with
            stock       := fun k => s.stock k + Int.ofNat (qtyForSku k recEntry.items)
            soldNet     := fun k => s.soldNet k - Int.ofNat (qtyForSku k recEntry.items)
            sales       := markSaleRefunded s.sales sid
            refundedIds := sid :: s.refundedIds
          }
          let s2 := addPaymentDelta s1 recEntry.payment (- Int.ofNat recEntry.totalCents)
          (s2, [.refundRecorded sid recEntry.totalCents])

    | .restock sku qty =>
      let s1 : PosState := {
        s with
        stock          := fun k => if k = sku then s.stock k + Int.ofNat qty else s.stock k
        restockedTotal := fun k => if k = sku then s.restockedTotal k + Int.ofNat qty else s.restockedTotal k
      }
      (s1, [.restocked sku qty])

/-- Production network-facing POS server wrapped in `idempotentCausalReceiver`. -/
def posServer : Machine PosEvent (ReceiverOut Nat PosServerOut) :=
  idempotentCausalReceiver posInnerServer

/-- Accounting snapshot extractor. -/
def posSnapshot (s : PosState) : PosSnapshot := {
  stock          := s.stock
  soldNet        := s.soldNet
  restockedTotal := s.restockedTotal
  cashTotal      := s.cashTotal
  cardTotal      := s.cardTotal
  creditTotal    := s.creditTotal
  netSalesCents  := s.netSalesCents
  refundedIds    := s.refundedIds
}

/-- Speculative client rebase contract: applies unacked `(sku, delta)` deltas over server stock. -/
def posReconcile : Reconcilable PosState (Nat → Int) (Nat × Int) where
  project   := fun s => s.stock
  applySpec := fun localStock op =>
    fun k => if k = op.1 then localStock k + op.2 else localStock k

/-! ### Shared Pure Client Kernel (`KernelIR`) Exported to TypeScript (`TsEmit.lean`) -/

/--
First-order `KModule` mirroring `Spec.lean`'s exact pricing, discount, tax, role-guard,
and speculative stock-rebase logic for Web/Mobile offline clients.
-/
def posKernelModule : KModule := {
  name := "OfflinePosKernel"
  doc  := "Verified offline POS pure pricing, role-guard, and stock-rebase kernel (Anicut)."
  types := [
    .structDecl "LineItem" [
      ("sku", .nat),
      ("qty", .nat),
      ("unitPriceCents", .nat)
    ] "Single cart line item with integer cent unit price.",
    .structDecl "StockDelta" [
      ("sku", .nat),
      ("delta", .int)
    ] "Pending offline stock adjustment (negative for sale, positive for restock/refund)."
  ]
  functions := [
    { name := "lineSubtotal"
      doc  := "Exact integer subtotal for one cart line item."
      params := [("item", .named "LineItem")]
      retType := .nat
      body := .binOp .natMul (.field (.var "item") "qty") (.field (.var "item") "unitPriceCents") },

    { name := "cartSubtotal"
      doc  := "Exact integer cart subtotal over all line items."
      params := [("items", .list (.named "LineItem"))]
      retType := .nat
      body := .listFoldl "acc" "it"
        (.binOp .natAdd (.var "acc") (.call "lineSubtotal" [.var "it"]))
        (.litNat 0)
        (.var "items") },

    { name := "discountCents"
      doc  := "Clamped percentage discount in integer cents matching Lean `Nat.div`."
      params := [("subtotal", .nat), ("discountPct", .nat)]
      retType := .nat
      body := .letIn "clampedPct"
        (.ite (.binOp .gt (.var "discountPct") (.litNat 100)) (.litNat 100) (.var "discountPct"))
        (.binOp .natDiv (.binOp .natMul (.var "subtotal") (.var "clampedPct")) (.litNat 100)) },

    { name := "taxCents"
      doc  := "Integer tax calculation matching Lean `Nat.div`."
      params := [("taxable", .nat), ("taxPct", .nat)]
      retType := .nat
      body := .binOp .natDiv (.binOp .natMul (.var "taxable") (.var "taxPct")) (.litNat 100) },

    { name := "grandTotalCents"
      doc  := "Authoritative grand total (subtotal - discount + tax) identical on client and server."
      params := [("items", .list (.named "LineItem")), ("discountPct", .nat), ("taxPct", .nat)]
      retType := .nat
      body := .letIn "sub" (.call "cartSubtotal" [.var "items"])
        (.letIn "disc" (.call "discountCents" [.var "sub", .var "discountPct"])
          (.letIn "net" (.binOp .natSub (.var "sub") (.var "disc"))
            (.binOp .natAdd (.var "net") (.call "taxCents" [.var "net", .var "taxPct"])))) },

    { name := "canAuthorizeDiscount"
      doc  := "Role guard: cashiers capped at 15%, managers up to 100%."
      params := [("role", .string), ("discountPct", .nat)]
      retType := .bool
      body := .ite (.binOp .eq (.var "role") (.litStr "manager"))
        (.binOp .le (.var "discountPct") (.litNat 100))
        (.binOp .le (.var "discountPct") (.litNat 15)) },

    { name := "canAuthorizeRefund"
      doc  := "Role guard: only managers may execute refunds/voids."
      params := [("role", .string)]
      retType := .bool
      body := .binOp .eq (.var "role") (.litStr "manager") },

    { name := "rebaseSkuStock"
      doc  := "Deterministic offline rebase of a single SKU over unacked outbox deltas."
      params := [("serverStock", .int), ("sku", .nat), ("pending", .list (.named "StockDelta"))]
      retType := .int
      body := .listFoldl "acc" "op"
        (.ite (.binOp .eq (.field (.var "op") "sku") (.var "sku"))
          (.binOp .intAdd (.var "acc") (.field (.var "op") "delta"))
          (.var "acc"))
        (.var "serverStock")
        (.var "pending") }
  ]
}

end Examples.OfflinePosSync
