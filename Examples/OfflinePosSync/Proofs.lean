import Examples.OfflinePosSync.Spec
import Examples.OfflinePosSync.Pipeline

/-!
# Offline-First Retail POS + Digital Ledger — Proofs (`Proofs.lean`)

Discharges EVERY field of `VerifiedOfflinePos` in `Spec.lean` with ZERO `sorry`
and ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Examples.OfflinePosSync

open Anicut.Core
open Anicut.Patterns
open Anicut.Distributed

/-! ### Law 1: Exact Pricing Soundness -/

theorem pos_pricing_bounded (items : List LineItem) (disc tax : Nat) :
    grandTotalCents items disc tax ≤ cartSubtotal items + taxCents (cartSubtotal items) tax := by
  simp only [grandTotalCents, taxCents]
  have hNetLe : cartSubtotal items - discountCents (cartSubtotal items) disc ≤ cartSubtotal items :=
    Nat.sub_le _ _
  have hMulLe : (cartSubtotal items - discountCents (cartSubtotal items) disc) * tax ≤ cartSubtotal items * tax :=
    Nat.mul_le_mul_right tax hNetLe
  have hTaxLe : (cartSubtotal items - discountCents (cartSubtotal items) disc) * tax / 100 ≤ cartSubtotal items * tax / 100 :=
    Nat.div_le_div_right hMulLe
  omega

/-! ### Law 2: Signed Inventory Conservation (Across Oversells, Refunds, Restocks, Sync) -/

private def InvStockConserved (s : PosState) : Prop :=
  ∀ k, s.stock k + s.soldNet k = posInitialStock k + s.restockedTotal k

private theorem addPaymentDelta_preserves_stock (s : PosState) (pm : PaymentMethod) (delta : Int) :
    (addPaymentDelta s pm delta).stock = s.stock ∧
    (addPaymentDelta s pm delta).soldNet = s.soldNet ∧
    (addPaymentDelta s pm delta).restockedTotal = s.restockedTotal := by
  cases pm <;> simp [addPaymentDelta]

private theorem inner_inv_stock : Invariant posInnerServer InvStockConserved where
  init := by
    intro k
    simp [posInnerServer]
  step := fun s action hs k => by
    cases action with
    | completeSale sid items disc tax pay role =>
      dsimp only [posInnerServer]
      by_cases hAuth : canAuthorizeDiscount role disc = true
      · simp only [hAuth, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hDup : (findSale? s.sales sid).isSome = true
        · simp [hDup]; exact hs k
        · simp only [hDup, Bool.false_eq_true, ↓reduceIte]
          have hP := addPaymentDelta_preserves_stock
            { s with
              stock         := fun x => s.stock x - Int.ofNat (qtyForSku x items)
              soldNet       := fun x => s.soldNet x + Int.ofNat (qtyForSku x items)
              sales         := { saleId := sid, items := items, totalCents := grandTotalCents items disc tax,
                                 payment := pay, refunded := false } :: s.sales
              oversellCount := if hasOversell s.stock items then s.oversellCount + 1 else s.oversellCount }
            pay (Int.ofNat (grandTotalCents items disc tax))
          rcases hP with ⟨h1, h2, h3⟩
          rw [h1, h2, h3]
          dsimp only
          have hk := hs k
          omega
      · have hFalse : canAuthorizeDiscount role disc = false := Bool.eq_false_iff.mpr hAuth
        simp [hFalse]; exact hs k
    | refundSale sid role =>
      dsimp only [posInnerServer]
      by_cases hAuth : canAuthorizeRefund role = true
      · simp only [hAuth, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hRef : sid ∈ s.refundedIds
        · simp [hRef]; exact hs k
        · simp only [hRef, ↓reduceIte]
          cases hFind : findSale? s.sales sid with
          | none => exact hs k
          | some recEntry =>
            dsimp only
            have hP := addPaymentDelta_preserves_stock
              { s with
                stock       := fun x => s.stock x + Int.ofNat (qtyForSku x recEntry.items)
                soldNet     := fun x => s.soldNet x - Int.ofNat (qtyForSku x recEntry.items)
                sales       := markSaleRefunded s.sales sid
                refundedIds := sid :: s.refundedIds }
              recEntry.payment (- Int.ofNat recEntry.totalCents)
            rcases hP with ⟨h1, h2, h3⟩
            rw [h1, h2, h3]
            dsimp only
            have hk := hs k
            omega
      · have hFalse : canAuthorizeRefund role = false := Bool.eq_false_iff.mpr hAuth
        simp [hFalse]; exact hs k
    | restock sku qty =>
      dsimp only [posInnerServer]
      by_cases hEq : k = sku
      · subst hEq
        simp only [↓reduceIte]
        have hk := hs k
        omega
      · simp only [hEq, ↓reduceIte]
        exact hs k

theorem pos_signed_inventory_conservation (events : List PosEvent) (k : Nat) :
    let snap := posSnapshot (posServer.trace events).1.inner
    snap.stock k + snap.soldNet k = posInitialStock k + snap.restockedTotal k := by
  have hLift := causalIdem_invariant_lift (DeviceId := Nat) (EventId := Nat) inner_inv_stock
  exact hLift.runList hLift.init events k

/-! ### Law 3: Double-Entry Payment Ledger Conservation -/

private def InvLedgerBalanced (s : PosState) : Prop :=
  s.cashTotal + s.cardTotal + s.creditTotal = s.netSalesCents

private theorem addPaymentDelta_preserves_ledger (s : PosState) (pm : PaymentMethod) (delta : Int)
    (hs : InvLedgerBalanced s) :
    InvLedgerBalanced (addPaymentDelta s pm delta) := by
  unfold InvLedgerBalanced at hs ⊢
  cases pm <;> simp [addPaymentDelta] <;> omega

private theorem inner_inv_ledger : Invariant posInnerServer InvLedgerBalanced where
  init := by simp [posInnerServer, InvLedgerBalanced]
  step := fun s action hs => by
    cases action with
    | completeSale sid items disc tax pay role =>
      dsimp only [posInnerServer]
      by_cases hAuth : canAuthorizeDiscount role disc = true
      · simp only [hAuth, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hDup : (findSale? s.sales sid).isSome = true
        · simp [hDup]; exact hs
        · simp only [hDup, Bool.false_eq_true, ↓reduceIte]
          exact addPaymentDelta_preserves_ledger _ pay _ hs
      · have hFalse : canAuthorizeDiscount role disc = false := Bool.eq_false_iff.mpr hAuth
        simp [hFalse]; exact hs
    | refundSale sid role =>
      dsimp only [posInnerServer]
      by_cases hAuth : canAuthorizeRefund role = true
      · simp only [hAuth, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hRef : sid ∈ s.refundedIds
        · simp [hRef]; exact hs
        · simp only [hRef, ↓reduceIte]
          cases findSale? s.sales sid with
          | none => exact hs
          | some recEntry =>
            dsimp only
            exact addPaymentDelta_preserves_ledger _ recEntry.payment _ hs
      · have hFalse : canAuthorizeRefund role = false := Bool.eq_false_iff.mpr hAuth
        simp [hFalse]; exact hs
    | restock sku qty =>
      exact hs

theorem pos_ledger_conservation (events : List PosEvent) :
    let snap := posSnapshot (posServer.trace events).1.inner
    snap.cashTotal + snap.cardTotal + snap.creditTotal = snap.netSalesCents := by
  have hLift := causalIdem_invariant_lift (DeviceId := Nat) (EventId := Nat) inner_inv_ledger
  exact hLift.runList hLift.init events

/-! ### Law 4: Idempotent Offline Sync -/

theorem pos_idempotent_sync_noop (s : posServer.State) (env : PosEvent)
    (cached : List PosServerOut)
    (hSeen : lookupSeen s.seen env.eventId = some cached) :
    posServer.step s env = (s, [.duplicate env.eventId cached]) :=
  causalIdem_duplicate_noop posInnerServer s env cached hSeen

/-! ### Law 5: At-Most-Once Refund per Sale -/

private theorem addPaymentDelta_refundedIds (s : PosState) (pm : PaymentMethod) (delta : Int) :
    (addPaymentDelta s pm delta).refundedIds = s.refundedIds := by
  cases pm <;> rfl

private theorem inner_inv_single_refund : Invariant posInnerServer (fun s => s.refundedIds.Nodup) where
  init := by simp [posInnerServer]
  step := fun s action hs => by
    cases action with
    | completeSale sid items disc tax pay role =>
      dsimp only [posInnerServer]
      by_cases hAuth : canAuthorizeDiscount role disc = true
      · simp only [hAuth, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hDup : (findSale? s.sales sid).isSome = true
        · simp [hDup]; exact hs
        · simp only [hDup, Bool.false_eq_true, ↓reduceIte]
          rw [addPaymentDelta_refundedIds]
          exact hs
      · have hFalse : canAuthorizeDiscount role disc = false := Bool.eq_false_iff.mpr hAuth
        simp [hFalse]; exact hs
    | refundSale sid role =>
      dsimp only [posInnerServer]
      by_cases hAuth : canAuthorizeRefund role = true
      · simp only [hAuth, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hRef : sid ∈ s.refundedIds
        · simp [hRef]; exact hs
        · simp only [hRef, ↓reduceIte]
          cases findSale? s.sales sid with
          | none => exact hs
          | some recEntry =>
            dsimp only
            rw [addPaymentDelta_refundedIds]
            exact List.nodup_cons.mpr ⟨hRef, hs⟩
      · have hFalse : canAuthorizeRefund role = false := Bool.eq_false_iff.mpr hAuth
        simp [hFalse]; exact hs
    | restock sku qty =>
      exact hs

theorem pos_single_refund_per_sale (events : List PosEvent) :
    (posSnapshot (posServer.trace events).1.inner).refundedIds.Nodup := by
  have hLift := causalIdem_invariant_lift (DeviceId := Nat) (EventId := Nat) inner_inv_single_refund
  exact hLift.runList hLift.init events

/-! ### Law 6: Role Guard for Refunds & High Discounts -/

theorem pos_role_guard_cashier :
    (∀ s sid,
      posInnerServer.step s (.refundSale sid .cashier) = (s, [.rejected "manager_required"])) ∧
    (∀ s sid items disc tax pay,
      disc > maxCashierDiscountPct →
      posInnerServer.step s (.completeSale sid items disc tax pay .cashier) =
        (s, [.rejected "discount_requires_manager"])) := by
  constructor
  · intro s sid
    rfl
  · intro s sid items disc tax pay hgt
    have hAuth : canAuthorizeDiscount .cashier disc = false := by
      unfold maxCashierDiscountPct at hgt
      unfold canAuthorizeDiscount maxCashierDiscountPct
      simp only [decide_eq_false_iff_not]
      omega
    simp [posInnerServer, hAuth]

/-! ### Law 7: Per-Device Causal Ordering & Rebase Convergence -/

theorem pos_causal_and_rebase :
    (∀ (events : List PosEvent), CausalOrdered (posServer.trace events).1) ∧
    (∀ (s : posInnerServer.State), posReconcile.rebase s [] = posReconcile.project s) := by
  constructor
  · intro events
    have hC := causalIdem_causal_order (DeviceId := Nat) (EventId := Nat) posInnerServer
    exact hC.runList hC.init events
  · intro s
    rfl

/-! ### Witness Discharging `VerifiedOfflinePos` -/

def verifiedOfflinePos : VerifiedOfflinePos where
  innerServer                   := posInnerServer
  snapshot                      := posSnapshot
  initialStock                  := posInitialStock
  reconcile                     := posReconcile
  pricing_bounded               := pos_pricing_bounded
  signed_inventory_conservation := pos_signed_inventory_conservation
  ledger_conservation           := pos_ledger_conservation
  idempotent_sync_noop          := pos_idempotent_sync_noop
  single_refund_per_sale        := pos_single_refund_per_sale
  role_guard_cashier            := pos_role_guard_cashier
  causal_and_rebase_convergence := pos_causal_and_rebase

#print axioms verifiedOfflinePos

end Examples.OfflinePosSync
