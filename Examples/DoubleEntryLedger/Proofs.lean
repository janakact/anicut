import Examples.DoubleEntryLedger.Pipeline

/-!
# Double-Entry Financial Ledger — Formal Proofs (`Proofs.lean`)

Discharges every law of `VerifiedLedger` in `Examples.DoubleEntryLedger.Spec`:
1. `ledger_global_conservation` — `ledgerTotalMoney = initialSupply` for all traces
2. `ledger_no_overdraft_transfer` & `ledger_no_overdraft_hold`
3. `ledger_idempotent_debits` — `(debitTxIds outs).Nodup` for all traces
4. `ledger_pending_settled_at_most_once` — `(settledHoldIds outs).Nodup` for all traces
5. `ledger_conserves_commands` — `Conserves ledgerMachine (fun _ => 1) (fun _ => 0) (fun _ => 1)`
-/

namespace Examples.DoubleEntryLedger

open Integration.Core

/-! ### Helper Lemmas on Account Lists & Pending Holds -/

theorem hasAccount_iff_exists (accts : List (AccountId × Nat)) (id : AccountId) :
    hasAccount accts id = true ↔ ∃ v, (id, v) ∈ accts := by
  induction accts with
  | nil => simp [hasAccount]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [hasAccount, List.any_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact ⟨v, Or.inl rfl⟩
      · rcases ih.mp h with ⟨v', hv'⟩
        exact ⟨v', Or.inr hv'⟩
    · rintro ⟨v', h | h⟩
      · cases h; exact Or.inl rfl
      · exact Or.inr (ih.mpr ⟨v', h⟩)

theorem creditAccount_hasAccount (accts : List (AccountId × Nat)) (target id : AccountId) (amt : Nat) :
    hasAccount (creditAccount accts target amt) id = hasAccount accts id := by
  induction accts with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    unfold creditAccount
    by_cases hk : (k == target) = true
    · simp [hk, hasAccount]
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      simp only [hasAccount, List.any_cons] at ih ⊢
      rw [ih]

theorem creditAccount_sum (accts : List (AccountId × Nat)) (id : AccountId) (amt : Nat)
    (h : hasAccount accts id = true) :
    totalBalances (creditAccount accts id amt) = totalBalances accts + amt := by
  induction accts with
  | nil => simp [hasAccount] at h
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    unfold creditAccount
    by_cases hk : (k == id) = true
    · simp only [hk, ↓reduceIte, totalBalances, List.map_cons, List.sum_cons]
      omega
    · have hrest : hasAccount rest id = true := by
        simp only [hasAccount, List.any_cons, hk, Bool.false_or] at h
        exact h
      have ih' := ih hrest
      simp only [hk, Bool.false_eq_true, ↓reduceIte, totalBalances, List.map_cons, List.sum_cons] at ih' ⊢
      omega

theorem debitAccount_hasAccount (accts accts' : List (AccountId × Nat))
    (target id : AccountId) (amt : Nat)
    (h : debitAccount accts target amt = some accts') :
    hasAccount accts' id = hasAccount accts id := by
  induction accts generalizing accts' with
  | nil => simp [debitAccount] at h
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    unfold debitAccount at h
    by_cases hk : (k == target) = true
    · simp only [hk, ↓reduceIte] at h
      by_cases hle : amt ≤ v
      · simp only [hle, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp [hasAccount]
      · simp [hle] at h
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      cases hsub : debitAccount rest target amt with
      | none => simp [hsub] at h
      | some rest' =>
        simp only [hsub, Option.some.injEq] at h
        subst h
        have ih' := ih rest' hsub
        simp only [hasAccount, List.any_cons] at ih' ⊢
        rw [ih']

theorem debitAccount_sum (accts accts' : List (AccountId × Nat)) (id : AccountId) (amt : Nat)
    (h : debitAccount accts id amt = some accts') :
    totalBalances accts' + amt = totalBalances accts := by
  induction accts generalizing accts' with
  | nil => simp [debitAccount] at h
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    unfold debitAccount at h
    by_cases hk : (k == id) = true
    · simp only [hk, ↓reduceIte] at h
      by_cases hle : amt ≤ v
      · simp only [hle, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [totalBalances, List.map_cons, List.sum_cons]
        omega
      · simp [hle] at h
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      cases hsub : debitAccount rest id amt with
      | none => simp [hsub] at h
      | some rest' =>
        simp only [hsub, Option.some.injEq] at h
        subst h
        have ih' := ih rest' hsub
        simp only [totalBalances, List.map_cons, List.sum_cons] at ih' ⊢
        omega

theorem debitAccount_none_of_lt (accts : List (AccountId × Nat)) (id : AccountId) (amt : Nat)
    (hlt : balanceOf accts id < amt) :
    debitAccount accts id amt = none := by
  induction accts with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    unfold balanceOf at hlt
    unfold debitAccount
    by_cases hk : (k == id) = true
    · simp only [List.find?_cons, hk] at hlt
      have hnotle : ¬(amt ≤ v) := by omega
      simp [hk, hnotle]
    · simp only [List.find?_cons, hk] at hlt
      have hsub := ih hlt
      simp [hk, hsub]

theorem takeHold_sum (holds holds' : List PendingHold) (hid : TxId) (found : PendingHold)
    (h : takeHold holds hid = some (found, holds')) :
    totalPending holds' + found.amount = totalPending holds := by
  induction holds generalizing holds' with
  | nil => simp [takeHold] at h
  | cons hd rest ih =>
    unfold takeHold at h
    by_cases hk : (hd.holdId == hid) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [totalPending, List.map_cons, List.sum_cons]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      cases hsub : takeHold rest hid with
      | none => simp [hsub] at h
      | some res =>
        rcases res with ⟨f', rest'⟩
        simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ih' := ih rest' hsub
        simp only [totalPending, List.map_cons, List.sum_cons] at ih' ⊢
        omega

theorem takeHold_found_id (holds holds' : List PendingHold) (hid : TxId) (found : PendingHold)
    (h : takeHold holds hid = some (found, holds')) :
    found.holdId = hid := by
  induction holds generalizing holds' with
  | nil => simp [takeHold] at h
  | cons hd rest ih =>
    unfold takeHold at h
    by_cases hk : (hd.holdId == hid) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact beq_iff_eq.mp hk
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      cases hsub : takeHold rest hid with
      | none => simp [hsub] at h
      | some res =>
        rcases res with ⟨f', rest'⟩
        simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ih rest' hsub

theorem takeHold_mem (holds holds' : List PendingHold) (hid : TxId) (found : PendingHold)
    (h : takeHold holds hid = some (found, holds')) :
    found ∈ holds ∧ ∀ x ∈ holds', x ∈ holds := by
  induction holds generalizing holds' with
  | nil => simp [takeHold] at h
  | cons hd rest ih =>
    unfold takeHold at h
    by_cases hk : (hd.holdId == hid) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      cases hsub : takeHold rest hid with
      | none => simp [hsub] at h
      | some res =>
        rcases res with ⟨f', rest'⟩
        simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases ih rest' hsub with ⟨hf, hsubmem⟩
        refine ⟨List.mem_cons_of_mem _ hf, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsubmem x hx')

theorem takeHold_nodup (holds holds' : List PendingHold) (hid : TxId) (found : PendingHold)
    (hnd : (holds.map (·.holdId)).Nodup)
    (h : takeHold holds hid = some (found, holds')) :
    (holds'.map (·.holdId)).Nodup ∧ hid ∉ holds'.map (·.holdId) := by
  induction holds generalizing holds' with
  | nil => simp [takeHold] at h
  | cons hd rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hdNotIn, hndRest⟩
    unfold takeHold at h
    by_cases hk : (hd.holdId == hid) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have heq : hd.holdId = hid := beq_iff_eq.mp hk
      subst heq
      exact ⟨hndRest, hdNotIn⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      cases hsub : takeHold rest hid with
      | none => simp [hsub] at h
      | some res =>
        rcases res with ⟨f', rest'⟩
        simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases ih rest' hndRest hsub with ⟨hndRest', hNotInRest'⟩
        have hsubmem := (takeHold_mem rest rest' hid f' hsub).2
        have hdNotIn' : hd.holdId ∉ rest'.map (·.holdId) := by
          intro hmem
          rcases List.mem_map.mp hmem with ⟨x, hx, hxeq⟩
          exact hdNotIn (List.mem_map.mpr ⟨x, hsubmem x hx, hxeq⟩)
        have hne : hd.holdId ≠ hid := fun heq => hk (beq_iff_eq.mpr heq)
        refine ⟨List.nodup_cons.mpr ⟨hdNotIn', hndRest'⟩, ?_⟩
        simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨Ne.symm hne, hNotInRest'⟩

theorem totalBalances_append_zero (accts : List (AccountId × Nat)) (acctId : AccountId) :
    totalBalances (accts ++ [(acctId, 0)]) = totalBalances accts := by
  simp [totalBalances, List.map_append, List.sum_append]

theorem hasAccount_append (accts : List (AccountId × Nat)) (acctId id : AccountId) :
    hasAccount (accts ++ [(acctId, 0)]) id = (hasAccount accts id || (acctId == id)) := by
  simp [hasAccount, List.any_append]

/-! ### Core Inductive Invariant -/

/-- Well-formedness and money conservation invariant of `LedgerState`. -/
structure LedgerInv (s : LedgerState) : Prop where
  money_eq : ledgerTotalMoney s = initialSupply
  pending_valid_accts : ∀ h ∈ s.pending,
    hasAccount s.accounts h.fromAcct = true ∧ hasAccount s.accounts h.toAcct = true
  pending_seen : ∀ h ∈ s.pending, h.holdId ∈ s.seenIds
  pending_nodup : (s.pending.map (·.holdId)).Nodup

theorem ledger_inv : Invariant ledgerMachine LedgerInv where
  init := {
    money_eq := by decide
    pending_valid_accts := fun _ h => nomatch h
    pending_seen := fun _ h => nomatch h
    pending_nodup := List.nodup_nil
  }
  step := fun s cmd hInv => by
    change LedgerInv (ledgerStep s cmd).1
    cases cmd with
    | transfer txId fromAcct toAcct amount =>
      unfold ledgerStep
      by_cases hseen : txId ∈ s.seenIds
      · simp only [hseen, ↓reduceIte]; exact hInv
      · simp only [hseen, ↓reduceIte]
        by_cases hbad : (amount == 0 || fromAcct == toAcct || !hasAccount s.accounts fromAcct || !hasAccount s.accounts toAcct) = true
        · simp only [hbad, ↓reduceIte]; exact hInv
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          have hToExists : hasAccount s.accounts toAcct = true := by
            cases ht : hasAccount s.accounts toAcct
            · simp [ht] at hbad
            · rfl
          cases hdeb : debitAccount s.accounts fromAcct amount with
          | none => exact hInv
          | some acctsDebited =>
            simp only []
            have hDebSum := debitAccount_sum s.accounts acctsDebited fromAcct amount hdeb
            have hToExists' : hasAccount acctsDebited toAcct = true := by
              rw [debitAccount_hasAccount s.accounts acctsDebited fromAcct toAcct amount hdeb]
              exact hToExists
            have hCredSum := creditAccount_sum acctsDebited toAcct amount hToExists'
            refine {
              money_eq := by
                have hm := hInv.money_eq
                unfold ledgerTotalMoney at hm ⊢
                dsimp only
                omega
              pending_valid_accts := fun h hh => by
                rcases hInv.pending_valid_accts h hh with ⟨hf, ht⟩
                constructor
                · rw [creditAccount_hasAccount, debitAccount_hasAccount s.accounts acctsDebited fromAcct h.fromAcct amount hdeb]
                  exact hf
                · rw [creditAccount_hasAccount, debitAccount_hasAccount s.accounts acctsDebited fromAcct h.toAcct amount hdeb]
                  exact ht
              pending_seen := fun h hh => List.mem_cons_of_mem _ (hInv.pending_seen h hh)
              pending_nodup := hInv.pending_nodup
            }
    | hold txId fromAcct toAcct amount =>
      unfold ledgerStep
      by_cases hseen : txId ∈ s.seenIds
      · simp only [hseen, ↓reduceIte]; exact hInv
      · simp only [hseen, ↓reduceIte]
        by_cases hbad : (amount == 0 || fromAcct == toAcct || !hasAccount s.accounts fromAcct || !hasAccount s.accounts toAcct) = true
        · simp only [hbad, ↓reduceIte]; exact hInv
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          have hFromExists : hasAccount s.accounts fromAcct = true := by
            cases hf : hasAccount s.accounts fromAcct
            · simp [hf] at hbad
            · rfl
          have hToExists : hasAccount s.accounts toAcct = true := by
            cases ht : hasAccount s.accounts toAcct
            · simp [ht] at hbad
            · rfl
          cases hdeb : debitAccount s.accounts fromAcct amount with
          | none => exact hInv
          | some acctsDebited =>
            simp only []
            have hDebSum := debitAccount_sum s.accounts acctsDebited fromAcct amount hdeb
            refine {
              money_eq := by
                have hm := hInv.money_eq
                unfold ledgerTotalMoney totalPending at hm ⊢
                simp only [List.map_cons, List.sum_cons]
                omega
              pending_valid_accts := fun h hh => by
                rcases List.mem_cons.mp hh with rfl | hh'
                · constructor
                  · rw [debitAccount_hasAccount s.accounts acctsDebited fromAcct fromAcct amount hdeb]
                    exact hFromExists
                  · rw [debitAccount_hasAccount s.accounts acctsDebited fromAcct toAcct amount hdeb]
                    exact hToExists
                · rcases hInv.pending_valid_accts h hh' with ⟨hf, ht⟩
                  constructor
                  · rw [debitAccount_hasAccount s.accounts acctsDebited fromAcct h.fromAcct amount hdeb]
                    exact hf
                  · rw [debitAccount_hasAccount s.accounts acctsDebited fromAcct h.toAcct amount hdeb]
                    exact ht
              pending_seen := fun h hh => by
                rcases List.mem_cons.mp hh with rfl | hh'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hInv.pending_seen h hh')
              pending_nodup := by
                simp only [List.map_cons, List.nodup_cons]
                refine ⟨?_, hInv.pending_nodup⟩
                intro hmem
                rcases List.mem_map.mp hmem with ⟨h, hh, heq⟩
                exact hseen (heq ▸ hInv.pending_seen h hh)
            }
    | postHold holdId =>
      unfold ledgerStep
      cases htake : takeHold s.pending holdId with
      | none => simp only [htake]; exact hInv
      | some res =>
        rcases res with ⟨h, restHolds⟩
        simp only [htake]
        have hTakeSum := takeHold_sum s.pending restHolds holdId h htake
        have hMem := takeHold_mem s.pending restHolds holdId h htake
        have hToExists : hasAccount s.accounts h.toAcct = true :=
          (hInv.pending_valid_accts h hMem.1).2
        have hCredSum := creditAccount_sum s.accounts h.toAcct h.amount hToExists
        refine {
          money_eq := by
            have hm := hInv.money_eq
            unfold ledgerTotalMoney at hm ⊢
            dsimp only
            omega
          pending_valid_accts := fun h' hh' => by
            rcases hInv.pending_valid_accts h' (hMem.2 h' hh') with ⟨hf, ht⟩
            exact ⟨by rw [creditAccount_hasAccount]; exact hf, by rw [creditAccount_hasAccount]; exact ht⟩
          pending_seen := fun h' hh' => hInv.pending_seen h' (hMem.2 h' hh')
          pending_nodup := (takeHold_nodup s.pending restHolds holdId h hInv.pending_nodup htake).1
        }
    | voidHold holdId =>
      unfold ledgerStep
      cases htake : takeHold s.pending holdId with
      | none => simp only [htake]; exact hInv
      | some res =>
        rcases res with ⟨h, restHolds⟩
        simp only [htake]
        have hTakeSum := takeHold_sum s.pending restHolds holdId h htake
        have hMem := takeHold_mem s.pending restHolds holdId h htake
        have hFromExists : hasAccount s.accounts h.fromAcct = true :=
          (hInv.pending_valid_accts h hMem.1).1
        have hCredSum := creditAccount_sum s.accounts h.fromAcct h.amount hFromExists
        refine {
          money_eq := by
            have hm := hInv.money_eq
            unfold ledgerTotalMoney at hm ⊢
            dsimp only
            omega
          pending_valid_accts := fun h' hh' => by
            rcases hInv.pending_valid_accts h' (hMem.2 h' hh') with ⟨hf, ht⟩
            exact ⟨by rw [creditAccount_hasAccount]; exact hf, by rw [creditAccount_hasAccount]; exact ht⟩
          pending_seen := fun h' hh' => hInv.pending_seen h' (hMem.2 h' hh')
          pending_nodup := (takeHold_nodup s.pending restHolds holdId h hInv.pending_nodup htake).1
        }
    | openAccount acctId =>
      unfold ledgerStep
      by_cases hex : hasAccount s.accounts acctId = true
      · simp only [hex, ↓reduceIte]; exact hInv
      · simp only [hex, Bool.false_eq_true, ↓reduceIte]
        refine {
          money_eq := by
            have hm := hInv.money_eq
            unfold ledgerTotalMoney at hm ⊢
            rw [totalBalances_append_zero]
            exact hm
          pending_valid_accts := fun h hh => by
            rcases hInv.pending_valid_accts h hh with ⟨hf, ht⟩
            exact ⟨by simp [hasAccount_append, hf], by simp [hasAccount_append, ht]⟩
          pending_seen := hInv.pending_seen
          pending_nodup := hInv.pending_nodup
        }

/-! ### Discharging the 5 Frozen Laws of `Spec.lean` -/

/-- Law 1: Global money conservation across all command sequences. -/
theorem ledger_global_conservation (cmds : List LedgerCmd) :
    ledgerTotalMoney (ledgerMachine.trace cmds).1 = initialSupply :=
  (ledger_inv.holds_trace cmds).money_eq

/-- Law 2a: Transfer exceeding source balance can never emit `posted`. -/
theorem ledger_no_overdraft_transfer (s : LedgerState) (txId fromAcct toAcct amount : Nat)
    (hlt : balanceOf s.accounts fromAcct < amount) :
    LedgerOutput.posted txId fromAcct toAcct amount ∉
      (ledgerMachine.step s (.transfer txId fromAcct toAcct amount)).2 := by
  change LedgerOutput.posted txId fromAcct toAcct amount ∉
    (ledgerStep s (.transfer txId fromAcct toAcct amount)).2
  unfold ledgerStep
  have hnone := debitAccount_none_of_lt s.accounts fromAcct amount hlt
  by_cases hseen : txId ∈ s.seenIds
  · simp [hseen]
  · by_cases hbad : (amount == 0 || fromAcct == toAcct || !hasAccount s.accounts fromAcct || !hasAccount s.accounts toAcct) = true
    · simp [hseen, hbad]
    · simp [hseen, hbad, hnone]

/-- Law 2b: Hold exceeding source balance can never emit `holdPlaced`. -/
theorem ledger_no_overdraft_hold (s : LedgerState) (txId fromAcct toAcct amount : Nat)
    (hlt : balanceOf s.accounts fromAcct < amount) :
    LedgerOutput.holdPlaced txId fromAcct toAcct amount ∉
      (ledgerMachine.step s (.hold txId fromAcct toAcct amount)).2 := by
  change LedgerOutput.holdPlaced txId fromAcct toAcct amount ∉
    (ledgerStep s (.hold txId fromAcct toAcct amount)).2
  unfold ledgerStep
  have hnone := debitAccount_none_of_lt s.accounts fromAcct amount hlt
  by_cases hseen : txId ∈ s.seenIds
  · simp [hseen]
  · by_cases hbad : (amount == 0 || fromAcct == toAcct || !hasAccount s.accounts fromAcct || !hasAccount s.accounts toAcct) = true
    · simp [hseen, hbad]
    · simp [hseen, hbad, hnone]

/-! #### Monotonicity & Uniqueness Helpers for Laws 3 & 4 -/

private theorem debitTxIds_append (a b : List LedgerOutput) :
    debitTxIds (a ++ b) = debitTxIds a ++ debitTxIds b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [debitTxIds, ih]

private theorem settledHoldIds_append (a b : List LedgerOutput) :
    settledHoldIds (a ++ b) = settledHoldIds a ++ settledHoldIds b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [settledHoldIds, ih]

private theorem ledgerStep_seen_mono (s : LedgerState) (cmd : LedgerCmd) :
    ∀ id ∈ s.seenIds, id ∈ (ledgerStep s cmd).1.seenIds := by
  intro id hid
  cases cmd with
  | transfer txId fromAcct toAcct amount =>
    unfold ledgerStep
    by_cases h1 : txId ∈ s.seenIds
    · simp [h1, hid]
    · by_cases h2 : (amount == 0 || fromAcct == toAcct || !hasAccount s.accounts fromAcct || !hasAccount s.accounts toAcct) = true
      · simp [h1, h2, hid]
      · cases hdeb : debitAccount s.accounts fromAcct amount <;> simp [h1, h2, hdeb, hid]
  | hold txId fromAcct toAcct amount =>
    unfold ledgerStep
    by_cases h1 : txId ∈ s.seenIds
    · simp [h1, hid]
    · by_cases h2 : (amount == 0 || fromAcct == toAcct || !hasAccount s.accounts fromAcct || !hasAccount s.accounts toAcct) = true
      · simp [h1, h2, hid]
      · cases hdeb : debitAccount s.accounts fromAcct amount <;> simp [h1, h2, hdeb, hid]
  | postHold holdId =>
    unfold ledgerStep
    cases htake : takeHold s.pending holdId <;> simp [htake, hid]
  | voidHold holdId =>
    unfold ledgerStep
    cases htake : takeHold s.pending holdId <;> simp [htake, hid]
  | openAccount acctId =>
    unfold ledgerStep
    by_cases hex : hasAccount s.accounts acctId = true <;> simp [hex, hid]

private theorem ledgerStep_not_pending_preserved (s : LedgerState) (cmd : LedgerCmd) (hid : TxId)
    (hseen : hid ∈ s.seenIds) (hnotp : hid ∉ s.pending.map (·.holdId)) :
    hid ∉ (ledgerStep s cmd).1.pending.map (·.holdId) := by
  cases cmd with
  | transfer txId fromAcct toAcct amount =>
    unfold ledgerStep
    by_cases h1 : txId ∈ s.seenIds
    · simp [h1, hnotp]
    · by_cases h2 : (amount == 0 || fromAcct == toAcct || !hasAccount s.accounts fromAcct || !hasAccount s.accounts toAcct) = true
      · simp [h1, h2, hnotp]
      · cases hdeb : debitAccount s.accounts fromAcct amount <;> simp [h1, h2, hdeb, hnotp]
  | hold txId fromAcct toAcct amount =>
    unfold ledgerStep
    by_cases h1 : txId ∈ s.seenIds
    · simp [h1, hnotp]
    · by_cases h2 : (amount == 0 || fromAcct == toAcct || !hasAccount s.accounts fromAcct || !hasAccount s.accounts toAcct) = true
      · simp [h1, h2, hnotp]
      · cases hdeb : debitAccount s.accounts fromAcct amount with
        | none => simp [h1, h2, hdeb, hnotp]
        | some accts' =>
          simp only [h1, h2, hdeb, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons, not_or]
          exact ⟨fun heq => h1 (heq ▸ hseen), hnotp⟩
  | postHold holdId =>
    unfold ledgerStep
    cases htake : takeHold s.pending holdId with
    | none => simp [htake, hnotp]
    | some res =>
      rcases res with ⟨h, restHolds⟩
      simp only [htake]
      intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hx, hxeq⟩
      have hsub := (takeHold_mem s.pending restHolds holdId h htake).2
      exact hnotp (List.mem_map.mpr ⟨x, hsub x hx, hxeq⟩)
  | voidHold holdId =>
    unfold ledgerStep
    cases htake : takeHold s.pending holdId with
    | none => simp [htake, hnotp]
    | some res =>
      rcases res with ⟨h, restHolds⟩
      simp only [htake]
      intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hx, hxeq⟩
      have hsub := (takeHold_mem s.pending restHolds holdId h htake).2
      exact hnotp (List.mem_map.mpr ⟨x, hsub x hx, hxeq⟩)
  | openAccount acctId =>
    unfold ledgerStep
    by_cases hex : hasAccount s.accounts acctId = true <;> simp [hex, hnotp]

private theorem ledger_runList_debits (s : LedgerState) (cmds : List LedgerCmd) :
    (debitTxIds (ledgerMachine.runList s cmds).2).Nodup ∧
    ∀ id ∈ debitTxIds (ledgerMachine.runList s cmds).2, id ∉ s.seenIds := by
  induction cmds generalizing s with
  | nil => simp [Machine.runList, debitTxIds]
  | cons cmd rest ih =>
    simp only [Machine.runList, debitTxIds_append]
    let stepRes := ledgerMachine.step s cmd
    have hmono := ledgerStep_seen_mono s cmd
    rcases ih stepRes.1 with ⟨hndRest, hfreshRest⟩
    have hstep : (debitTxIds stepRes.2).Nodup ∧
        (∀ id ∈ debitTxIds stepRes.2, id ∉ s.seenIds ∧ id ∈ stepRes.1.seenIds) := by
      change (debitTxIds (ledgerStep s cmd).2).Nodup ∧
        (∀ id ∈ debitTxIds (ledgerStep s cmd).2, id ∉ s.seenIds ∧ id ∈ (ledgerStep s cmd).1.seenIds)
      cases cmd with
      | transfer txId fromAcct toAcct amount =>
        unfold ledgerStep
        by_cases h1 : txId ∈ s.seenIds
        · simp [h1, debitTxIds]
        · by_cases h2 : (amount == 0 || fromAcct == toAcct || !hasAccount s.accounts fromAcct || !hasAccount s.accounts toAcct) = true
          · simp [h1, h2, debitTxIds]
          · cases hdeb : debitAccount s.accounts fromAcct amount with
            | none => simp [h1, h2, hdeb, debitTxIds]
            | some accts' => simp [h1, h2, hdeb, debitTxIds]
      | hold txId fromAcct toAcct amount =>
        unfold ledgerStep
        by_cases h1 : txId ∈ s.seenIds
        · simp [h1, debitTxIds]
        · by_cases h2 : (amount == 0 || fromAcct == toAcct || !hasAccount s.accounts fromAcct || !hasAccount s.accounts toAcct) = true
          · simp [h1, h2, debitTxIds]
          · cases hdeb : debitAccount s.accounts fromAcct amount with
            | none => simp [h1, h2, hdeb, debitTxIds]
            | some accts' => simp [h1, h2, hdeb, debitTxIds]
      | postHold holdId =>
        unfold ledgerStep
        cases htake : takeHold s.pending holdId <;> simp [htake, debitTxIds]
      | voidHold holdId =>
        unfold ledgerStep
        cases htake : takeHold s.pending holdId <;> simp [htake, debitTxIds]
      | openAccount acctId =>
        unfold ledgerStep
        by_cases hex : hasAccount s.accounts acctId = true <;> simp [hex, debitTxIds]
    constructor
    · rw [List.nodup_append]
      refine ⟨hstep.1, hndRest, fun a ha b hb hab => ?_⟩
      subst hab
      exact hfreshRest a hb (hstep.2 a ha).2
    · intro id hid
      rcases List.mem_append.mp hid with h1 | h2
      · exact (hstep.2 id h1).1
      · intro hInS
        exact hfreshRest id h2 (hmono id hInS)

/-- Law 3: No transaction ID can ever debit funds twice across any trace. -/
theorem ledger_idempotent_debits (cmds : List LedgerCmd) :
    (debitTxIds (ledgerMachine.trace cmds).2).Nodup :=
  (ledger_runList_debits initialLedgerState cmds).1

private theorem ledger_runList_settled (s : LedgerState) (hInv : LedgerInv s) (cmds : List LedgerCmd) :
    (settledHoldIds (ledgerMachine.runList s cmds).2).Nodup ∧
    ∀ hid ∈ settledHoldIds (ledgerMachine.runList s cmds).2,
      hid ∉ s.seenIds ∨ hid ∈ s.pending.map (·.holdId) := by
  induction cmds generalizing s with
  | nil => simp [Machine.runList, settledHoldIds]
  | cons cmd rest ih =>
    simp only [Machine.runList, settledHoldIds_append]
    let s' := (ledgerMachine.step s cmd).1
    let outs := (ledgerMachine.step s cmd).2
    have hInv' : LedgerInv s' := ledger_inv.step s cmd hInv
    rcases ih s' hInv' with ⟨hndRest, hRestCond⟩
    have hstep : (settledHoldIds outs).Nodup ∧
        (∀ hid ∈ settledHoldIds outs,
          hid ∈ s.pending.map (·.holdId) ∧ hid ∈ s'.seenIds ∧ hid ∉ s'.pending.map (·.holdId)) := by
      change (settledHoldIds (ledgerStep s cmd).2).Nodup ∧
        (∀ hid ∈ settledHoldIds (ledgerStep s cmd).2,
          hid ∈ s.pending.map (·.holdId) ∧ hid ∈ (ledgerStep s cmd).1.seenIds ∧
          hid ∉ (ledgerStep s cmd).1.pending.map (·.holdId))
      cases cmd with
      | transfer txId fromAcct toAcct amount =>
        unfold ledgerStep
        by_cases h1 : txId ∈ s.seenIds
        · simp [h1, settledHoldIds]
        · by_cases h2 : (amount == 0 || fromAcct == toAcct || !hasAccount s.accounts fromAcct || !hasAccount s.accounts toAcct) = true
          · simp [h1, h2, settledHoldIds]
          · cases hdeb : debitAccount s.accounts fromAcct amount <;> simp [h1, h2, hdeb, settledHoldIds]
      | hold txId fromAcct toAcct amount =>
        unfold ledgerStep
        by_cases h1 : txId ∈ s.seenIds
        · simp [h1, settledHoldIds]
        · by_cases h2 : (amount == 0 || fromAcct == toAcct || !hasAccount s.accounts fromAcct || !hasAccount s.accounts toAcct) = true
          · simp [h1, h2, settledHoldIds]
          · cases hdeb : debitAccount s.accounts fromAcct amount <;> simp [h1, h2, hdeb, settledHoldIds]
      | postHold holdId =>
        unfold ledgerStep
        cases htake : takeHold s.pending holdId with
        | none => simp [htake, settledHoldIds]
        | some res =>
          rcases res with ⟨h, restHolds⟩
          have hidEq := takeHold_found_id s.pending restHolds holdId h htake
          have hMem := (takeHold_mem s.pending restHolds holdId h htake).1
          have hNotIn := (takeHold_nodup s.pending restHolds holdId h hInv.pending_nodup htake).2
          simp only [htake, settledHoldIds, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_self, true_and, List.mem_singleton]
          intro hid heq
          subst heq
          refine ⟨List.mem_map.mpr ⟨h, hMem, rfl⟩, hInv.pending_seen h hMem, ?_⟩
          rw [hidEq]; exact hNotIn
      | voidHold holdId =>
        unfold ledgerStep
        cases htake : takeHold s.pending holdId with
        | none => simp [htake, settledHoldIds]
        | some res =>
          rcases res with ⟨h, restHolds⟩
          have hidEq := takeHold_found_id s.pending restHolds holdId h htake
          have hMem := (takeHold_mem s.pending restHolds holdId h htake).1
          have hNotIn := (takeHold_nodup s.pending restHolds holdId h hInv.pending_nodup htake).2
          simp only [htake, settledHoldIds, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_self, true_and, List.mem_singleton]
          intro hid heq
          subst heq
          refine ⟨List.mem_map.mpr ⟨h, hMem, rfl⟩, hInv.pending_seen h hMem, ?_⟩
          rw [hidEq]; exact hNotIn
      | openAccount acctId =>
        unfold ledgerStep
        by_cases hex : hasAccount s.accounts acctId = true <;> simp [hex, settledHoldIds]
    constructor
    · rw [List.nodup_append]
      refine ⟨hstep.1, hndRest, fun a ha b hb hab => ?_⟩
      subst hab
      rcases hstep.2 a ha with ⟨_, hSeen', hNotP'⟩
      rcases hRestCond a hb with hNotSeen' | hInP'
      · exact hNotSeen' hSeen'
      · exact hNotP' hInP'
    · intro hid hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact Or.inr (hstep.2 hid h1).1
      · by_cases hSeenS : hid ∈ s.seenIds
        · by_cases hInPS : hid ∈ s.pending.map (·.holdId)
          · exact Or.inr hInPS
          · exfalso
            have hSeenS' := ledgerStep_seen_mono s cmd hid hSeenS
            have hNotPS' := ledgerStep_not_pending_preserved s cmd hid hSeenS hInPS
            rcases hRestCond hid h2 with hNotSeen' | hInP'
            · exact hNotSeen' hSeenS'
            · exact hNotPS' hInP'
        · exact Or.inl hSeenS

/-- Law 4: Every two-phase pending hold can be posted or voided at most once. -/
theorem ledger_pending_settled_at_most_once (cmds : List LedgerCmd) :
    (settledHoldIds (ledgerMachine.trace cmds).2).Nodup :=
  (ledger_runList_settled initialLedgerState ledger_inv.init cmds).1

/-- Law 5: Command conservation — every command yields exactly one output event. -/
theorem ledger_conserves_commands :
    Conserves ledgerMachine (fun _ => 1) (fun _ => 0) (fun _ => 1) where
  step_conserves := fun s cmd => by
    change 0 + 1 = 0 + listWeight (fun _ => 1) (ledgerStep s cmd).2
    cases cmd with
    | transfer txId fromAcct toAcct amount =>
      unfold ledgerStep
      by_cases h1 : txId ∈ s.seenIds
      · simp [h1]
      · by_cases h2 : (amount == 0 || fromAcct == toAcct || !hasAccount s.accounts fromAcct || !hasAccount s.accounts toAcct) = true
        · simp [h1, h2]
        · cases hdeb : debitAccount s.accounts fromAcct amount <;> simp [h1, h2, hdeb]
    | hold txId fromAcct toAcct amount =>
      unfold ledgerStep
      by_cases h1 : txId ∈ s.seenIds
      · simp [h1]
      · by_cases h2 : (amount == 0 || fromAcct == toAcct || !hasAccount s.accounts fromAcct || !hasAccount s.accounts toAcct) = true
        · simp [h1, h2]
        · cases hdeb : debitAccount s.accounts fromAcct amount <;> simp [h1, h2, hdeb]
    | postHold holdId =>
      unfold ledgerStep
      cases htake : takeHold s.pending holdId <;> simp [htake]
    | voidHold holdId =>
      unfold ledgerStep
      cases htake : takeHold s.pending holdId <;> simp [htake]
    | openAccount acctId =>
      unfold ledgerStep
      by_cases hex : hasAccount s.accounts acctId = true <;> simp [hex]

/-! ### Wire Codec Round-Trip Proofs (`decode (encode s) = some s`) -/

theorem decodeAccts_encodeAccts (accts : List (AccountId × Nat)) (tail : List Nat) :
    decodeAccts accts.length (encodeAccts accts ++ tail) = some (accts, tail) := by
  induction accts with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp [encodeAccts, decodeAccts, ih]

theorem decodeHolds_encodeHolds (holds : List PendingHold) (tail : List Nat) :
    decodeHolds holds.length (encodeHolds holds ++ tail) = some (holds, tail) := by
  induction holds with
  | nil => rfl
  | cons h rest ih =>
    rcases h with ⟨hid, f, t, amt⟩
    simp [encodeHolds, decodeHolds, ih]

theorem decodeNats_self (xs tail : List Nat) :
    decodeNats xs.length (xs ++ tail) = some (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [decodeNats, ih]

/-- Lossless wire round-trip proof for external Postgres/Kafka storage checkpoints. -/
theorem ledgerWire_roundtrip (s : LedgerState) :
    decodeLedgerWire (encodeLedgerWire s) = some s := by
  rcases s with ⟨accts, holds, seen⟩
  unfold encodeLedgerWire decodeLedgerWire
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [decodeAccts_encodeAccts]
  dsimp only
  rw [decodeHolds_encodeHolds]
  dsimp only
  have hseen := decodeNats_self seen []
  rw [List.append_nil] at hseen
  rw [hseen]

/-- Certified lossless codec between `LedgerState` and wire format `List Nat`. -/
def ledgerWireCodec : VerifiedCodec LedgerState WireBlob where
  encode    := encodeLedgerWire
  decode    := decodeLedgerWire
  roundtrip := ledgerWire_roundtrip

/-! ### Runtime Checkpoint Validator Soundness (`checkLedgerState s = true → LedgerInv s`) -/

theorem noDupNats_sound (xs : List Nat) (h : noDupNats xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    simp only [noDupNats, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hnotany, hrest⟩
    refine List.nodup_cons.mpr ⟨?_, ih hrest⟩
    intro hmem
    have hany : rest.any (· == x) = true := List.any_eq_true.mpr ⟨x, hmem, beq_self_eq_true x⟩
    rw [hany] at hnotany
    cases hnotany

theorem checkLedgerState_sound (s : LedgerState) (h : checkLedgerState s = true) :
    LedgerInv s := by
  unfold checkLedgerState at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hmoney, hholds⟩, hnd⟩
  refine {
    money_eq := hmoney
    pending_valid_accts := fun hd hhd => (hholds hd hhd).1
    pending_seen := fun hd hhd => by
      have h' := (hholds hd hhd).2
      simp only [List.any_eq_true, beq_iff_eq] at h'
      rcases h' with ⟨x, hx, heq⟩
      exact heq ▸ hx
    pending_nodup := noDupNats_sound _ hnd
  }

/-! ### Crash-Resilient Lifted Ledger Machine & Theorems -/

/-- Crash-resilient double-entry ledger communicating with an external Postgres/Kafka storage client. -/
def crashResilientLedger :
    Machine (CrashInput LedgerCmd WireBlob) (CrashOutput LedgerOutput WireBlob) :=
  crashLift ledgerMachine ledgerWireCodec checkLedgerState

/-- Crash-safe money conservation: holds across arbitrary sequences of transfers, holds,
    unexpected crashes, log restores, and external Postgres/Kafka checkpoint restores. -/
theorem ledger_crash_safe_conservation (events : List (CrashInput LedgerCmd WireBlob)) :
    ledgerTotalMoney (crashResilientLedger.trace events).1.ram = initialSupply := by
  have hInv := (crashLift_invariant (m := ledgerMachine) ledgerWireCodec checkLedgerState ledger_inv checkLedgerState_sound).holds_trace events
  exact hInv.1.money_eq

/-- Recovery isolation: while recovering from a crash, no domain ledger event can be emitted. -/
theorem ledger_no_output_while_recovering
    (cs : CrashState LedgerState WireBlob) (cmd : LedgerCmd)
    (hrec : cs.status = .recovering) :
    crashDomainOutputs (crashResilientLedger.step cs (.domain cmd)).2 = [] :=
  crashLift_no_domain_output_while_recovering ledgerMachine ledgerWireCodec checkLedgerState cs cmd hrec

/-- Crash followed by storage log replay restores the exact pre-crash ledger state. -/
theorem ledger_crash_then_restore_eq (s : LedgerState) :
    let cs : CrashState LedgerState WireBlob :=
      { status := .ready, ram := s, durable := some (ledgerWireCodec.encode s) }
    let csCrashed := (crashResilientLedger.step cs .crash).1
    let csRestored := (crashResilientLedger.step csCrashed .restoreFromLog).1
    csRestored = cs :=
  crashLift_crash_then_restore_eq ledgerMachine ledgerWireCodec checkLedgerState s

/-! ### Contract Witness (Discharges `Spec.lean`) -/

/-- Certified witness proving `ledgerMachine` and `crashResilientLedger` satisfy `VerifiedLedger`. -/
def verifiedLedger : VerifiedLedger where
  ledger := ledgerMachine
  codec := ledgerWireCodec
  validate := checkLedgerState
  crashLedger := crashResilientLedger
  totalMoney := ledgerTotalMoney
  crashMoney := fun cs => ledgerTotalMoney cs.ram
  accountBal := fun s id => balanceOf s.accounts id
  global_conservation := ledger_global_conservation
  crash_safe_conservation := ledger_crash_safe_conservation
  codec_roundtrip := ledgerWire_roundtrip
  no_overdraft_transfer := ledger_no_overdraft_transfer
  no_overdraft_hold := ledger_no_overdraft_hold
  idempotent_debits := ledger_idempotent_debits
  pending_settled_at_most_once := ledger_pending_settled_at_most_once
  conserves_commands := ledger_conserves_commands

end Examples.DoubleEntryLedger
