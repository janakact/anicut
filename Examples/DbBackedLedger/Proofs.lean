import Examples.DbBackedLedger.Pipeline

/-!
# PostgreSQL-Backed Ledger — Formal Proofs (`Proofs.lean`)

Discharges every law of `VerifiedDbLedger` in `Examples.DbBackedLedger.Spec`
universally over ANY external `pg : LedgerTrustedDb`:
1. `dbLedger_conservation` — PostgreSQL total balance invariant across all traces
2. `dbLedger_no_overdraft` — overdrafts rejected without mutating PostgreSQL
3. `dbLedger_query_above_sound` & `dbLedger_query_faithful` — read-query pushdown proofs
4. `dbLedger_busy_blocks_concurrent` — async TOCTOU race guard
-/

namespace Examples.DbBackedLedger

open Integration.Core

/-! ### Helper Lemma: Preserving Key Universe Under Atomic Two-Account Transfer -/

private theorem applyDbOps_transfer_keys
    (m : AccountId → Option Nat) (keys : List AccountId)
    (fromAcct toAcct b1 b2 amt : Nat)
    (hdom : ∀ k v, m k = some v → k ∈ keys)
    (h1 : m fromAcct = some b1) (h2 : m toAcct = some b2) :
    ∀ k v, applyDbOps m [.put fromAcct (b1 - amt), .put toAcct (b2 + amt)] k = some v → k ∈ keys := by
  intro k v hkv
  simp only [applyDbOps] at hkv
  by_cases hk2 : k = toAcct
  · subst hk2; exact hdom k b2 h2
  · simp only [hk2, ↓reduceIte] at hkv
    by_cases hk1 : k = fromAcct
    · subst hk1; exact hdom k b1 h1
    · simp only [hk1, ↓reduceIte] at hkv
      exact hdom k v hkv

/-! ### Core Inductive Invariant on `connectDb 2 dbLedgerApp pg` -/

/-- State invariant over `(appState, pgState)`: app returns to idle after every
    logical command, all DB keys stay within `keys`, and PostgreSQL's total balance
    equals `targetSum`. -/
def DbLedgerInv (pg : LedgerTrustedDb) (keys : List AccountId) (targetSum : Nat)
    (st : DbLedgerState × pg.db.State) : Prop :=
  st.1 = none ∧
  (∀ k v, pg.model st.2 k = some v → k ∈ keys) ∧
  dbSumOver (pg.model st.2) keys = targetSum

theorem dbLedger_inv (pg : LedgerTrustedDb) (keys : List AccountId)
    (hnd : keys.Nodup)
    (hdomInit : ∀ k v, pg.model pg.db.init k = some v → k ∈ keys) :
    Invariant (connectDb 2 dbLedgerApp pg)
      (DbLedgerInv pg keys (dbSumOver (pg.model pg.db.init) keys)) where
  init := ⟨rfl, hdomInit, rfl⟩
  step := fun st cmd hInv => by
    rcases st with ⟨sa, sd⟩
    rcases hInv with ⟨rfl, hdom, hsum⟩
    dsimp only at hdom hsum
    cases cmd with
    | transfer fromAcct toAcct amount =>
      by_cases hbad : (amount == 0 || fromAcct == toAcct) = true
      · simp [connectDb, dbLedgerApp, dbLedgerStep, hbad, partitionSum, resolveDb,
          DbLedgerInv, hsum]
        exact hdom
      · have hne : fromAcct ≠ toAcct := by
          intro heq
          subst heq
          simp at hbad
        simp only [connectDb, dbLedgerApp, dbLedgerStep, hbad, Bool.false_eq_true, ↓reduceIte,
          partitionSum, resolveDb, pg.getPair_spec, List.map_cons, List.map_nil,
          Machine.runList, List.nil_append, List.append_nil]
        cases h1 : pg.model sd fromAcct with
        | none =>
          simp [partitionSum, resolveDb, DbLedgerInv, hsum]
          exact hdom
        | some b1 =>
          cases h2 : pg.model sd toAcct with
          | none =>
            simp [partitionSum, resolveDb, DbLedgerInv, hsum]
            exact hdom
          | some b2 =>
            by_cases hle : amount ≤ b1
            · simp only [hle, ↓reduceIte, partitionSum]
              rcases pg.tx_spec sd [.put fromAcct (b1 - amount), .put toAcct (b2 + amount)] with
                ⟨sd', htxStep, htxModel⟩
              simp only [htxStep, List.map_cons, List.map_nil, Machine.runList, dbLedgerStep,
                partitionSum, resolveDb, List.append_nil]
              refine ⟨rfl, ?_, ?_⟩
              · rw [htxModel]
                exact applyDbOps_transfer_keys (pg.model sd) keys fromAcct toAcct b1 b2 amount hdom h1 h2
              · rw [htxModel]
                have hcons := dbSumOver_transfer (pg.model sd) keys fromAcct toAcct b1 b2 amount
                  hnd (hdom fromAcct b1 h1) (hdom toAcct b2 h2) hne h1 h2 hle
                omega
            · simp [hle, partitionSum, resolveDb, DbLedgerInv, hsum]
              exact hdom
    | queryBalanceAbove minBal =>
      rcases pg.query_spec sd (.balanceAbove minBal) with ⟨rs, hqStep, _⟩
      simp [connectDb, dbLedgerApp, dbLedgerStep, partitionSum, resolveDb, hqStep,
        Machine.runList, DbLedgerInv, hsum]
      exact hdom
    | queryAllAccounts =>
      rcases pg.query_spec sd .allAccounts with ⟨rs, hqStep, _⟩
      simp [connectDb, dbLedgerApp, dbLedgerStep, partitionSum, resolveDb, hqStep,
        Machine.runList, DbLedgerInv, hsum]
      exact hdom

/-! ### Discharging the Frozen Laws of `Spec.lean` -/

/-- Law 1: External PostgreSQL balance conservation across all traces. -/
theorem dbLedger_conservation (pg : LedgerTrustedDb) (keys : List AccountId)
    (hnd : keys.Nodup)
    (hdomInit : ∀ k v, pg.model pg.db.init k = some v → k ∈ keys)
    (cmds : List DbLedgerCmd) :
    dbSumOver (pg.model ((connectDb 2 dbLedgerApp pg).trace cmds).1.2) keys =
      dbSumOver (pg.model pg.db.init) keys :=
  ((dbLedger_inv pg keys hnd hdomInit).holds_trace cmds).2.2

/-- Law 2: No overdraft on external PostgreSQL. -/
theorem dbLedger_no_overdraft (pg : LedgerTrustedDb) (sd : pg.db.State)
    (fromAcct toAcct amount bal : Nat)
    (hbal : pg.model sd fromAcct = some bal)
    (hlt : bal < amount) :
    let res := (connectDb 2 dbLedgerApp pg).step (dbLedgerApp.init, sd) (.transfer fromAcct toAcct amount)
    DbLedgerOut.transferPosted fromAcct toAcct amount ∉ res.2 ∧
    pg.model res.1.2 = pg.model sd := by
  have hnotle : ¬(amount ≤ bal) := by omega
  by_cases hbad : (amount == 0 || fromAcct == toAcct) = true
  · simp [connectDb, dbLedgerApp, dbLedgerStep, hbad, partitionSum, resolveDb]
  · simp only [connectDb, dbLedgerApp, dbLedgerStep, hbad, Bool.false_eq_true, ↓reduceIte,
      partitionSum, resolveDb, pg.getPair_spec, hbal, List.map_cons, List.map_nil,
      Machine.runList, List.nil_append, List.append_nil]
    cases h2 : pg.model sd toAcct with
    | none =>
      simp [partitionSum, resolveDb]
    | some b2 =>
      simp [hnotle, partitionSum, resolveDb]

/-- Helper idle-state invariant (independent of account key list). -/
private theorem dbLedger_idle_inv (pg : LedgerTrustedDb) :
    Invariant (connectDb 2 dbLedgerApp pg) (fun st => st.1 = none) where
  init := rfl
  step := fun st cmd hIdle => by
    rcases st with ⟨sa, sd⟩
    dsimp only at hIdle
    subst hIdle
    cases cmd with
    | transfer fromAcct toAcct amount =>
      by_cases hbad : (amount == 0 || fromAcct == toAcct) = true
      · simp [connectDb, dbLedgerApp, dbLedgerStep, hbad, partitionSum, resolveDb]
      · simp only [connectDb, dbLedgerApp, dbLedgerStep, hbad, Bool.false_eq_true, ↓reduceIte,
          partitionSum, resolveDb, pg.getPair_spec, List.map_cons, List.map_nil,
          Machine.runList, List.nil_append, List.append_nil]
        cases pg.model sd fromAcct with
        | none => simp [partitionSum, resolveDb]
        | some b1 =>
          cases pg.model sd toAcct with
          | none => simp [partitionSum, resolveDb]
          | some b2 =>
            by_cases hle : amount ≤ b1
            · simp only [hle, ↓reduceIte, partitionSum]
              rcases pg.tx_spec sd [.put fromAcct (b1 - amount), .put toAcct (b2 + amount)] with
                ⟨sd', htxStep, _⟩
              simp [htxStep, Machine.runList, dbLedgerStep, partitionSum, resolveDb]
            · simp [hle, partitionSum, resolveDb]
    | queryBalanceAbove minBal =>
      rcases pg.query_spec sd (.balanceAbove minBal) with ⟨rs, hqStep, _⟩
      simp [connectDb, dbLedgerApp, dbLedgerStep, partitionSum, resolveDb, hqStep, Machine.runList]
    | queryAllAccounts =>
      rcases pg.query_spec sd .allAccounts with ⟨rs, hqStep, _⟩
      simp [connectDb, dbLedgerApp, dbLedgerStep, partitionSum, resolveDb, hqStep, Machine.runList]

/-- Law 3a (Read-Query Pushdown Soundness): every row emitted by `queryResult (.balanceAbove minBal)`
    across ANY trace satisfies `minBal ≤ balance`. -/
theorem dbLedger_query_above_sound (pg : LedgerTrustedDb) (cmds : List DbLedgerCmd)
    (minBal : Nat) (rows : List (AccountId × Nat))
    (hmem : DbLedgerOut.queryResult (.balanceAbove minBal) rows ∈ ((connectDb 2 dbLedgerApp pg).trace cmds).2) :
    ∀ kv ∈ rows, minBal ≤ kv.2 := by
  have hOut : OutputPred (connectDb 2 dbLedgerApp pg) (fun st => st.1 = none)
      (fun o => ∀ m rs, o = .queryResult (.balanceAbove m) rs → ∀ kv ∈ rs, m ≤ kv.2) := {
    inv := dbLedger_idle_inv pg
    step_out := fun st cmd hIdle o ho => by
      rcases st with ⟨sa, sd⟩
      dsimp only at hIdle
      subst hIdle
      intro m rs heq kv hkv
      cases cmd with
      | transfer fromAcct toAcct amount =>
        by_cases hbad : (amount == 0 || fromAcct == toAcct) = true
        · simp [connectDb, dbLedgerApp, dbLedgerStep, hbad, partitionSum, resolveDb] at ho
          subst ho; cases heq
        · simp only [connectDb, dbLedgerApp, dbLedgerStep, hbad, Bool.false_eq_true, ↓reduceIte,
            partitionSum, resolveDb, pg.getPair_spec, List.map_cons, List.map_nil,
            Machine.runList, List.nil_append, List.append_nil] at ho
          cases h1 : pg.model sd fromAcct with
          | none =>
            simp [h1, partitionSum, resolveDb] at ho
            subst ho; cases heq
          | some b1 =>
            cases h2 : pg.model sd toAcct with
            | none =>
              simp [h1, h2, partitionSum, resolveDb] at ho
              subst ho; cases heq
            | some b2 =>
              by_cases hle : amount ≤ b1
              · simp only [h1, h2, hle, ↓reduceIte, partitionSum] at ho
                rcases pg.tx_spec sd [.put fromAcct (b1 - amount), .put toAcct (b2 + amount)] with
                  ⟨sd', htxStep, _⟩
                simp [htxStep, Machine.runList, dbLedgerStep, partitionSum, resolveDb] at ho
                subst ho; cases heq
              · simp [h1, h2, hle, partitionSum, resolveDb] at ho
                subst ho; cases heq
      | queryBalanceAbove qMin =>
        rcases pg.query_spec sd (.balanceAbove qMin) with ⟨qRows, hqStep, hqSpec⟩
        simp [connectDb, dbLedgerApp, dbLedgerStep, partitionSum, resolveDb, hqStep,
          Machine.runList] at ho
        subst ho
        cases heq
        have hpred := (hqSpec kv).mp hkv
        simp [evalLedgerSqlQuery] at hpred
        exact hpred.2
      | queryAllAccounts =>
        rcases pg.query_spec sd .allAccounts with ⟨qRows, hqStep, _⟩
        simp [connectDb, dbLedgerApp, dbLedgerStep, partitionSum, resolveDb, hqStep,
          Machine.runList] at ho
        subst ho; cases heq
  }
  exact hOut.trace cmds _ hmem minBal rows rfl

/-- Law 3b (Read-Query Faithfulness): `queryBalanceAbove` pushes down to PostgreSQL and
    returns all and only accounts matching `minBal ≤ balance` without mutating DB state. -/
theorem dbLedger_query_faithful (pg : LedgerTrustedDb) (sd : pg.db.State) (minBal : Nat) :
    ∃ rows,
      (connectDb 2 dbLedgerApp pg).step (dbLedgerApp.init, sd) (.queryBalanceAbove minBal) =
        ((dbLedgerApp.init, sd), [.queryResult (.balanceAbove minBal) rows]) ∧
      (∀ kv, kv ∈ rows ↔ pg.model sd kv.1 = some kv.2 ∧ minBal ≤ kv.2) := by
  rcases pg.query_spec sd (.balanceAbove minBal) with ⟨rs, hqStep, hqSpec⟩
  refine ⟨rs, ?_, ?_⟩
  · simp [connectDb, dbLedgerApp, dbLedgerStep, partitionSum, resolveDb, hqStep, Machine.runList]
  · intro kv
    have h := hqSpec kv
    simp [evalLedgerSqlQuery] at h
    exact h

/-- Law 4 (TOCTOU Guard): while awaiting a PostgreSQL reply, concurrent commands are
    rejected as `busy` with zero DB queries emitted and no state change. -/
theorem dbLedger_busy_blocks_concurrent (s : DbLedgerState) (cmd : DbLedgerCmd)
    (hb : dbLedgerIsBusy s = true) :
    (dbLedgerApp.step s (Sum.inl cmd)).1 = s ∧
    (partitionSum (dbLedgerApp.step s (Sum.inl cmd)).2).2 = [] := by
  cases s with
  | none => simp [dbLedgerIsBusy] at hb
  | some p => simp [dbLedgerApp, dbLedgerStep, partitionSum]

/-! ### Contract Witness (Discharges `Spec.lean`) -/

/-- Certified witness proving `dbLedgerApp` satisfies every law of `VerifiedDbLedger`. -/
def verifiedDbLedger : VerifiedDbLedger where
  app := dbLedgerApp
  isBusy := dbLedgerIsBusy
  db_conservation := dbLedger_conservation
  db_no_overdraft := dbLedger_no_overdraft
  db_query_above_sound := dbLedger_query_above_sound
  db_query_faithful := dbLedger_query_faithful
  db_busy_blocks_concurrent := dbLedger_busy_blocks_concurrent

end Examples.DbBackedLedger
