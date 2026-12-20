import Integration.Core.Machine
import Integration.Core.DbPort

/-!
# PostgreSQL-Backed Ledger (`DbQuery → DbResult`) — Frozen Specification (`Spec.lean`)

**FROZEN SPECIFICATION.** Models a double-entry ledger that stores **zero account
balances in Lean RAM** — all account storage and filtered read queries are pushed
into an external trusted PostgreSQL database (`TrustedDb`) over a typed
`DbQuery → DbResult` port.

Every implementation discharging `VerifiedDbLedger` guarantees, universally for
ANY external PostgreSQL instance `pg : TrustedDb`:
1. **External DB Conservation:** total balance across all PostgreSQL accounts is
   strictly invariant across every transfer and read query.
2. **No Overdraft:** transfers exceeding the PostgreSQL balance never commit and
   leave PostgreSQL unchanged.
3. **Read-Query Pushdown Soundness & Faithfulness:** pushed-down `balanceAbove`
   read queries return only accounts with `balance ≥ minBal`, matching exact
   PostgreSQL state.
4. **TOCTOU Concurrency Guard:** while awaiting a PostgreSQL reply, concurrent
   client commands are rejected as `busy` without issuing a second `DbQuery`.
-/

namespace Examples.DbBackedLedger

open Integration.Core

abbrev AccountId := Nat

/-- Concrete SQL read queries pushed directly into PostgreSQL (`WHERE` clauses). -/
inductive LedgerSqlQuery where
  | allAccounts
  | balanceAbove (minBal : Nat)
  deriving Repr, DecidableEq

/-- Mathematical meaning of each pushed-down SQL query predicate. -/
def evalLedgerSqlQuery : LedgerSqlQuery → AccountId → Nat → Bool
  | .allAccounts,        _, _   => true
  | .balanceAbove minBal, _, bal => decide (minBal ≤ bal)

/-- Client commands accepted by the DB-backed ledger. -/
inductive DbLedgerCmd where
  | transfer          (fromAcct toAcct amount : Nat)
  | queryBalanceAbove (minBal : Nat)
  | queryAllAccounts
  deriving Repr, DecidableEq

/-- Client-facing responses emitted by the DB-backed ledger. -/
inductive DbLedgerOut where
  | transferPosted   (fromAcct toAcct amount : Nat)
  | transferRejected (reason : String)
  | queryResult      (q : LedgerSqlQuery) (rows : List (AccountId × Nat))
  | busy             (detail : String)
  deriving Repr, DecidableEq

abbrev LedgerDbQuery  := DbQuery AccountId Nat LedgerSqlQuery
abbrev LedgerDbResult := DbResult AccountId Nat
abbrev LedgerTrustedDb := TrustedDb AccountId Nat LedgerSqlQuery evalLedgerSqlQuery

/--
Frozen verification contract for a PostgreSQL-backed ledger using `DbPort`.
All laws quantify universally over ANY `pg : LedgerTrustedDb`.
-/
structure VerifiedDbLedger where
  app    : Machine (DbLedgerCmd ⊕ LedgerDbResult) (DbLedgerOut ⊕ LedgerDbQuery)
  isBusy : app.State → Bool

  /-- Law 1: External PostgreSQL balance conservation across all traces. -/
  db_conservation :
    ∀ (pg : LedgerTrustedDb) (keys : List AccountId),
      keys.Nodup →
      (∀ k v, pg.model pg.db.init k = some v → k ∈ keys) →
      ∀ (cmds : List DbLedgerCmd),
        dbSumOver (pg.model ((connectDb 2 app pg).trace cmds).1.2) keys =
          dbSumOver (pg.model pg.db.init) keys

  /-- Law 2: No overdraft — if PostgreSQL balance `< amount`, transfer never posts
      and PostgreSQL state is unchanged. -/
  db_no_overdraft :
    ∀ (pg : LedgerTrustedDb) (sd : pg.db.State) (fromAcct toAcct amount bal : Nat),
      pg.model sd fromAcct = some bal →
      bal < amount →
      let res := (connectDb 2 app pg).step (app.init, sd) (.transfer fromAcct toAcct amount)
      DbLedgerOut.transferPosted fromAcct toAcct amount ∉ res.2 ∧
      pg.model res.1.2 = pg.model sd

  /-- Law 3a (Read-Query Pushdown Soundness across all traces): every row returned
      by `queryResult (.balanceAbove minBal)` has `minBal ≤ balance`. -/
  db_query_above_sound :
    ∀ (pg : LedgerTrustedDb) (cmds : List DbLedgerCmd) (minBal : Nat) (rows : List (AccountId × Nat)),
      DbLedgerOut.queryResult (.balanceAbove minBal) rows ∈ ((connectDb 2 app pg).trace cmds).2 →
      ∀ kv ∈ rows, minBal ≤ kv.2

  /-- Law 3b (Read-Query Faithfulness): running a query returns the exact matching
      PostgreSQL rows without mutating DB state. -/
  db_query_faithful :
    ∀ (pg : LedgerTrustedDb) (sd : pg.db.State) (minBal : Nat),
      ∃ rows,
        (connectDb 2 app pg).step (app.init, sd) (.queryBalanceAbove minBal) =
          ((app.init, sd), [.queryResult (.balanceAbove minBal) rows]) ∧
        (∀ kv, kv ∈ rows ↔ pg.model sd kv.1 = some kv.2 ∧ minBal ≤ kv.2)

  /-- Law 4 (TOCTOU Guard): while awaiting a PostgreSQL reply, incoming commands
      are rejected as `busy` with zero DB queries emitted and no state change. -/
  db_busy_blocks_concurrent :
    ∀ (s : app.State) (cmd : DbLedgerCmd),
      isBusy s = true →
      (app.step s (Sum.inl cmd)).1 = s ∧
      (partitionSum (app.step s (Sum.inl cmd)).2).2 = []

end Examples.DbBackedLedger
