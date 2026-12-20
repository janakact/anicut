import Examples.DbBackedLedger.Spec

/-!
# PostgreSQL-Backed Ledger — Implementation (`Pipeline.lean`)

Stores **zero account balances in Lean RAM**. Volatile RAM holds only the
single in-flight DB request context (`Option PendingDbOp`), preventing TOCTOU
races while delegating all account storage and SQL `WHERE` read queries to the
external PostgreSQL + Kafka client via `DbQuery` / `DbResult`.
-/

namespace Examples.DbBackedLedger

open Integration.Core

/-- Tiny volatile RAM state: only tracks whether a single DB round-trip is in flight. -/
inductive PendingDbOp where
  | awaitingBalances (fromAcct toAcct amount : Nat)
  | awaitingCommit   (fromAcct toAcct amount : Nat)
  | awaitingQuery    (q : LedgerSqlQuery)
  deriving Repr, DecidableEq

abbrev DbLedgerState := Option PendingDbOp

def dbLedgerStep (s : DbLedgerState) (ev : DbLedgerCmd ⊕ LedgerDbResult) :
    DbLedgerState × List (DbLedgerOut ⊕ LedgerDbQuery) :=
  match ev with
  | .inl cmd =>
    match s with
    | some _ =>
      -- TOCTOU guard: refuse concurrent commands while awaiting PostgreSQL reply
      (s, [.inl (.busy "awaiting PostgreSQL reply for in-flight operation")])
    | none =>
      match cmd with
      | .transfer fromAcct toAcct amount =>
        if amount == 0 || fromAcct == toAcct then
          (none, [.inl (.transferRejected "amount must be > 0 and accounts distinct")])
        else
          (some (.awaitingBalances fromAcct toAcct amount),
           [.inr (.getPair fromAcct toAcct)])
      | .queryBalanceAbove minBal =>
        (some (.awaitingQuery (.balanceAbove minBal)),
         [.inr (.query (.balanceAbove minBal))])
      | .queryAllAccounts =>
        (some (.awaitingQuery .allAccounts),
         [.inr (.query .allAccounts)])

  | .inr dbResp =>
    match s, dbResp with
    | some (.awaitingBalances fromAcct toAcct amount), .foundPair (some b1) (some b2) =>
      if amount ≤ b1 then
        (some (.awaitingCommit fromAcct toAcct amount),
         [.inr (.tx [.put fromAcct (b1 - amount), .put toAcct (b2 + amount)])])
      else
        (none, [.inl (.transferRejected "insufficient funds in PostgreSQL")])
    | some (.awaitingBalances _ _ _), .foundPair _ _ =>
      (none, [.inl (.transferRejected "source or destination account not found")])
    | some (.awaitingCommit fromAcct toAcct amount), .committed true =>
      (none, [.inl (.transferPosted fromAcct toAcct amount)])
    | some (.awaitingCommit _ _ _), .committed false =>
      (none, [.inl (.transferRejected "PostgreSQL transaction aborted")])
    | some (.awaitingQuery q), .rows rs =>
      (none, [.inl (.queryResult q rs)])
    | _, _ =>
      -- Unexpected/out-of-phase DB response: safely reset to idle
      (none, [])

/-- Pure Lean application machine (compiled to Rust; zero DB code inside Lean). -/
def dbLedgerApp : Machine (DbLedgerCmd ⊕ LedgerDbResult) (DbLedgerOut ⊕ LedgerDbQuery) where
  State := DbLedgerState
  init  := none
  step  := dbLedgerStep

def dbLedgerIsBusy (s : DbLedgerState) : Bool :=
  s.isSome

end Examples.DbBackedLedger
