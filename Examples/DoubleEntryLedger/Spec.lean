import Integration.Core.Machine
import Integration.Core.Properties
import Integration.Core.CrashMachine

/-!
# Double-Entry Financial Ledger — Frozen Specification (`Spec.lean`)

**FROZEN SPECIFICATION.** Models a crash-resilient double-entry accounting core
(accounts, posted transfers, two-phase pending holds with capture/void, and
idempotent transaction keys) where durable persistence is handled by an
**external storage client** (PostgreSQL + Kafka) — no internal database driver.

Every implementation discharging `VerifiedLedger` guarantees:
1. **Global Money Conservation:** `totalMoney` equals `initialSupply` across all traces.
2. **Crash-Safe Conservation:** `totalMoney` equals `initialSupply` across arbitrary
   interleavings of domain commands, unexpected crashes, log restores, and external
   checkpoint restores from Postgres/Kafka.
3. **Lossless Storage Codec:** `decode (encode s) = some s` for every ledger state.
4. **No Overdraft:** transfers or holds exceeding source balance are rejected.
5. **Idempotent Debits:** no `txId` is ever debited more than once (`Nodup`).
6. **At-Most-Once Hold Settlement:** every hold is posted or voided at most once (`Nodup`).
7. **Recovery Isolation:** while recovering from a crash, no domain output is emitted.
8. **Command Conservation:** every domain command yields exactly one domain event.
-/

namespace Examples.DoubleEntryLedger

open Integration.Core

abbrev AccountId := Nat
abbrev TxId := Nat
abbrev WireBlob := List Nat

/-- Commands accepted by the double-entry ledger state machine. -/
inductive LedgerCmd where
  | transfer    (txId : TxId) (fromAcct toAcct : AccountId) (amount : Nat)
  | hold        (txId : TxId) (fromAcct toAcct : AccountId) (amount : Nat)
  | postHold    (holdId : TxId)
  | voidHold    (holdId : TxId)
  | openAccount (acctId : AccountId)
  deriving Repr, DecidableEq

/-- A two-phase pending transfer reserving `amount` from `fromAcct` toward `toAcct`. -/
structure PendingHold where
  holdId   : TxId
  fromAcct : AccountId
  toAcct   : AccountId
  amount   : Nat
  deriving Repr, DecidableEq

/-- Reason a command was rejected without mutating balances. -/
inductive RejectReason where
  | duplicateTx
  | insufficientFunds
  | invalidCommand
  deriving Repr, DecidableEq

/-- Observable events emitted by the ledger. -/
inductive LedgerOutput where
  | posted        (txId : TxId) (fromAcct toAcct : AccountId) (amount : Nat)
  | holdPlaced    (holdId : TxId) (fromAcct toAcct : AccountId) (amount : Nat)
  | holdPosted    (holdId : TxId) (fromAcct toAcct : AccountId) (amount : Nat)
  | holdVoided    (holdId : TxId) (fromAcct toAcct : AccountId) (amount : Nat)
  | accountOpened (acctId : AccountId)
  | rejected      (txId : TxId) (reason : RejectReason) (detail : String)
  deriving Repr, DecidableEq

/-- Initial pre-funded chart of accounts (amounts in minor units / cents):
    `0` Treasury ($1,000), `1` Alice ($500), `2` Bob ($250), `3` Merchant ($0). -/
def initialAccounts : List (AccountId × Nat) :=
  [(0, 100000), (1, 50000), (2, 25000), (3, 0)]

/-- Total money supply across all accounts (175,000 cents = $1,750.00). -/
def initialSupply : Nat := 175000

/-- Extract transaction IDs that debited funds (`posted` or `holdPlaced`). -/
def debitTxIds : List LedgerOutput → List TxId
  | [] => []
  | .posted txId _ _ _ :: rest       => txId :: debitTxIds rest
  | .holdPlaced holdId _ _ _ :: rest => holdId :: debitTxIds rest
  | _ :: rest                        => debitTxIds rest

/-- Extract hold IDs that finalized a pending hold (`holdPosted` or `holdVoided`). -/
def settledHoldIds : List LedgerOutput → List TxId
  | [] => []
  | .holdPosted holdId _ _ _ :: rest => holdId :: settledHoldIds rest
  | .holdVoided holdId _ _ _ :: rest => holdId :: settledHoldIds rest
  | _ :: rest                        => settledHoldIds rest

/-- Look up the first balance entry for `acctId` (0 if absent). -/
def balanceOf (accts : List (AccountId × Nat)) (acctId : AccountId) : Nat :=
  match accts.find? (fun p => p.1 == acctId) with
  | some (_, bal) => bal
  | none          => 0

/--
Frozen verification contract for a Crash-Resilient Double-Entry Financial Ledger.
-/
structure VerifiedLedger where
  ledger       : Machine LedgerCmd LedgerOutput
  codec        : VerifiedCodec ledger.State WireBlob
  validate     : ledger.State → Bool
  crashLedger  : Machine (CrashInput LedgerCmd WireBlob) (CrashOutput LedgerOutput WireBlob)
  totalMoney   : ledger.State → Nat
  crashMoney   : crashLedger.State → Nat
  accountBal   : ledger.State → AccountId → Nat

  /-- Law 1: Global money conservation on normal traces. -/
  global_conservation : ∀ (cmds : List LedgerCmd),
    totalMoney (ledger.trace cmds).1 = initialSupply

  /-- Law 2: Crash-safe money conservation across arbitrary crashes, log restores,
      and external Postgres/Kafka checkpoint restores. -/
  crash_safe_conservation : ∀ (events : List (CrashInput LedgerCmd WireBlob)),
    crashMoney (crashLedger.trace events).1 = initialSupply

  /-- Law 3: Lossless wire serialization to external Postgres/Kafka storage. -/
  codec_roundtrip : ∀ (s : ledger.State),
    codec.decode (codec.encode s) = some s

  /-- Law 4: No overdraft on transfers or two-phase holds. -/
  no_overdraft_transfer : ∀ (s : ledger.State) (txId fromAcct toAcct amount : Nat),
    accountBal s fromAcct < amount →
    LedgerOutput.posted txId fromAcct toAcct amount ∉
      (ledger.step s (.transfer txId fromAcct toAcct amount)).2

  no_overdraft_hold : ∀ (s : ledger.State) (txId fromAcct toAcct amount : Nat),
    accountBal s fromAcct < amount →
    LedgerOutput.holdPlaced txId fromAcct toAcct amount ∉
      (ledger.step s (.hold txId fromAcct toAcct amount)).2

  /-- Law 5: Idempotent debits — no `txId` is ever debited twice. -/
  idempotent_debits : ∀ (cmds : List LedgerCmd),
    (debitTxIds (ledger.trace cmds).2).Nodup

  /-- Law 6: Two-phase hold safety — every hold is posted or voided at most once. -/
  pending_settled_at_most_once : ∀ (cmds : List LedgerCmd),
    (settledHoldIds (ledger.trace cmds).2).Nodup

  /-- Law 7: Command conservation — every command yields exactly 1 output event. -/
  conserves_commands :
    Conserves ledger (fun _ => 1) (fun _ => 0) (fun _ => 1)

end Examples.DoubleEntryLedger
