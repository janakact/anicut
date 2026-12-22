import Anicut.Core.Machine
import Anicut.Core.DbPort

/-!
# Versioned Assume-Guarantee Database Contract (`Anicut/Distributed/VersionedDb.lean`)

Extends the assume-guarantee `DbPort` pattern (`Anicut/Core/DbPort.lean`) with four
capabilities required by distributed, offline-first backends (e.g., multi-register retail POS):

1. **Batch Reads (`getMany`):** Read an arbitrary list of keys in a single DB round-trip.
2. **Optimistic Concurrency (`putIfVersion`):** Atomic Compare-And-Swap (CAS) transactions
   replacing coarse global busy locks with safe concurrent execution and conflict detection.
3. **Incremental Sync Cursors (`querySince`):** Monotonic change-log cursor allowing offline
   clients to pull only records mutated since their last sync.
4. **Signed Accounting Compatibility:** Composes cleanly with `dbIntSumOver` in `DbPort.lean`
   for signed inventory deltas (oversell variance) and customer credit/debit balances.

`Anicut/Core/DbPort.lean` remains untouched so all existing `TrustedDb` contracts
(including `Examples/DbBackedLedger`) stay 100% backward compatible.
-/

namespace Anicut.Distributed

open Anicut.Core

/-- Versioned row entry stored in the external database model. -/
structure VersionedRow (V : Type) where
  val : V
  ver : Nat
  deriving Repr, DecidableEq

/-- Atomic write operation inside a versioned SQL transaction. -/
inductive SyncDbOp (K V : Type) where
  | put          (key : K) (val : V)
  | putIfVersion (key : K) (expectedVer : Nat) (val : V)
  deriving Repr, DecidableEq

/-- Typed requests emitted on the versioned database port. -/
inductive SyncDbQuery (K V Q : Type) where
  | get        (key : K)
  | getMany    (keys : List K)
  | tx         (ops : List (SyncDbOp K V))
  | query      (q : Q)
  | querySince (sinceCursor : Nat)
  deriving Repr, DecidableEq

/-- Typed responses returned by the external PostgreSQL adapter. -/
inductive SyncDbResult (K V : Type) where
  | found     (entry : Option (VersionedRow V))
  | foundMany (entries : List (K × Option (VersionedRow V)))
  | committed (ok : Bool) (nextCursor : Nat)
  | rows      (entries : List (K × V))
  | deltas    (nextCursor : Nat) (entries : List (K × VersionedRow V))
  deriving Repr, DecidableEq

/-- Pure check whether all `putIfVersion` preconditions hold against the current DB snapshot. -/
def checkSyncDbOps {K V : Type} [DecidableEq K]
    (m : K → Option (VersionedRow V)) : List (SyncDbOp K V) → Bool
  | [] => true
  | .put k v :: rest =>
    let nextVer := match m k with | some r => r.ver + 1 | none => 1
    checkSyncDbOps (fun k' => if k' = k then some ⟨v, nextVer⟩ else m k') rest
  | .putIfVersion k expVer v :: rest =>
    let curVer := match m k with | some r => r.ver | none => 0
    if curVer == expVer then
      checkSyncDbOps (fun k' => if k' = k then some ⟨v, curVer + 1⟩ else m k') rest
    else
      false

/-- Pure functional semantics of applying a validated batch of versioned DB writes. -/
def applySyncDbOps {K V : Type} [DecidableEq K]
    (m : K → Option (VersionedRow V)) : List (SyncDbOp K V) → (K → Option (VersionedRow V))
  | [] => m
  | .put k v :: rest =>
    let nextVer := match m k with | some r => r.ver + 1 | none => 1
    applySyncDbOps (fun k' => if k' = k then some ⟨v, nextVer⟩ else m k') rest
  | .putIfVersion k _ v :: rest =>
    let nextVer := match m k with | some r => r.ver + 1 | none => 1
    applySyncDbOps (fun k' => if k' = k then some ⟨v, nextVer⟩ else m k') rest

/-- Extract the underlying value map `K → Option V` from a versioned DB snapshot. -/
def stripVersions {K V : Type} (m : K → Option (VersionedRow V)) : K → Option V :=
  fun k => (m k).map VersionedRow.val

/--
Formal Assume-Guarantee contract for a versioned, sync-capable external database (e.g. PostgreSQL).

Every distributed theorem quantifies universally over `∀ (pg : TrustedVersionedDb K V Q evalQuery)`
and holds for ANY database engine honoring:
- `get_spec` / `getMany_spec`: exact read-your-writes for single and batched key reads
- `tx_cas_spec`: all-or-nothing atomic CAS transactions (committing iff `checkSyncDbOps` holds,
  advancing `cursor`, and leaving state completely unchanged on version conflict)
- `query_spec`: faithful SQL predicate pushdown
- `querySince_spec`: sound incremental delta pull returning mutated entries since `sinceCursor`
-/
structure TrustedVersionedDb (K V Q : Type) [DecidableEq K] (evalQuery : Q → K → V → Bool) where
  db         : Machine (SyncDbQuery K V Q) (SyncDbResult K V)
  model      : db.State → (K → Option (VersionedRow V))
  cursor     : db.State → Nat
  updatedAt  : db.State → K → Nat

  get_spec : ∀ s k,
    db.step s (.get k) = (s, [.found (model s k)])

  getMany_spec : ∀ s ks,
    db.step s (.getMany ks) = (s, [.foundMany (ks.map fun k => (k, model s k))])

  tx_cas_spec : ∀ s ops,
    if checkSyncDbOps (model s) ops = true then
      ∃ s',
        db.step s (.tx ops) = (s', [.committed true (cursor s')]) ∧
        model s' = applySyncDbOps (model s) ops ∧
        cursor s < cursor s'
    else
      db.step s (.tx ops) = (s, [.committed false (cursor s)])

  query_spec : ∀ s q,
    ∃ rs, db.step s (.query q) = (s, [.rows rs]) ∧
          (∀ kv, kv ∈ rs ↔ stripVersions (model s) kv.1 = some kv.2 ∧ evalQuery q kv.1 kv.2 = true)

  querySince_spec : ∀ s sinceCursor,
    ∃ ds, db.step s (.querySince sinceCursor) = (s, [.deltas (cursor s) ds]) ∧
          (∀ entry, entry ∈ ds →
            model s entry.1 = some entry.2 ∧ sinceCursor < updatedAt s entry.1)

/-- Resolve up to `fuel` synchronous versioned-DB request/reply hops between `app` and `pg.db`. -/
def resolveVersionedDb {AppIn AppOut K V Q : Type} [DecidableEq K] {evalQ : Q → K → V → Bool}
    (app : Machine (AppIn ⊕ SyncDbResult K V) (AppOut ⊕ SyncDbQuery K V Q))
    (pg  : TrustedVersionedDb K V Q evalQ) :
    Nat → app.State → pg.db.State → List (SyncDbQuery K V Q) →
    app.State × pg.db.State × List AppOut
  | 0, sa, sd, _ => (sa, sd, [])
  | _ + 1, sa, sd, [] => (sa, sd, [])
  | fuel + 1, sa, sd, q :: qs =>
    let (sd1, resps) := pg.db.step sd q
    let (sa1, outs1) := app.runList sa (resps.map Sum.inr)
    let (appOuts1, moreQs) := partitionSum outs1
    let (sa2, sd2, appOuts2) := resolveVersionedDb app pg fuel sa1 sd1 (qs ++ moreQs)
    (sa2, sd2, appOuts1 ++ appOuts2)

/-- Compose an application machine with ANY `pg : TrustedVersionedDb`. -/
def connectVersionedDb {AppIn AppOut K V Q : Type} [DecidableEq K] {evalQ : Q → K → V → Bool}
    (maxHops : Nat)
    (app : Machine (AppIn ⊕ SyncDbResult K V) (AppOut ⊕ SyncDbQuery K V Q))
    (pg  : TrustedVersionedDb K V Q evalQ) :
    Machine AppIn AppOut where
  State := app.State × pg.db.State
  init  := (app.init, pg.db.init)
  step  := fun (sa, sd) input =>
    let (sa1, outs0) := app.step sa (Sum.inl input)
    let (appOuts0, queries0) := partitionSum outs0
    let (sa2, sd2, appOuts1) := resolveVersionedDb app pg maxHops sa1 sd queries0
    ((sa2, sd2), appOuts0 ++ appOuts1)

/-! ### Reusable Theorems for Versioned Transactions & Signed Conservation -/

/-- A conflicting optimistic CAS transaction leaves the external database completely unchanged. -/
theorem cas_conflict_preserves_state {K V Q : Type} [DecidableEq K] {evalQ : Q → K → V → Bool}
    (pg : TrustedVersionedDb K V Q evalQ) (s : pg.db.State) (ops : List (SyncDbOp K V))
    (hConflict : checkSyncDbOps (pg.model s) ops = false) :
    pg.db.step s (.tx ops) = (s, [.committed false (pg.cursor s)]) := by
  have h := pg.tx_cas_spec s ops
  simpa [hConflict] using h

/-- `stripVersions` commutes cleanly with applying a single `put` or `putIfVersion`. -/
theorem stripVersions_update {K V : Type} [DecidableEq K]
    (m : K → Option (VersionedRow V)) (k : K) (v : V) (ver : Nat) :
    stripVersions (fun x => if x = k then some ⟨v, ver⟩ else m x) =
      (fun x => if x = k then some v else stripVersions m x) := by
  funext x
  by_cases h : x = k <;> simp [stripVersions, h]

/-- Applying a two-key versioned transfer preserves `dbIntSumOver` over `stripVersions`. -/
theorem versioned_int_transfer_conserves {K : Type} [DecidableEq K]
    (m : K → Option (VersionedRow Int)) (ks : List K) (k1 k2 : K) (b1 b2 delta : Int)
    (hnd : ks.Nodup) (hk1 : k1 ∈ ks) (hk2 : k2 ∈ ks) (hne : k1 ≠ k2)
    (hb1 : stripVersions m k1 = some b1) (hb2 : stripVersions m k2 = some b2) :
    dbIntSumOver (stripVersions (applySyncDbOps m [.put k1 (b1 - delta), .put k2 (b2 + delta)])) ks =
      dbIntSumOver (stripVersions m) ks := by
  let m1 : K → Option Int := fun x => if x = k1 then some (b1 - delta) else stripVersions m x
  let m2 : K → Option Int := fun x => if x = k2 then some (b2 + delta) else m1 x
  have hEq : dbIntSumOver (stripVersions (applySyncDbOps m [.put k1 (b1 - delta), .put k2 (b2 + delta)])) ks =
      dbIntSumOver m2 ks := by
    apply dbIntSumOver_congr
    intro x _
    by_cases hx2 : x = k2
    · subst hx2; simp [applySyncDbOps, stripVersions, m2]
    · by_cases hx1 : x = k1
      · subst hx1; simp [applySyncDbOps, stripVersions, m2, m1, hx2]
      · simp [applySyncDbOps, stripVersions, m2, m1, hx2, hx1]
  rw [hEq]
  have hm1_k2 : m1 k2 = some b2 := by
    simp [m1, Ne.symm hne, hb2]
  have s1 := dbIntSumOver_update (stripVersions m) ks k1 b1 (b1 - delta) hnd hk1 hb1
  have s2 := dbIntSumOver_update m1 ks k2 b2 (b2 + delta) hnd hk2 hm1_k2
  change dbIntSumOver m1 ks + b1 = dbIntSumOver (stripVersions m) ks + (b1 - delta) at s1
  change dbIntSumOver m2 ks + b2 = dbIntSumOver m1 ks + (b2 + delta) at s2
  omega

end Anicut.Distributed
