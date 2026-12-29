import Anicut.Core.Machine
import Anicut.Core.DbPort
import Anicut.Core.SchemaEvolution
import Anicut.Distributed.VersionedDb

/-!
# Schema-Versioned Assume-Guarantee External Database Port (`Anicut/Distributed/SchemaVersionedDb.lean`)

Extends `Anicut/Distributed/VersionedDb.lean` (`TrustedVersionedDb`) with **persisted schema
versioning** (`PRAGMA user_version`, `schema_migrations`, IndexedDB `DB_VERSION`) and
**atomic transactional schema migrations**, without modifying `DbPort.lean` or `VersionedDb.lean`.

Key Guarantees:
1. **Strict Version Gating (`version_gate_spec`):** Normal reads/writes tagged with `reqVer`
   are rejected with zero mutation (`[.versionMismatch reqVer (schemaVersion s)]`) whenever
   `reqVer ≠ schemaVersion s` — outdated or unmigrated binaries can never read corrupted rows
   or mutate the database.
2. **Atomic Transactional Migration (`migrate_spec`):** `.migrate vFrom vTo mig` executes
   all-or-nothing, transforming every stored row via `mig` while preserving every key's presence
   and optimistic concurrency version (`VersionedRow.ver`).
3. **Wrong-Version Migration Safety (`migrate_wrong_version_spec`):** Attempting `.migrate`
   from a mismatched `vFrom ≠ schemaVersion s` leaves the database completely untouched.
4. **Conservation Across DB Migration (`migrate_conserves_dbSumOver`, `migrate_conserves_dbIntSumOver`):**
   If a balance/inventory weight function commutes with `mig`, total conserved sums across all
   tracked keys are mathematically identical before and after the migration!

Zero `sorry`, standard Lean axioms only.
-/

namespace Anicut.Distributed

open Anicut.Core

/-- Transport a `VersionedRow` along a schema-version equality proof. -/
def castVersionedRow {Schema : Nat → Type} {v1 v2 : Nat} (h : v1 = v2)
    (r : VersionedRow (Schema v1)) : VersionedRow (Schema v2) :=
  h ▸ r

@[simp] theorem castVersionedRow_rfl {Schema : Nat → Type} {v : Nat}
    (r : VersionedRow (Schema v)) :
    castVersionedRow (rfl : v = v) r = r := rfl

/-- Typed requests emitted on the schema-versioned database port. -/
inductive SchemaDbQuery
    (K : Type) (Schema : Nat → Type) (Q : Nat → Type) where
  | getSchemaVersion
  | atVersion (reqVer : Nat) (op : SyncDbQuery K (Schema reqVer) (Q reqVer))
  | migrate   (vFrom vTo : Nat) (mig : Schema vFrom → Schema vTo)

/-- Typed responses returned by the external schema-versioned database adapter. -/
inductive SchemaDbResult (K : Type) (Schema : Nat → Type) where
  | schemaVersion   (ver : Nat)
  | atVersion       (ver : Nat) (res : SyncDbResult K (Schema ver))
  | migrated        (ok : Bool) (newVer : Nat)
  | versionMismatch (reqVer actualVer : Nat)

/--
Formal Assume-Guarantee contract for a schema-versioned external database
(e.g. PostgreSQL, SQLite `PRAGMA user_version`, IndexedDB `DB_VERSION`).
-/
structure TrustedSchemaDb
    (K : Type) [DecidableEq K]
    (Schema : Nat → Type)
    (Q : Nat → Type)
    (evalQuery : ∀ {v : Nat}, Q v → K → Schema v → Bool) where
  db            : Machine (SchemaDbQuery K Schema Q) (SchemaDbResult K Schema)
  schemaVersion : db.State → Nat
  model         : (s : db.State) → (K → Option (VersionedRow (Schema (schemaVersion s))))
  cursor        : db.State → Nat
  updatedAt     : db.State → K → Nat

  /-- Reading the persisted schema version is pure and returns `schemaVersion s`. -/
  getSchemaVersion_spec : ∀ s,
    db.step s .getSchemaVersion = (s, [.schemaVersion (schemaVersion s)])

  /-- Normal reads/writes are strictly gated: rejected with zero mutation if `reqVer ≠ schemaVersion s`. -/
  version_gate_spec : ∀ s reqVer op,
    reqVer ≠ schemaVersion s →
    db.step s (.atVersion reqVer op) = (s, [.versionMismatch reqVer (schemaVersion s)])

  /-- Matching-version single-key read returns the exact stored row. -/
  atVersion_get_spec : ∀ s reqVer (hv : schemaVersion s = reqVer) k,
    db.step s (.atVersion reqVer (.get k)) =
      (s, [.atVersion reqVer (.found ((model s k).map (castVersionedRow hv)))])

  /-- Matching-version batched key read returns every requested key's row. -/
  atVersion_getMany_spec : ∀ s reqVer (hv : schemaVersion s = reqVer) ks,
    db.step s (.atVersion reqVer (.getMany ks)) =
      (s, [.atVersion reqVer (.foundMany (ks.map fun k => (k, (model s k).map (castVersionedRow hv))))])

  /-- Matching-version atomic CAS transaction. -/
  atVersion_tx_cas_spec : ∀ s reqVer (hv : schemaVersion s = reqVer) ops,
    let curMap : K → Option (VersionedRow (Schema reqVer)) :=
      fun k => (model s k).map (castVersionedRow hv)
    if checkSyncDbOps curMap ops = true then
      ∃ s', ∃ (hv' : schemaVersion s' = reqVer),
        db.step s (.atVersion reqVer (.tx ops)) = (s', [.atVersion reqVer (.committed true (cursor s'))]) ∧
        (fun k => (model s' k).map (castVersionedRow hv')) = applySyncDbOps curMap ops ∧
        cursor s < cursor s'
    else
      db.step s (.atVersion reqVer (.tx ops)) = (s, [.atVersion reqVer (.committed false (cursor s))])

  /-- Matching-version faithful read-query pushdown. -/
  atVersion_query_spec : ∀ s reqVer (hv : schemaVersion s = reqVer) (q : Q reqVer),
    let curMap : K → Option (VersionedRow (Schema reqVer)) :=
      fun k => (model s k).map (castVersionedRow hv)
    ∃ rs,
      db.step s (.atVersion reqVer (.query q)) = (s, [.atVersion reqVer (.rows rs)]) ∧
      (∀ kv, kv ∈ rs ↔ stripVersions curMap kv.1 = some kv.2 ∧ evalQuery q kv.1 kv.2 = true)

  /-- Matching-version incremental delta pull since `sinceCursor`. -/
  atVersion_querySince_spec : ∀ s reqVer (hv : schemaVersion s = reqVer) sinceCursor,
    let curMap : K → Option (VersionedRow (Schema reqVer)) :=
      fun k => (model s k).map (castVersionedRow hv)
    ∃ ds,
      db.step s (.atVersion reqVer (.querySince sinceCursor)) =
        (s, [.atVersion reqVer (.deltas (cursor s) ds)]) ∧
      (∀ entry, entry ∈ ds →
        curMap entry.1 = some entry.2 ∧ sinceCursor < updatedAt s entry.1)

  /-- Atomic transactional schema migration from `vFrom` to `vTo`: all-or-nothing, zero dropped keys! -/
  migrate_spec : ∀ (s : db.State) (vFrom vTo : Nat)
      (mig : Schema vFrom → Schema vTo)
      (hv : schemaVersion s = vFrom),
    ∃ s', ∃ (hv' : schemaVersion s' = vTo),
      db.step s (.migrate vFrom vTo mig) = (s', [.migrated true vTo]) ∧
      (∀ k, (model s' k).isSome ↔ (model s k).isSome) ∧
      (∀ k row, model s k = some row →
        ∃ row', model s' k = some row' ∧
          (hv' ▸ row'.val) = mig (hv ▸ row.val) ∧
          row'.ver = row.ver)

  /-- Atomic failure safety: migrating from the wrong `vFrom` leaves DB state completely untouched. -/
  migrate_wrong_version_spec : ∀ (s : db.State) (vFrom vTo : Nat)
      (mig : Schema vFrom → Schema vTo),
    schemaVersion s ≠ vFrom →
    db.step s (.migrate vFrom vTo mig) = (s, [.migrated false (schemaVersion s)])

/-- Resolve up to `fuel` synchronous schema-versioned DB request/reply hops between `app` and `pg.db`. -/
def resolveSchemaDb
    {AppIn AppOut K : Type} [DecidableEq K]
    {Schema : Nat → Type} {Q : Nat → Type}
    {evalQ : ∀ {v : Nat}, Q v → K → Schema v → Bool}
    (app : Machine (AppIn ⊕ SchemaDbResult K Schema) (AppOut ⊕ SchemaDbQuery K Schema Q))
    (pg  : TrustedSchemaDb K Schema Q evalQ) :
    Nat → app.State → pg.db.State → List (SchemaDbQuery K Schema Q) →
    app.State × pg.db.State × List AppOut
  | 0, sa, sd, _ => (sa, sd, [])
  | _ + 1, sa, sd, [] => (sa, sd, [])
  | fuel + 1, sa, sd, q :: qs =>
    let (sd1, resps) := pg.db.step sd q
    let (sa1, outs1) := app.runList sa (resps.map Sum.inr)
    let (appOuts1, moreQs) := partitionSum outs1
    let (sa2, sd2, appOuts2) := resolveSchemaDb app pg fuel sa1 sd1 (qs ++ moreQs)
    (sa2, sd2, appOuts1 ++ appOuts2)

/-- Compose an application machine with ANY `pg : TrustedSchemaDb`. -/
def connectSchemaDb
    {AppIn AppOut K : Type} [DecidableEq K]
    {Schema : Nat → Type} {Q : Nat → Type}
    {evalQ : ∀ {v : Nat}, Q v → K → Schema v → Bool}
    (maxHops : Nat)
    (app : Machine (AppIn ⊕ SchemaDbResult K Schema) (AppOut ⊕ SchemaDbQuery K Schema Q))
    (pg  : TrustedSchemaDb K Schema Q evalQ) :
    Machine AppIn AppOut where
  State := app.State × pg.db.State
  init  := (app.init, pg.db.init)
  step  := fun (sa, sd) input =>
    let (sa1, outs0) := app.step sa (Sum.inl input)
    let (appOuts0, queries0) := partitionSum outs0
    let (sa2, sd2, appOuts1) := resolveSchemaDb app pg maxHops sa1 sd queries0
    ((sa2, sd2), appOuts0 ++ appOuts1)

/-! ### Reusable Schema-Migration Safety & Conservation Theorems -/

/-- Project a schema-versioned DB snapshot at known version `v` through a `Nat` measure `μ`. -/
def schemaDbMeasureNat
    {K : Type} [DecidableEq K] {Schema : Nat → Type} {Q : Nat → Type}
    {evalQ : ∀ {v : Nat}, Q v → K → Schema v → Bool}
    (pg : TrustedSchemaDb K Schema Q evalQ)
    (s : pg.db.State) {v : Nat} (hv : pg.schemaVersion s = v)
    (μ : Schema v → Nat) : K → Option Nat :=
  fun k => (pg.model s k).map (fun r => μ (hv ▸ r.val))

/-- Project a schema-versioned DB snapshot at known version `v` through a signed `Int` measure `μ`. -/
def schemaDbMeasureInt
    {K : Type} [DecidableEq K] {Schema : Nat → Type} {Q : Nat → Type}
    {evalQ : ∀ {v : Nat}, Q v → K → Schema v → Bool}
    (pg : TrustedSchemaDb K Schema Q evalQ)
    (s : pg.db.State) {v : Nat} (hv : pg.schemaVersion s = v)
    (μ : Schema v → Int) : K → Option Int :=
  fun k => (pg.model s k).map (fun r => μ (hv ▸ r.val))

/-- **Version-Mismatch Safety:** Mismatched binary version never mutates DB state. -/
theorem schemaDb_version_mismatch_noop
    {K : Type} [DecidableEq K] {Schema : Nat → Type} {Q : Nat → Type}
    {evalQ : ∀ {v : Nat}, Q v → K → Schema v → Bool}
    (pg : TrustedSchemaDb K Schema Q evalQ)
    (s : pg.db.State) (reqVer : Nat) (op : SyncDbQuery K (Schema reqVer) (Q reqVer))
    (hne : reqVer ≠ pg.schemaVersion s) :
    (pg.db.step s (.atVersion reqVer op)).1 = s := by
  rw [pg.version_gate_spec s reqVer op hne]

/-- **Atomic Failure Safety:** Wrong `vFrom` migration never mutates DB state. -/
theorem schemaDb_migrate_wrong_version_noop
    {K : Type} [DecidableEq K] {Schema : Nat → Type} {Q : Nat → Type}
    {evalQ : ∀ {v : Nat}, Q v → K → Schema v → Bool}
    (pg : TrustedSchemaDb K Schema Q evalQ)
    (s : pg.db.State) (vFrom vTo : Nat) (mig : Schema vFrom → Schema vTo)
    (hne : pg.schemaVersion s ≠ vFrom) :
    (pg.db.step s (.migrate vFrom vTo mig)).1 = s := by
  rw [pg.migrate_wrong_version_spec s vFrom vTo mig hne]

/--
**Zero-Row-Loss Theorem:**
Executing `.migrate vFrom vTo mig` preserves every stored key's presence, its optimistic
concurrency version (`ver`), and transforms its value via `mig`.
-/
theorem schemaDb_migrate_zero_row_loss
    {K : Type} [DecidableEq K] {Schema : Nat → Type} {Q : Nat → Type}
    {evalQ : ∀ {v : Nat}, Q v → K → Schema v → Bool}
    (pg : TrustedSchemaDb K Schema Q evalQ)
    (s : pg.db.State) (vFrom vTo : Nat) (mig : Schema vFrom → Schema vTo)
    (hv : pg.schemaVersion s = vFrom) :
    ∃ s', ∃ (hv' : pg.schemaVersion s' = vTo),
      pg.db.step s (.migrate vFrom vTo mig) = (s', [.migrated true vTo]) ∧
      (∀ k, (pg.model s' k).isSome ↔ (pg.model s k).isSome) ∧
      (∀ k row, pg.model s k = some row →
        ∃ row', pg.model s' k = some row' ∧
          (hv' ▸ row'.val) = mig (hv ▸ row.val) ∧
          row'.ver = row.ver) :=
  pg.migrate_spec s vFrom vTo mig hv

/--
**Conservation Across DB Migration (`Nat` balances):**
If `∀ v, μ2 (mig v) = μ1 v`, then `dbSumOver` across ANY list of tracked keys `ks`
is mathematically identical before and after `.migrate vFrom vTo mig`.
-/
theorem schemaDb_migrate_conserves_dbSumOver
    {K : Type} [DecidableEq K] {Schema : Nat → Type} {Q : Nat → Type}
    {evalQ : ∀ {v : Nat}, Q v → K → Schema v → Bool}
    (pg : TrustedSchemaDb K Schema Q evalQ)
    (s : pg.db.State) (vFrom vTo : Nat) (mig : Schema vFrom → Schema vTo)
    (hv : pg.schemaVersion s = vFrom)
    (μ1 : Schema vFrom → Nat) (μ2 : Schema vTo → Nat)
    (hPres : ∀ v : Schema vFrom, μ2 (mig v) = μ1 v)
    (ks : List K) :
    ∃ s', ∃ (hv' : pg.schemaVersion s' = vTo),
      pg.db.step s (.migrate vFrom vTo mig) = (s', [.migrated true vTo]) ∧
      dbSumOver (schemaDbMeasureNat pg s' hv' μ2) ks =
        dbSumOver (schemaDbMeasureNat pg s hv μ1) ks := by
  rcases pg.migrate_spec s vFrom vTo mig hv with ⟨s', hv', hstep, hKeys, hRows⟩
  refine ⟨s', hv', hstep, ?_⟩
  apply dbSumOver_congr
  intro k _
  unfold schemaDbMeasureNat
  cases hOld : pg.model s k with
  | none =>
    have hNewNone : pg.model s' k = none := by
      cases hNew : pg.model s' k with
      | none => rfl
      | some _ =>
        have hiff := hKeys k
        simp [hOld, hNew] at hiff
    simp [hNewNone]
  | some row =>
    rcases hRows k row hOld with ⟨row', hNew, hVal, _⟩
    simp [hNew, hVal, hPres]

/--
**Signed Conservation Across DB Migration (`Int` balances / inventory variance):**
If `∀ v, μ2 (mig v) = μ1 v`, then `dbIntSumOver` across ANY list of tracked keys `ks`
is mathematically identical before and after `.migrate vFrom vTo mig`.
-/
theorem schemaDb_migrate_conserves_dbIntSumOver
    {K : Type} [DecidableEq K] {Schema : Nat → Type} {Q : Nat → Type}
    {evalQ : ∀ {v : Nat}, Q v → K → Schema v → Bool}
    (pg : TrustedSchemaDb K Schema Q evalQ)
    (s : pg.db.State) (vFrom vTo : Nat) (mig : Schema vFrom → Schema vTo)
    (hv : pg.schemaVersion s = vFrom)
    (μ1 : Schema vFrom → Int) (μ2 : Schema vTo → Int)
    (hPres : ∀ v : Schema vFrom, μ2 (mig v) = μ1 v)
    (ks : List K) :
    ∃ s', ∃ (hv' : pg.schemaVersion s' = vTo),
      pg.db.step s (.migrate vFrom vTo mig) = (s', [.migrated true vTo]) ∧
      dbIntSumOver (schemaDbMeasureInt pg s' hv' μ2) ks =
        dbIntSumOver (schemaDbMeasureInt pg s hv μ1) ks := by
  rcases pg.migrate_spec s vFrom vTo mig hv with ⟨s', hv', hstep, hKeys, hRows⟩
  refine ⟨s', hv', hstep, ?_⟩
  apply dbIntSumOver_congr
  intro k _
  unfold schemaDbMeasureInt
  cases hOld : pg.model s k with
  | none =>
    have hNewNone : pg.model s' k = none := by
      cases hNew : pg.model s' k with
      | none => rfl
      | some _ =>
        have hiff := hKeys k
        simp [hOld, hNew] at hiff
    simp [hNewNone]
  | some row =>
    rcases hRows k row hOld with ⟨row', hNew, hVal, _⟩
    simp [hNew, hVal, hPres]

end Anicut.Distributed
