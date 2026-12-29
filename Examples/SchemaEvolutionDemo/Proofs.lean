import Examples.SchemaEvolutionDemo.Spec
import Examples.SchemaEvolutionDemo.Pipeline

/-!
# Formally Verified Schema Evolution Reference Example — Proofs (`Proofs.lean`)

Discharges every theorem in `VerifiedSchemaEvolutionDemo` with **zero `sorry`** and
**standard Lean axioms only**.
-/

namespace Examples.SchemaEvolutionDemo

open Anicut.Core
open Anicut.Patterns
open Anicut.Distributed

/-- Strictly lossless additive migration `v1 → v2` adding `supplierId := none`. -/
def itemMigrationV1ToV2 : LosslessMigration CatalogItemV1 CatalogItemV2 where
  up        := upV1ToV2
  down      := downV2ToV1
  roundtrip := fun x => by cases x; rfl
  impacts   := [.added "supplierId" "default none"]

/-- Explicitly audited lossy migration `v2 → v3` dropping deprecated `legacyTaxCode`. -/
def itemMigrationV2ToV3 : AuditedMigration CatalogItemV2 CatalogItemV3 KeptCatalogItem where
  up             := upV2ToV3
  projectOld     := projectV2Kept
  projectNew     := projectV3Kept
  impacts        := [.dropped "legacyTaxCode" "replaced by taxGroupId"]
  preserves_kept := fun x => by cases x; rfl

/-- Stronger isolation witness: `legacyTaxCode` has zero side-effect on any `v3` field. -/
theorem itemMigrationV2ToV3_loss_contained : itemMigrationV2ToV3.IsLossContained := by
  intro x y h
  cases x
  cases y
  simp [itemMigrationV2ToV3, projectV2Kept] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩
  rfl

/-- Multi-hop schema registry covering the active sliding window `[v1 .. v3]`. -/
def catalogSchemaRegistry : SchemaRegistry CatalogSchema 1 3 where
  hRange := by decide
  stepMig v hlo hhi :=
    match v, hlo, hhi with
    | 1, _, _ => .lossless itemMigrationV1ToV2
    | 2, _, _ => .audited itemMigrationV2ToV3
    | 0, hlo, _ => absurd hlo (by decide)
    | n + 3, _, hhi => absurd hhi (by omega)

/-- Multi-version `VersionedCodec` supporting cold restarts from `v1`, `v2`, or `v3` checkpoints. -/
def catalogVersionedCodec : VersionedCodec CatalogSchema 1 3 (List Int) :=
  VersionedCodec.ofRegistry catalogSchemaRegistry fun v hlo hhi =>
    match v, hlo, hhi with
    | 1, _, _ => codecV1
    | 2, _, _ => codecV2
    | 3, _, _ => codecV3Item
    | 0, hlo, _ => absurd hlo (by decide)
    | n + 4, _, hhi => absurd hhi (by omega)

/-- Machine upgrade `v1 → v2` proving step commutation for all `CmdV1` actions. -/
def catalogUpgradeV1ToV2 : MachineUpgrade catalogMachineV1 catalogMachineV2 where
  migrateState  := upV1ToV2
  upcastInput   := upcastCmdV1ToV2
  upcastOutput  := fun o => o
  init_compat   := rfl
  step_commutes := fun s1 cmd => by
    cases cmd <;> simp [catalogMachineV1, catalogMachineV2, upV1ToV2, upcastCmdV1ToV2]

/-- Event-log replay commutation: replaying a `v1` journal on `v2` matches migrating the `v1` snapshot. -/
theorem catalog_v1_to_v2_replay (xs : List CmdV1) :
    (catalogMachineV2.trace (xs.map catalogUpgradeV1ToV2.upcastInput)).1 =
      catalogUpgradeV1ToV2.migrateState (catalogMachineV1.trace xs).1 :=
  catalogUpgradeV1ToV2.trace_commutes xs

/-- Total DB stock is strictly conserved across `.migrate 1 2` on ANY `TrustedSchemaDb`. -/
theorem catalog_db_conserves_12
    {K : Type} [DecidableEq K] {Q : Nat → Type}
    {evalQ : ∀ {v : Nat}, Q v → K → CatalogSchema v → Bool}
    (pg : TrustedSchemaDb K CatalogSchema Q evalQ)
    (s : pg.db.State) (hv : pg.schemaVersion s = 1) (ks : List K) :
    ∃ s', ∃ (hv' : pg.schemaVersion s' = 2),
      pg.db.step s (.migrate 1 2 itemMigrationV1ToV2.up) = (s', [.migrated true 2]) ∧
      dbIntSumOver (schemaDbMeasureInt pg s' hv' (stockMeasure 2)) ks =
        dbIntSumOver (schemaDbMeasureInt pg s hv (stockMeasure 1)) ks :=
  schemaDb_migrate_conserves_dbIntSumOver pg s 1 2 itemMigrationV1ToV2.up hv
    (stockMeasure 1) (stockMeasure 2) (fun _ => rfl) ks

/-- Total DB stock is strictly conserved across `.migrate 2 3` on ANY `TrustedSchemaDb`. -/
theorem catalog_db_conserves_23
    {K : Type} [DecidableEq K] {Q : Nat → Type}
    {evalQ : ∀ {v : Nat}, Q v → K → CatalogSchema v → Bool}
    (pg : TrustedSchemaDb K CatalogSchema Q evalQ)
    (s : pg.db.State) (hv : pg.schemaVersion s = 2) (ks : List K) :
    ∃ s', ∃ (hv' : pg.schemaVersion s' = 3),
      pg.db.step s (.migrate 2 3 itemMigrationV2ToV3.up) = (s', [.migrated true 3]) ∧
      dbIntSumOver (schemaDbMeasureInt pg s' hv' (stockMeasure 3)) ks =
        dbIntSumOver (schemaDbMeasureInt pg s hv (stockMeasure 2)) ks :=
  schemaDb_migrate_conserves_dbIntSumOver pg s 2 3 itemMigrationV2ToV3.up hv
    (stockMeasure 2) (stockMeasure 3) (fun _ => rfl) ks

/-- Cold-restarting a `v3` binary from a `v1` checkpoint deterministically produces `v1 → v2 → v3`. -/
theorem catalog_cold_upgrade_v1_to_v3 (item1 : CatalogItemV1) :
    catalogVersionedCodec.decodeAny
        ⟨1, (catalogVersionedCodec.codecAt 1 (by decide) (by decide)).encode item1⟩ =
      some (itemMigrationV2ToV3.up (itemMigrationV1ToV2.up item1)) := by
  rw [catalogVersionedCodec.decodes_historical 1 (by decide) (by decide) item1]
  change some (catalogSchemaRegistry.migrateToCurrent 1 (by decide) (by decide) item1) = _
  rw [catalogSchemaRegistry.migrateToCurrent_step 1 (by decide) (by decide) item1]
  rw [catalogSchemaRegistry.migrateToCurrent_step 2 (by decide) (by decide)]
  rw [catalogSchemaRegistry.migrateToCurrent_self]
  rfl

/-- Rolling deploy safety: a `v4` client contacting a `v3` server triggers `.upgradeRequired` with zero mutation. -/
theorem catalog_v4_forward_reject_zero_drop
    (s : CausalIdemState catalogMachineV3.State Nat Nat CmdV3 OutEvent)
    (dev seq eid : Nat) (tag : String) :
    let env : VersionedEnvelope Nat Nat WireCmd :=
      { protocolVer := 4, deviceId := dev, seq := seq, eventId := eid, payload := .v4Future tag }
    (versionedCausalReceiver catalogAdapterV3 catalogMachineV3).step s env =
      (s, [.upgradeRequired eid 4 catalogAdapterV3.serverVer]) :=
  versionedReceiver_forward_reject_zero_drop catalogAdapterV3 catalogMachineV3 s
    { protocolVer := 4, deviceId := dev, seq := seq, eventId := eid, payload := .v4Future tag }
    (by show 4 > 3; decide)

/-- Master verified contract witness discharging every field of `VerifiedSchemaEvolutionDemo`. -/
def verifiedSchemaEvolutionDemo : VerifiedSchemaEvolutionDemo where
  machineV1                := catalogMachineV1
  machineV2                := catalogMachineV2
  machineV3                := catalogMachineV3
  hState1                  := rfl
  hState2                  := rfl
  hState3                  := rfl
  mig12                    := itemMigrationV1ToV2
  mig23                    := itemMigrationV2ToV3
  mig23_contained          := itemMigrationV2ToV3_loss_contained
  chain13_not_lossless     := rfl
  upgrade12                := catalogUpgradeV1ToV2
  replay12                 := catalog_v1_to_v2_replay
  db_conserves_12          := catalog_db_conserves_12
  db_conserves_23          := catalog_db_conserves_23
  codecV3                  := catalogVersionedCodec
  cold_upgrade_v1_to_v3    := catalog_cold_upgrade_v1_to_v3
  adapterV3                := catalogAdapterV3
  forward_reject_zero_drop := catalog_v4_forward_reject_zero_drop

end Examples.SchemaEvolutionDemo
