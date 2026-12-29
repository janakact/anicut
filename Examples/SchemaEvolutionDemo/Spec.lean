import Anicut.Core.Machine
import Anicut.Core.Properties
import Anicut.Core.CrashMachine
import Anicut.Core.SchemaEvolution
import Anicut.Core.MachineEvolution
import Anicut.Core.VersionedCodec
import Anicut.Distributed.SchemaVersionedDb
import Anicut.Distributed.VersionedSync

/-!
# Formally Verified Schema Evolution Reference Example — Specification (`Spec.lean`)

**HUMAN-OWNED CONTRACT.** Demonstrates all six schema-evolution capabilities across three
realistic product catalog / stock-ledger releases (`v1 → v2 → v3`):
- **v1 → v2 (Additive Lossless):** adds `supplierId : Option Nat` (default `none`) with proved
  `LosslessMigration` and full event-log replay commutation (`MachineUpgrade.trace_commutes`).
- **v2 → v3 (Audited Lossy):** intentionally drops deprecated `legacyTaxCode` while proving
  every remaining field (`KeptCatalogItem`) is preserved with zero silent data loss.
- **Database Conservation:** proves total stock (`dbIntSumOver`) is strictly conserved across
  transactional `.migrate 1 2` and `.migrate 2 3` on ANY `TrustedSchemaDb`.
- **Cold-Restart Checkpoint Upgrade:** proves a `v3` binary cold-restarting from a `v1`
  persisted checkpoint decodes deterministically into the exact `v1 → v3` migrated state.
- **Mixed-Version Rolling Deploy Sync:** proves `v4` clients hitting a `v3` server receive
  `.upgradeRequired` with zero state mutation (zero-drop outbox!), while `v1`/`v2`/`v3`
  clients upcast cleanly and preserve server invariants.
-/

namespace Examples.SchemaEvolutionDemo

open Anicut.Core
open Anicut.Patterns
open Anicut.Distributed

/-! ### Historical Schema Family (`v1`, `v2`, `v3`) -/

/-- Schema v1: initial catalog row with deprecated `legacyTaxCode`. -/
structure CatalogItemV1 where
  sku           : Nat
  priceCents    : Nat
  stock         : Int
  legacyTaxCode : Nat
  deriving Repr, DecidableEq

/-- Schema v2: additive lossless upgrade adding `supplierId : Option Nat`. -/
structure CatalogItemV2 where
  sku           : Nat
  priceCents    : Nat
  stock         : Int
  legacyTaxCode : Nat
  supplierId    : Option Nat
  deriving Repr, DecidableEq

/-- Schema v3: audited breaking upgrade removing `legacyTaxCode`. -/
structure CatalogItemV3 where
  sku        : Nat
  priceCents : Nat
  stock      : Int
  supplierId : Option Nat
  deriving Repr, DecidableEq

/-- Preserved sub-schema carried with zero data loss across `v2 → v3`. -/
structure KeptCatalogItem where
  sku        : Nat
  priceCents : Nat
  stock      : Int
  supplierId : Option Nat
  deriving Repr, DecidableEq

/-- Version-indexed schema family `Nat → Type` for `TrustedSchemaDb` and `VersionedCodec`. -/
def CatalogSchema : Nat → Type
  | 1 => CatalogItemV1
  | 2 => CatalogItemV2
  | _ => CatalogItemV3

/-- Extract signed stock count at any schema version for conservation proofs. -/
def stockMeasure : (v : Nat) → CatalogSchema v → Int
  | 1, item => item.stock
  | 2, item => item.stock
  | 0, item => item.stock
  | _ + 3, item => item.stock

/-! ### Machine Commands & Outputs (`v1`, `v2`, `v3`) -/

inductive CmdV1 where
  | adjustStock (delta : Int)
  | setPrice    (newPrice : Nat)
  deriving Repr, DecidableEq

inductive CmdV2 where
  | adjustStock (delta : Int)
  | setPrice    (newPrice : Nat)
  | setSupplier (supplierId : Option Nat)
  deriving Repr, DecidableEq

inductive CmdV3 where
  | adjustStock (delta : Int)
  | setPrice    (newPrice : Nat)
  | setSupplier (supplierId : Option Nat)
  deriving Repr, DecidableEq

inductive OutEvent where
  | stockChanged    (sku : Nat) (newStock : Int)
  | priceChanged    (sku : Nat) (newPrice : Nat)
  | supplierChanged (sku : Nat) (supplierId : Option Nat)
  deriving Repr, DecidableEq

/-- Wire payload type carried inside `VersionedEnvelope` during rolling upgrades. -/
inductive WireCmd where
  | v1 (c : CmdV1)
  | v2 (c : CmdV2)
  | v3 (c : CmdV3)
  | v4Future (tag : String)
  deriving Repr, DecidableEq

/-- Domain consistency invariant: SKU identity never drifts from canonical SKU `1`. -/
def ValidV1 (s : CatalogItemV1) : Prop := s.sku = 1
def ValidV2 (s : CatalogItemV2) : Prop := s.sku = 1
def ValidV3 (s : CatalogItemV3) : Prop := s.sku = 1

/-! ### Human-Locked Verification Contract (`VerifiedSchemaEvolutionDemo`) -/

structure VerifiedSchemaEvolutionDemo where
  machineV1 : Machine CmdV1 OutEvent
  machineV2 : Machine CmdV2 OutEvent
  machineV3 : Machine CmdV3 OutEvent
  hState1   : machineV1.State = CatalogItemV1
  hState2   : machineV2.State = CatalogItemV2
  hState3   : machineV3.State = CatalogItemV3

  /-- 1. Strictly lossless `v1 → v2` migration. -/
  mig12 : LosslessMigration CatalogItemV1 CatalogItemV2
  /-- 2. Explicitly audited lossy `v2 → v3` migration preserving `KeptCatalogItem`. -/
  mig23 : AuditedMigration CatalogItemV2 CatalogItemV3 KeptCatalogItem
  /-- 2b. Dropped `legacyTaxCode` has zero side-effect on `v3` (`IsLossContained`). -/
  mig23_contained : mig23.IsLossContained

  /-- 3. Composed multi-hop chain `v1 → v3` reports `isLossless = false` and carries all impacts. -/
  chain13_not_lossless :
    (MigrationChain.step (Schema := CatalogSchema) (v1 := 1) (v2 := 2) (.lossless mig12)
      (MigrationChain.single (Schema := CatalogSchema) (v1 := 2) (v2 := 3) (.audited mig23))).isLossless = false

  /-- 4. Event-log replay commutation across `v1 → v2`. -/
  upgrade12 : MachineUpgrade machineV1 machineV2
  replay12  : ∀ xs : List CmdV1,
    (machineV2.trace (xs.map upgrade12.upcastInput)).1 =
      upgrade12.migrateState (machineV1.trace xs).1

  /-- 5. Universal DB stock conservation across transactional `.migrate 1 2` and `.migrate 2 3`. -/
  db_conserves_12 :
    ∀ {K : Type} [DecidableEq K] {Q : Nat → Type}
      {evalQ : ∀ {v : Nat}, Q v → K → CatalogSchema v → Bool}
      (pg : TrustedSchemaDb K CatalogSchema Q evalQ)
      (s : pg.db.State) (hv : pg.schemaVersion s = 1) (ks : List K),
      ∃ s', ∃ (hv' : pg.schemaVersion s' = 2),
        pg.db.step s (.migrate 1 2 mig12.up) = (s', [.migrated true 2]) ∧
        dbIntSumOver (schemaDbMeasureInt pg s' hv' (stockMeasure 2)) ks =
          dbIntSumOver (schemaDbMeasureInt pg s hv (stockMeasure 1)) ks

  db_conserves_23 :
    ∀ {K : Type} [DecidableEq K] {Q : Nat → Type}
      {evalQ : ∀ {v : Nat}, Q v → K → CatalogSchema v → Bool}
      (pg : TrustedSchemaDb K CatalogSchema Q evalQ)
      (s : pg.db.State) (hv : pg.schemaVersion s = 2) (ks : List K),
      ∃ s', ∃ (hv' : pg.schemaVersion s' = 3),
        pg.db.step s (.migrate 2 3 mig23.up) = (s', [.migrated true 3]) ∧
        dbIntSumOver (schemaDbMeasureInt pg s' hv' (stockMeasure 3)) ks =
          dbIntSumOver (schemaDbMeasureInt pg s hv (stockMeasure 2)) ks

  /-- 6. Multi-version cold restart: `v3` binary decodes a `v1` durable checkpoint cleanly. -/
  codecV3 : VersionedCodec CatalogSchema 1 3 (List Int)
  cold_upgrade_v1_to_v3 : ∀ (item1 : CatalogItemV1),
    codecV3.decodeAny ⟨1, (codecV3.codecAt 1 (by decide) (by decide)).encode item1⟩ =
      some (mig23.up (mig12.up item1))

  /-- 7. Mixed-version rolling-deploy sync: `v4` client rejected with zero mutation (zero-drop). -/
  adapterV3 : ProtocolAdapter WireCmd CmdV3
  forward_reject_zero_drop :
    ∀ (s : CausalIdemState machineV3.State Nat Nat CmdV3 OutEvent)
      (dev seq eid : Nat) (tag : String),
      let env : VersionedEnvelope Nat Nat WireCmd :=
        { protocolVer := 4, deviceId := dev, seq := seq, eventId := eid, payload := .v4Future tag }
      (versionedCausalReceiver adapterV3 machineV3).step s env =
        (s, [.upgradeRequired eid 4 adapterV3.serverVer])

end Examples.SchemaEvolutionDemo
