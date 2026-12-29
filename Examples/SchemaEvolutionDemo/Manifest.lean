import Anicut.Compile.Manifest
import Anicut.Compile.Reflect
import Anicut.Compile.TsEmit
import Examples.SchemaEvolutionDemo.Spec
import Examples.SchemaEvolutionDemo.Pipeline
import Examples.SchemaEvolutionDemo.Proofs

/-!
# Schema Evolution Reference Example — Manifest (`Manifest.lean`)

Reflects both verified migration hops (`v1 → v2` LOSSLESS, `v2 → v3` EXPLICIT_IMPACT) and
formal theorems directly from the Lean 4 kernel via `kernelMigration%` and `kernelTheorem%`,
together with a `TrustBoundarySummary` targeting 0 handwritten glue LOC.
-/

namespace Examples.SchemaEvolutionDemo

open Anicut.Core
open Anicut.Compile
open Anicut.Compile.Reflect

def schemaEvolutionMigrations : List MigrationAuditEntry := [
  kernelMigration% itemMigrationV1ToV2 1 2,
  kernelMigration% itemMigrationV2ToV3 2 3
]

def schemaEvolutionManifest : PipelineManifest where
  id            := "schema-evolution-demo"
  title         := "Schema Evolution & Versioned Sync"
  subtitle      := "Lossless v1→v2, Audited v2→v3, DB Migration Conservation & Rolling Sync"
  description   := "End-to-end reference backend demonstrating Lean-verified schema upgrades, event-log replay equivalence, TrustedSchemaDb conservation, cold-restart checkpoint upgrades, and zero-drop mixed-version sync."
  specFile      := "Examples/SchemaEvolutionDemo/Spec.lean"
  isStateful    := true
  inputTypeName := "CatalogCmdV3"
  inputSchema   := [
    { name := "action", label := "Action", fieldType := .enum ["adjustStock", "setPrice", "setSupplier"], defaultValue := "adjustStock" },
    { name := "delta", label := "Stock Delta", fieldType := .int, defaultValue := "5" }
  ]
  ports := [
    { id := "catalog", label := "Catalog Events", description := "Authoritative v3 catalog outputs", accent := "jade" }
  ]
  topology := {
    nodes := [
      { id := "in", kind := "source", title := "v1..v4 Clients", subtitle := "VersionedEnvelope", description := "Mixed-version fleet", x := 140, y := 220 },
      { id := "gate", kind := "router", title := "Version Gate", subtitle := "v1..v3 → CmdV3", description := "Upcasts v1/v2, rejects v4 safely", x := 460, y := 220 },
      { id := "core", kind := "stateful", title := "Catalog v3", subtitle := "Verified Machine", description := "Conserves stock across upgrades", x := 760, y := 220 },
      { id := "out", kind := "sink", title := "Catalog Events", subtitle := "Port: catalog", description := "Emitted state transitions", x := 1000, y := 220, portId := "catalog" }
    ]
    edges := [
      { id := "e1", src := "in", dst := "gate", label := "protocolVer" },
      { id := "e2", src := "gate", dst := "core", label := "upcast" },
      { id := "e3", src := "core", dst := "out", label := "events", portId := "catalog" }
    ]
  }
  presets := [
    { label := "Restock +10", description := "Adjust stock by +10", inputJson := "{\"action\":\"adjustStock\",\"delta\":10}" }
  ]
  sampleScenario := "v1 → v2 lossless + v2 → v3 audited drop of legacyTaxCode"
  theorems := [
    kernelTheorem% catalog_v1_to_v2_replay "v1 → v2 Event-Log Replay Equivalence",
    kernelTheorem% catalog_db_conserves_12 "DB Stock Conservation Across v1 → v2",
    kernelTheorem% catalog_db_conserves_23 "DB Stock Conservation Across v2 → v3",
    kernelTheorem% catalog_cold_upgrade_v1_to_v3 "Cold Restart v1 Checkpoint → v3 Binary",
    kernelTheorem% catalog_v4_forward_reject_zero_drop "Zero-Drop Forward Rejection (v4 → v3 Server)"
  ]
  schemaVersion          := some 3
  supportedProtocolRange := some (1, 3)
  migrations             := schemaEvolutionMigrations
  trustBoundary          := some {
    maxHandwrittenLoc := 0
    entries := [
      { path := "Examples/SchemaEvolutionDemo/Spec.lean", tier := .kernelProved, loc := 175, reason := "Human-locked schema & invariants" },
      { path := "Examples/SchemaEvolutionDemo/Proofs.lean", tier := .kernelProved, loc := 130, reason := "Zero-sorry migration & replay proofs" },
      { path := "generated/catalogMigrations.ts", tier := .generated, loc := 45, reason := "Emitted via Anicut.Compile.TsEmit" }
    ]
  }

/-- Emitted TypeScript migration module with embedded `@anicut-generated` digest and audit metadata. -/
def emittedCatalogMigrationsTs : String :=
  emitMigrationTs catalogMigrationKernelModule 3 1 schemaEvolutionMigrations

end Examples.SchemaEvolutionDemo
