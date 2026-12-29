import Anicut.Core.Machine
import Anicut.Core.SchemaEvolution
import Anicut.Compile.Json

/-!
# Single-Source Compiled Pipeline Manifest & Dual Topology IR (`Manifest.lean`)

Defines the schema, topology IR, kernel-verified theorem metadata, and dynamic runtime
interface exported by every verified Lean 4 integration pipeline.

All text, forms, egress ports, graph topology, presets, and verified theorem statements
rendered by the Rust multi-port server and generic browser simulator come **exclusively**
from these compiled Lean definitions.
-/

namespace Anicut.Compile

open Anicut.Core

/-! ### Input Schema (drives auto-generated browser form, nested payloads & validation) -/

mutual
  inductive FieldType where
    | nat
    | int
    | string
    | bool
    | enum   (options : List String)
    | list   (elem : FieldType)
    | object (fields : List FieldSpec)
    deriving Repr

  structure FieldSpec where
    name         : String
    label        : String
    fieldType    : FieldType
    defaultValue : String
    description  : String := ""
    deriving Repr
end

mutual
  def FieldType.toJsonFields : FieldType → List (String × String)
    | .nat          => [("type", jsonStr "nat")]
    | .int          => [("type", jsonStr "int")]
    | .string       => [("type", jsonStr "string")]
    | .bool         => [("type", jsonStr "bool")]
    | .enum options => [("type", jsonStr "enum"), ("options", jsonArr (options.map jsonStr))]
    | .list elem    => [("type", jsonStr "list"), ("elem", jsonObj (FieldType.toJsonFields elem))]
    | .object fs    => [("type", jsonStr "object"), ("fields", jsonArr (fieldSpecsToJson fs))]
  termination_by ft => sizeOf ft

  def FieldSpec.toJson : FieldSpec → String
    | { name, label, fieldType, defaultValue, description } =>
      jsonObj ([
        ("name", jsonStr name),
        ("label", jsonStr label),
        ("default", jsonStr defaultValue),
        ("description", jsonStr description)
      ] ++ FieldType.toJsonFields fieldType)
  termination_by f => sizeOf f

  def fieldSpecsToJson : List FieldSpec → List String
    | [] => []
    | f :: fs => FieldSpec.toJson f :: fieldSpecsToJson fs
  termination_by fs => sizeOf fs
end

/-! ### Egress Port Specification (drives dynamic TCP port binding in Rust + UI cards) -/

structure PortSpec where
  id          : String
  label       : String
  description : String
  accent      : String   -- "jade" | "plum" | "ochre" | "azurite" | "vermilion"
  deriving Repr

def PortSpec.toJson (p : PortSpec) : String :=
  jsonObj [
    ("id", jsonStr p.id),
    ("label", jsonStr p.label),
    ("description", jsonStr p.description),
    ("accent", jsonStr p.accent)
  ]

/-! ### Deep Topology IR (auto-rendered into curved Guóhuà SVG) -/

structure NodeSpec where
  id          : String
  kind        : String   -- "source" | "filter" | "router" | "translator" | "splitter" | "stateful" | "sink"
  title       : String
  subtitle    : String
  description : String
  x           : Nat      -- normalized coordinate in viewBox (0..1120)
  y           : Nat      -- normalized coordinate in viewBox (0..470)
  labelPos    : String := "below" -- "below" | "above" | "right"
  portId      : String := ""      -- non-empty for sink nodes tied to a real egress port
  deriving Repr

structure EdgeSpec where
  id          : String
  src         : String
  dst         : String
  label       : String := ""
  curveOffset : Int := 0          -- perpendicular Bézier curvature offset
  portId      : String := ""      -- optional egress port highlighted along this edge
  deriving Repr

structure GroupSpec where
  label : String
  x     : Nat
  y     : Nat
  w     : Nat
  h     : Nat
  deriving Repr

structure TopologyIR where
  width  : Nat := 1120
  height : Nat := 470
  nodes  : List NodeSpec
  edges  : List EdgeSpec
  groups : List GroupSpec := []
  deriving Repr

def NodeSpec.toJson (n : NodeSpec) : String :=
  jsonObj [
    ("id", jsonStr n.id),
    ("kind", jsonStr n.kind),
    ("title", jsonStr n.title),
    ("subtitle", jsonStr n.subtitle),
    ("description", jsonStr n.description),
    ("x", toString n.x),
    ("y", toString n.y),
    ("labelPos", jsonStr n.labelPos),
    ("portId", jsonStr n.portId)
  ]

def EdgeSpec.toJson (e : EdgeSpec) : String :=
  jsonObj [
    ("id", jsonStr e.id),
    ("src", jsonStr e.src),
    ("dst", jsonStr e.dst),
    ("label", jsonStr e.label),
    ("curveOffset", toString e.curveOffset),
    ("portId", jsonStr e.portId)
  ]

def GroupSpec.toJson (g : GroupSpec) : String :=
  jsonObj [
    ("label", jsonStr g.label),
    ("x", toString g.x),
    ("y", toString g.y),
    ("w", toString g.w),
    ("h", toString g.h)
  ]

def TopologyIR.toJson (t : TopologyIR) : String :=
  jsonObj [
    ("width", toString t.width),
    ("height", toString t.height),
    ("nodes", jsonArr (t.nodes.map NodeSpec.toJson)),
    ("edges", jsonArr (t.edges.map EdgeSpec.toJson)),
    ("groups", jsonArr (t.groups.map GroupSpec.toJson))
  ]

/-! ### Dual Shallow + Deep Machine Wrapper -/

/-- Pairs a formally verified executable `Machine I O` with its compiled `TopologyIR`. -/
structure CompiledMachine (I O : Type) where
  machine  : Machine I O
  topology : TopologyIR

/-! ### Presets & Kernel-Reflected Theorems -/

structure PresetSpec where
  label       : String
  description : String
  inputJson   : String   -- raw JSON object matching `inputSchema`
  deriving Repr

def PresetSpec.toJson (p : PresetSpec) : String :=
  jsonObj [
    ("label", jsonStr p.label),
    ("description", jsonStr p.description),
    ("input", p.inputJson)
  ]

/-- Theorem metadata extracted directly from the Lean 4 kernel (`Reflect.lean`). -/
structure TheoremSpec where
  name      : String
  title     : String
  doc       : String       -- extracted from Lean `/-- ... -/` docstring comment!
  statement : String       -- pretty-printed from Lean kernel `ConstantInfo.type`!
  axioms    : List String  -- collected via `Lean.collectAxioms`!
  verified  : Bool         -- true iff zero `sorryAx` and only standard axioms!
  deriving Repr

def TheoremSpec.toJson (t : TheoremSpec) : String :=
  jsonObj [
    ("name", jsonStr t.name),
    ("title", jsonStr t.title),
    ("doc", jsonStr t.doc),
    ("statement", jsonStr t.statement),
    ("axioms", jsonArr (t.axioms.map jsonStr)),
    ("verified", jsonBool t.verified)
  ]

/-- Serialize a `FieldImpact` to JSON for release migration audits. -/
def fieldImpactToJson : FieldImpact → String
  | .added f defRule =>
    jsonObj [("kind", jsonStr "added"), ("field", jsonStr f), ("detail", jsonStr defRule)]
  | .renamed oldF newF =>
    jsonObj [("kind", jsonStr "renamed"), ("field", jsonStr oldF), ("newField", jsonStr newF)]
  | .transformed f desc =>
    jsonObj [("kind", jsonStr "transformed"), ("field", jsonStr f), ("detail", jsonStr desc)]
  | .narrowed f desc =>
    jsonObj [("kind", jsonStr "narrowed"), ("field", jsonStr f), ("detail", jsonStr desc)]
  | .dropped f reason =>
    jsonObj [("kind", jsonStr "dropped"), ("field", jsonStr f), ("detail", jsonStr reason)]

/-- Kernel-reflected schema migration audit entry (`Reflect.lean`: `kernelMigration%`). -/
structure MigrationAuditEntry where
  fromVersion    : Nat
  toVersion      : Nat
  classification : String            -- "LOSSLESS" | "EXPLICIT_IMPACT"
  impacts        : List FieldImpact
  proofTheorem   : String            -- Lean declaration name verified with zero sorry
  axioms         : List String       -- Must be standard Lean axioms only
  verified       : Bool              -- true iff zero sorryAx and only standard axioms
  deriving Repr

def MigrationAuditEntry.toJson (m : MigrationAuditEntry) : String :=
  jsonObj [
    ("fromVersion", toString m.fromVersion),
    ("toVersion", toString m.toVersion),
    ("classification", jsonStr m.classification),
    ("impacts", jsonArr (m.impacts.map fieldImpactToJson)),
    ("proofTheorem", jsonStr m.proofTheorem),
    ("axioms", jsonArr (m.axioms.map jsonStr)),
    ("verified", jsonBool m.verified)
  ]

/-- Trust tier classification for TCB / handwritten-glue accounting. -/
inductive TrustTier where
  | kernelProved
  | generated
  | sharedRuntime
  | handwrittenGlue
  deriving Repr, DecidableEq

def TrustTier.toString : TrustTier → String
  | .kernelProved    => "kernel-proved"
  | .generated       => "generated"
  | .sharedRuntime   => "shared-runtime"
  | .handwrittenGlue => "handwritten-glue"

/-- Single file or boundary entry tracked in the project's Trust Boundary (TCB) ledger. -/
structure TrustBoundaryEntry where
  path     : String
  tier     : TrustTier
  loc      : Nat
  reason   : String := ""
  verified : Bool := true
  deriving Repr

def TrustBoundaryEntry.toJson (e : TrustBoundaryEntry) : String :=
  jsonObj [
    ("path", jsonStr e.path),
    ("tier", jsonStr e.tier.toString),
    ("loc", toString e.loc),
    ("reason", jsonStr e.reason),
    ("verified", jsonBool e.verified)
  ]

/-- Summary of verified vs. generated vs. handwritten glue (target: 0 handwritten LOC). -/
structure TrustBoundarySummary where
  maxHandwrittenLoc : Nat := 0
  entries           : List TrustBoundaryEntry := []
  deriving Repr

def TrustBoundarySummary.handwrittenLoc (tb : TrustBoundarySummary) : Nat :=
  (tb.entries.filter (fun e => e.tier == .handwrittenGlue)).foldl (fun acc e => acc + e.loc) 0

def TrustBoundarySummary.withinCap (tb : TrustBoundarySummary) : Bool :=
  tb.handwrittenLoc ≤ tb.maxHandwrittenLoc

def TrustBoundarySummary.toJson (tb : TrustBoundarySummary) : String :=
  jsonObj [
    ("maxHandwrittenLoc", toString tb.maxHandwrittenLoc),
    ("handwrittenLoc", toString tb.handwrittenLoc),
    ("withinCap", jsonBool tb.withinCap),
    ("entries", jsonArr (tb.entries.map TrustBoundaryEntry.toJson))
  ]

/-- Optional offline-first dual client/server sync contract metadata. -/
structure SyncManifest where
  clientCommands      : List FieldSpec := []
  syncPushSchema      : List FieldSpec := []
  syncPullSchema      : List FieldSpec := []
  sharedKernelExports : List String := []
  deriving Repr

def SyncManifest.toJson (s : SyncManifest) : String :=
  jsonObj [
    ("clientCommands", jsonArr (fieldSpecsToJson s.clientCommands)),
    ("syncPushSchema", jsonArr (fieldSpecsToJson s.syncPushSchema)),
    ("syncPullSchema", jsonArr (fieldSpecsToJson s.syncPullSchema)),
    ("sharedKernelExports", jsonArr (s.sharedKernelExports.map jsonStr))
  ]

/-- Complete single-source manifest compiled from Lean 4 for the Rust runtime & Browser UI. -/
structure PipelineManifest where
  id                     : String
  title                  : String
  subtitle               : String
  description            : String
  specFile               : String
  isStateful             : Bool
  inputTypeName          : String
  inputSchema            : List FieldSpec
  ports                  : List PortSpec
  topology               : TopologyIR
  presets                : List PresetSpec
  sampleScenario         : String
  theorems               : List TheoremSpec
  sync                   : Option SyncManifest := none
  schemaVersion          : Option Nat := none
  supportedProtocolRange : Option (Nat × Nat) := none
  migrations             : List MigrationAuditEntry := []
  trustBoundary          : Option TrustBoundarySummary := none
  deriving Repr

def PipelineManifest.toJson (m : PipelineManifest) : String :=
  let base := [
    ("id", jsonStr m.id),
    ("title", jsonStr m.title),
    ("subtitle", jsonStr m.subtitle),
    ("description", jsonStr m.description),
    ("specFile", jsonStr m.specFile),
    ("isStateful", jsonBool m.isStateful),
    ("inputTypeName", jsonStr m.inputTypeName),
    ("inputSchema", jsonArr (fieldSpecsToJson m.inputSchema)),
    ("ports", jsonArr (m.ports.map PortSpec.toJson)),
    ("topology", m.topology.toJson),
    ("presets", jsonArr (m.presets.map PresetSpec.toJson)),
    ("sampleScenario", jsonStr m.sampleScenario),
    ("theorems", jsonArr (m.theorems.map TheoremSpec.toJson))
  ]
  let withSync := match m.sync with
    | none => base
    | some s => base ++ [("sync", s.toJson)]
  let withSchemaVer := match m.schemaVersion with
    | none => withSync
    | some v => withSync ++ [("schemaVersion", toString v)]
  let withProto := match m.supportedProtocolRange with
    | none => withSchemaVer
    | some (lo, hi) =>
      withSchemaVer ++ [("supportedProtocolRange", jsonObj [("min", toString lo), ("max", toString hi)])]
  let withMigs :=
    if m.migrations.isEmpty then withProto
    else withProto ++ [("migrations", jsonArr (m.migrations.map MigrationAuditEntry.toJson))]
  let withTcb := match m.trustBoundary with
    | none => withMigs
    | some tb => withMigs ++ [("trustBoundary", tb.toJson)]
  jsonObj withTcb

/-! ### Generic Existential Runtime Handle (Uniform C FFI Across All Pipelines) -/

/-- Single routed output emitted by any compiled Lean pipeline over the generic ABI. -/
structure RoutedOutput where
  port       : String         -- exact egress port id matching `PipelineManifest.ports`
  payload    : String         -- JSON object emitted by Lean
  highlightNodes : List String := []
  highlightEdges : List String := []
  deriving Repr

def RoutedOutput.toJson (o : RoutedOutput) : String :=
  jsonObj [
    ("port", jsonStr o.port),
    ("payload", o.payload),
    ("highlightNodes", jsonArr (o.highlightNodes.map jsonStr)),
    ("highlightEdges", jsonArr (o.highlightEdges.map jsonStr))
  ]

/-- Existentially typed live pipeline instance driven uniformly by Rust over C FFI. -/
structure LivePipeline where
  S          : Type
  state      : S
  stepJson   : S → String → Except String (S × List RoutedOutput)
  deliver    : S → Nat → S × List RoutedOutput
  drain      : S → S × List RoutedOutput
  inflight   : S → Nat
  weightOf   : S → Nat → Nat

/-- Registry entry combining a compiled manifest with its verified `LivePipeline` constructor. -/
structure PipelineRegistration where
  manifest : PipelineManifest
  spawn    : Unit → LivePipeline

end Anicut.Compile
