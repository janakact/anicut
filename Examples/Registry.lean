import Anicut.Compile.GenericFFI
import Examples.MedicalPipeline.Manifest
import Examples.WidgetGadgetOrder.Manifest
import Examples.OrderGateway.Manifest
import Examples.GridArena.Manifest
import Examples.DoubleEntryLedger.Manifest
import Examples.DbBackedLedger.Manifest
import Examples.OfflinePosSync.Manifest

/-!
# Example Pipeline Registry (`Examples/Registry.lean`)

Registers all formally verified example pipelines and exports the universal
8-symbol C ABI consumed by the generic Rust runtime (`runtime/`).
-/

namespace Examples.Registry

open Anicut.Compile
open Anicut.Compile.GenericFFI
open Examples.MedicalPipeline
open Examples.WidgetGadgetOrder
open Examples.OrderGateway
open Examples.GridArena
open Examples.DoubleEntryLedger
open Examples.DbBackedLedger
open Examples.OfflinePosSync

def allExamples : List PipelineRegistration := [
  offlinePosRegistration,
  ledgerRegistration,
  dbLedgerRegistration,
  orderGatewayRegistration,
  medicalRegistration,
  widgetGadgetRegistration,
  gridArenaRegistration
]

@[export lean_pipeline_list_json]
def leanPipelineListJson (_ : UInt8) : String :=
  listJson allExamples

@[export lean_pipeline_manifest_json]
def leanPipelineManifestJson (pid : String) : String :=
  manifestJson allExamples orderGatewayRegistration pid

@[export lean_pipeline_new]
def leanPipelineNew (pid : String) : LivePipeline :=
  spawnPipeline allExamples orderGatewayRegistration pid

@[export lean_pipeline_step_json]
def leanPipelineStepJson (lp : LivePipeline) (inputJson : String) : LivePipeline × String :=
  stepJson lp inputJson

@[export lean_pipeline_deliver]
def leanPipelineDeliver (lp : LivePipeline) (idx : UInt64) : LivePipeline × String :=
  deliverStep lp idx

@[export lean_pipeline_drain]
def leanPipelineDrain (lp : LivePipeline) : LivePipeline × String :=
  drainAll lp

@[export lean_pipeline_inflight]
def leanPipelineInflight (lp : LivePipeline) : UInt64 :=
  inflightCount lp

@[export lean_pipeline_weight]
def leanPipelineWeight (lp : LivePipeline) (targetId : UInt64) : UInt64 :=
  stateWeight lp targetId

end Examples.Registry
