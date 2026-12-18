import Integration.Core.Manifest
import Integration.Examples.MedicalPipeline.Manifest
import Integration.Examples.OrderGateway.Manifest

/-!
# Universal Single-Source C FFI Boundary (`GenericPipelineFFI.lean`)

Exports ONE uniform C ABI for EVERY compiled Lean 4 integration pipeline:
- `lean_pipeline_list_json`      : JSON list of available compiled pipeline IDs & titles
- `lean_pipeline_manifest_json`  : Full single-source JSON manifest (descriptions, input schema,
                                   egress ports, topology IR, presets, kernel-checked theorems)
- `lean_pipeline_new`            : Instantiates the exact proved Lean `Machine` wrapped in `LivePipeline`
- `lean_pipeline_step_json`      : Parses JSON inside Lean, steps the proved `Machine`, returns routed JSON
- `lean_pipeline_deliver`        : Drives async scheduler delivery steps for stateful pipelines
- `lean_pipeline_drain`          : Drains all pending in-flight messages FIFO
- `lean_pipeline_inflight`       : Returns in-flight count
- `lean_pipeline_weight`         : Returns conservation state weight for `targetId`

Because JSON decoding, enum validation, routing, and port tagging happen **inside Lean**,
the Rust runtime and browser UI require **zero per-pipeline code**.
-/

namespace Integration.FFI.Generic

open Integration.Core
open Integration.Examples.MedicalPipeline
open Integration.Examples.OrderGateway

/-- Master registry of all compiled, kernel-verified pipelines exported to Rust. -/
def registeredPipelines : List PipelineRegistration := [
  orderGatewayRegistration,
  medicalRegistration
]

private def findPipeline (pid : String) : PipelineRegistration :=
  match registeredPipelines.find? (fun r => r.manifest.id == pid) with
  | some r => r
  | none   => orderGatewayRegistration

private def routedListToJson (outs : List RoutedOutput) : String :=
  jsonArr (outs.map RoutedOutput.toJson)

@[export lean_pipeline_list_json]
def leanPipelineListJson (_ : UInt8) : String :=
  jsonArr (registeredPipelines.map fun r =>
    jsonObj [
      ("id", jsonStr r.manifest.id),
      ("title", jsonStr r.manifest.title),
      ("isStateful", jsonBool r.manifest.isStateful)
    ])

@[export lean_pipeline_manifest_json]
def leanPipelineManifestJson (pid : String) : String :=
  (findPipeline pid).manifest.toJson

@[export lean_pipeline_new]
def leanPipelineNew (pid : String) : LivePipeline :=
  (findPipeline pid).spawn ()

@[export lean_pipeline_step_json]
def leanPipelineStepJson (lp : LivePipeline) (inputJson : String) : LivePipeline × String :=
  match lp.stepJson lp.state inputJson with
  | .ok (s', outs) =>
    ({ lp with state := s' },
     jsonObj [("ok", "true"), ("outputs", routedListToJson outs)])
  | .error err =>
    (lp,
     jsonObj [("ok", "false"), ("error", jsonStr err), ("outputs", "[]")])

@[export lean_pipeline_deliver]
def leanPipelineDeliver (lp : LivePipeline) (idx : UInt64) : LivePipeline × String :=
  let (s', outs) := lp.deliver lp.state idx.toNat
  ({ lp with state := s' },
   jsonObj [("ok", "true"), ("outputs", routedListToJson outs)])

@[export lean_pipeline_drain]
def leanPipelineDrain (lp : LivePipeline) : LivePipeline × String :=
  let (s', outs) := lp.drain lp.state
  ({ lp with state := s' },
   jsonObj [("ok", "true"), ("outputs", routedListToJson outs)])

@[export lean_pipeline_inflight]
def leanPipelineInflight (lp : LivePipeline) : UInt64 :=
  (lp.inflight lp.state).toUInt64

@[export lean_pipeline_weight]
def leanPipelineWeight (lp : LivePipeline) (targetId : UInt64) : UInt64 :=
  (lp.weightOf lp.state targetId.toNat).toUInt64

end Integration.FFI.Generic
