import Integration.Compile.Manifest

/-!
# Reusable Generic C FFI Helpers (`Integration/Compile/GenericFFI.lean`)

Library-level helpers enabling any downstream Lean 4 project to export a registry of
compiled `PipelineRegistration`s to the generic Rust runtime (`lean-integration-runtime`)
without duplicating serialization or ABI boilerplate.
-/

namespace Integration.Compile.GenericFFI

open Integration.Compile

def findOrDefault (reg : List PipelineRegistration) (fallback : PipelineRegistration)
    (pid : String) : PipelineRegistration :=
  match reg.find? (fun r => r.manifest.id == pid) with
  | some r => r
  | none   => fallback

def routedListToJson (outs : List RoutedOutput) : String :=
  jsonArr (outs.map RoutedOutput.toJson)

def listJson (reg : List PipelineRegistration) : String :=
  jsonArr (reg.map fun r =>
    jsonObj [
      ("id", jsonStr r.manifest.id),
      ("title", jsonStr r.manifest.title),
      ("isStateful", jsonBool r.manifest.isStateful)
    ])

def manifestJson (reg : List PipelineRegistration) (fallback : PipelineRegistration)
    (pid : String) : String :=
  (findOrDefault reg fallback pid).manifest.toJson

def spawnPipeline (reg : List PipelineRegistration) (fallback : PipelineRegistration)
    (pid : String) : LivePipeline :=
  (findOrDefault reg fallback pid).spawn ()

def stepJson (lp : LivePipeline) (inputJson : String) : LivePipeline × String :=
  match lp.stepJson lp.state inputJson with
  | .ok (s', outs) =>
    ({ lp with state := s' },
     jsonObj [("ok", "true"), ("outputs", routedListToJson outs)])
  | .error err =>
    (lp,
     jsonObj [("ok", "false"), ("error", jsonStr err), ("outputs", "[]")])

def deliverStep (lp : LivePipeline) (idx : UInt64) : LivePipeline × String :=
  let (s', outs) := lp.deliver lp.state idx.toNat
  ({ lp with state := s' },
   jsonObj [("ok", "true"), ("outputs", routedListToJson outs)])

def drainAll (lp : LivePipeline) : LivePipeline × String :=
  let (s', outs) := lp.drain lp.state
  ({ lp with state := s' },
   jsonObj [("ok", "true"), ("outputs", routedListToJson outs)])

def inflightCount (lp : LivePipeline) : UInt64 :=
  (lp.inflight lp.state).toUInt64

def stateWeight (lp : LivePipeline) (targetId : UInt64) : UInt64 :=
  (lp.weightOf lp.state targetId.toNat).toUInt64

end Integration.Compile.GenericFFI
