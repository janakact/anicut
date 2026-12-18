import Lean.Data.Json
import Integration.Core.Manifest
import Integration.Core.Reflect
import Integration.Examples.MedicalPipeline

/-!
# Clinical Data Anonymization Pipeline — Single-Source Compiled Manifest (`Manifest.lean`)

Single source of truth for:
- Compiled `TopologyIR` paired with the exact proved `medicalPipeline` (`rfl` witness).
- Kernel-reflected theorems (`kernelTheorem%`) pulling live `/-- ... -/` docstrings,
  formal types, and `Lean.collectAxioms` verification directly from the Lean kernel.
- Typed JSON ingress decoder (`decodePatientRecord`) and egress router (`encodeMedicalOutput`)
  executing **inside Lean** so Rust never duplicates domain schemas or port logic.
-/

namespace Integration.Examples.MedicalPipeline

open Integration.Core
open Integration.Core.Reflect
open Lean (Json)

/-! ### Compiled Topology IR (Single Source for Auto-Generated Guóhuà UI) -/

def medicalTopology : TopologyIR := {
  width := 1060
  height := 450
  nodes := [
    { id := "med-input", kind := "source", x := 95, y := 260,
      title := "Patient Record", subtitle := "name, nationalId, age",
      description := "Raw incoming hospital record containing direct PII (patientName, nationalId) plus age, consent, and restricted flags." },
    { id := "med-filter", kind := "filter", x := 295, y := 260,
      title := "Validator Filter", subtitle := "0 < age",
      description := "Lossless Message Filter verifying positive patient age. Zero-age records are explicitly routed to Invalid Audit Log rather than silently dropped." },
    { id := "med-invalid", kind := "sink", x := 460, y := 100, labelPos := "above", portId := "invalidAudit",
      title := "Invalid Audit Log", subtitle := "invalidAudit",
      description := "Audit sink receiving every malformed record with age = 0 so zero records silently vanish." },
    { id := "med-router", kind := "router", x := 515, y := 260,
      title := "Consent Router", subtitle := "consented ∧ ¬restricted",
      description := "Exclusive Content-Based Router enforcing patient privacy: unconsented or restricted records go straight to the Private Hospital Vault." },
    { id := "med-vault", kind := "sink", x := 705, y := 100, labelPos := "above", portId := "hospitalVault",
      title := "Private Hospital Vault", subtitle := "hospitalVault",
      description := "Protected hospital-only channel for records without consent or marked restricted." },
    { id := "med-anon", kind := "translator", x := 745, y := 285,
      title := "PII Anonymizer", subtitle := "strips name & nationalId",
      description := "Message Translator projecting PatientRecord into AnonymizedRecord (ageBand + diagnosisCode only), structurally erasing direct PII." },
    { id := "med-public", kind := "sink", x := 945, y := 225, labelPos := "above", portId := "publicResearch",
      title := "Public Research Feed", subtitle := "AnonymizedRecord",
      description := "Public research stream mathematically guaranteed to emit only anonymized, consented, non-restricted records with positive age." }
  ]
  edges := [
    { id := "me-1", src := "med-input",  dst := "med-filter",  curveOffset := -18 },
    { id := "me-2", src := "med-filter", dst := "med-invalid", label := "age = 0", curveOffset := -38, portId := "invalidAudit" },
    { id := "me-3", src := "med-filter", dst := "med-router",  label := "valid", curveOffset := 18 },
    { id := "me-4", src := "med-router", dst := "med-vault",   label := "unconsented / restricted", curveOffset := -38, portId := "hospitalVault" },
    { id := "me-5", src := "med-router", dst := "med-anon",    label := "consented & public", curveOffset := 18, portId := "publicResearch" },
    { id := "me-6", src := "med-anon",   dst := "med-public",  label := "anonymized", curveOffset := 16, portId := "publicResearch" }
  ]
}

/-- Dual shallow+deep compiled machine certified identical to the proved `medicalPipeline`. -/
def compiledMedicalMachine : CompiledMachine PatientRecord PipelineOutput :=
  { machine := medicalPipeline, topology := medicalTopology }

theorem compiledMedicalMachine_eq : compiledMedicalMachine.machine = medicalPipeline := rfl

/-! ### Complete Compiled Manifest (All UI Text, Forms, Ports & Kernel Theorems) -/

def medicalManifest : PipelineManifest := {
  id := "medical-pipeline"
  title := "Clinical Data Anonymization Pipeline"
  subtitle := "Stateless 3-Stage Privacy & Conservation Pipeline (Compiled from Lean 4)"
  description := "Routes raw clinical records through a lossless age validator, a strict consent/restriction router, and a PII-stripping anonymizer. Every theorem below is checked directly by Lean's kernel."
  specFile := "Integration/Examples/MedicalPipeline/Spec.lean"
  isStateful := false
  inputTypeName := "PatientRecord"
  inputSchema := [
    { name := "recordId",      label := "Record ID",       fieldType := .nat,    defaultValue := "101",     description := "Unique clinical record identifier" },
    { name := "age",           label := "Age",             fieldType := .nat,    defaultValue := "34",      description := "Patient age (0 triggers Invalid Audit Log)" },
    { name := "patientName",   label := "Patient Name",    fieldType := .string, defaultValue := "Alice",   description := "Direct PII — stripped before Public Research" },
    { name := "nationalId",    label := "National ID",     fieldType := .string, defaultValue := "NID-881", description := "Direct PII — stripped before Public Research" },
    { name := "diagnosisCode", label := "Diagnosis Code",  fieldType := .string, defaultValue := "J45.9",   description := "ICD-10 clinical diagnosis code" },
    { name := "consented",     label := "Consented",       fieldType := .bool,   defaultValue := "true",    description := "Patient opted into public clinical research" },
    { name := "restricted",    label := "Restricted Flag", fieldType := .bool,   defaultValue := "false",   description := "Sealed/VIP record forbidden from leaving hospital" }
  ]
  ports := [
    { id := "publicResearch", label := "Public Research Feed", accent := "jade",
      description := "Anonymized records from valid, consented, non-restricted patients only." },
    { id := "hospitalVault",  label := "Private Hospital Vault", accent := "plum",
      description := "Protected hospital-only vault for unconsented or restricted patients." },
    { id := "invalidAudit",   label := "Invalid Audit Log", accent := "ochre",
      description := "Explicit audit sink for malformed records (age = 0) — zero silent loss." }
  ]
  topology := medicalTopology
  presets := [
    { label := "+ Consented Public",
      description := "Valid consented non-restricted patient → anonymized on Public Research Feed",
      inputJson := "{\"recordId\":101,\"patientName\":\"Alice\",\"nationalId\":\"NID-101\",\"age\":34,\"diagnosisCode\":\"J45.9\",\"consented\":true,\"restricted\":false}" },
    { label := "+ Unconsented Patient",
      description := "No research consent → routed to Private Hospital Vault",
      inputJson := "{\"recordId\":102,\"patientName\":\"Bob\",\"nationalId\":\"NID-102\",\"age\":52,\"diagnosisCode\":\"E11.9\",\"consented\":false,\"restricted\":false}" },
    { label := "+ Restricted (Even w/ Consent)",
      description := "Consented=true but Restricted=true → blocked to Private Hospital Vault",
      inputJson := "{\"recordId\":103,\"patientName\":\"VIP-Carol\",\"nationalId\":\"NID-103\",\"age\":41,\"diagnosisCode\":\"F32.1\",\"consented\":true,\"restricted\":true}" },
    { label := "+ Zero-Age Bug",
      description := "Invalid age=0 → captured in Invalid Audit Log (never silently dropped)",
      inputJson := "{\"recordId\":104,\"patientName\":\"Dave\",\"nationalId\":\"NID-104\",\"age\":0,\"diagnosisCode\":\"R51\",\"consented\":true,\"restricted\":false}" }
  ]
  sampleScenario := String.intercalate "\n" [
    "{\"recordId\":101,\"patientName\":\"Alice\",\"nationalId\":\"NID-101\",\"age\":34,\"diagnosisCode\":\"J45.9\",\"consented\":true,\"restricted\":false}",
    "{\"recordId\":102,\"patientName\":\"Bob\",\"nationalId\":\"NID-102\",\"age\":52,\"diagnosisCode\":\"E11.9\",\"consented\":false,\"restricted\":false}",
    "{\"recordId\":103,\"patientName\":\"VIP-Carol\",\"nationalId\":\"NID-103\",\"age\":41,\"diagnosisCode\":\"F32.1\",\"consented\":true,\"restricted\":true}",
    "{\"recordId\":104,\"patientName\":\"Dave\",\"nationalId\":\"NID-104\",\"age\":0,\"diagnosisCode\":\"R51\",\"consented\":true,\"restricted\":false}",
    "{\"recordId\":105,\"patientName\":\"Eve\",\"nationalId\":\"NID-105\",\"age\":71,\"diagnosisCode\":\"I10\",\"consented\":true,\"restricted\":false}"
  ]
  theorems := [
    kernelTheorem% Integration.Examples.MedicalPipeline.medicalPipeline_public_only_consented
      "Privacy & Consent Non-Leakage",
    kernelTheorem% Integration.Examples.MedicalPipeline.medicalPipeline_unconsented_never_public
      "Total Non-Leakage Corollary",
    kernelTheorem% Integration.Examples.MedicalPipeline.medicalPipeline_conserves_record
      "Zero Record Loss (Compositional Conservation)",
    kernelTheorem% Integration.Examples.MedicalPipeline.verifiedMedicalPipeline
      "Full Frozen Spec Witness (Spec.lean)"
  ]
}

/-! ### Lean-Side Typed JSON Decoder & Output Router (Zero Rust Schema Duplication) -/

def decodePatientRecord (raw : String) : Except String PatientRecord := do
  let j ← Json.parse raw
  let recordId      ← j.getObjValAs? Nat "recordId"
  let patientName   ← j.getObjValAs? String "patientName"
  let nationalId    ← j.getObjValAs? String "nationalId"
  let age           ← j.getObjValAs? Nat "age"
  let diagnosisCode ← j.getObjValAs? String "diagnosisCode"
  let consented     ← j.getObjValAs? Bool "consented"
  let restricted    ← j.getObjValAs? Bool "restricted"
  return { recordId, patientName, nationalId, age, diagnosisCode, consented, restricted }

def encodeMedicalOutput : PipelineOutput → RoutedOutput
  | .publicResearch anon =>
    { port := "publicResearch"
      payload := jsonObj [
        ("kind", jsonStr "publicResearch"),
        ("ageBand", jsonStr anon.ageBand),
        ("diagnosisCode", jsonStr anon.diagnosisCode)
      ]
      highlightNodes := ["med-input", "med-filter", "med-router", "med-anon", "med-public"]
      highlightEdges := ["me-1", "me-3", "me-5", "me-6"] }
  | .hospitalVault r =>
    { port := "hospitalVault"
      payload := jsonObj [
        ("kind", jsonStr "hospitalVault"),
        ("recordId", toString r.recordId),
        ("patientName", jsonStr r.patientName),
        ("age", toString r.age),
        ("consented", jsonBool r.consented),
        ("restricted", jsonBool r.restricted)
      ]
      highlightNodes := ["med-input", "med-filter", "med-router", "med-vault"]
      highlightEdges := ["me-1", "me-3", "me-4"] }
  | .invalidAudit r =>
    { port := "invalidAudit"
      payload := jsonObj [
        ("kind", jsonStr "invalidAudit"),
        ("recordId", toString r.recordId),
        ("patientName", jsonStr r.patientName),
        ("age", toString r.age)
      ]
      highlightNodes := ["med-input", "med-filter", "med-invalid"]
      highlightEdges := ["me-1", "me-2"] }

def spawnMedicalLive : Unit → LivePipeline := fun _ => {
  S := medicalPipeline.State
  state := medicalPipeline.init
  stepJson := fun s raw => do
    let recIn ← decodePatientRecord raw
    let (s', outs) := medicalPipeline.step s recIn
    return (s', outs.map encodeMedicalOutput)
  deliver := fun s _ => (s, [])
  drain := fun s => (s, [])
  inflight := fun _ => 0
  weightOf := fun _ _ => 0
}

def medicalRegistration : PipelineRegistration := {
  manifest := medicalManifest
  spawn := spawnMedicalLive
}

end Integration.Examples.MedicalPipeline
