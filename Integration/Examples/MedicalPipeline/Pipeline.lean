import Integration.Examples.MedicalPipeline.Spec
import Integration.Patterns.Translator
import Integration.Patterns.Filter
import Integration.Patterns.Router

/-!
# Clinical Data Anonymization Pipeline — Implementation (`Pipeline.lean`)

**AGENT-EDITABLE IMPLEMENTATION.** Composed purely from verified Enterprise Integration
Patterns (`messageFilter`, `contentBasedRouter`, `messageTranslator`, `>>>`, `⊕ₘ`):
```text
                         ┌── Invalid (age = 0) ─────────────────────────► Invalid Audit Log
                         │
PatientRecord ─► Filter ─┼── Unconsented or Restricted ─────────────────► Private Hospital Vault
                         │
                         └── Valid + Consented + Non-Restricted ─► Anonymizer ─► Public Research Feed
                                                                    (strips name & nationalId)
```
-/

namespace Integration.Examples.MedicalPipeline

open Integration.Core
open Integration.Patterns

/-! ### Routing Predicates -/

def isValidRecord (r : PatientRecord) : Bool :=
  decide (0 < r.age)

def isPublicEligible (r : PatientRecord) : Bool :=
  r.consented && !r.restricted

/-! ### Composed 3-Stage EIP Pipeline -/

/-- Stage 1: Lossless validation filter (age > 0). -/
def medicalFilter : Machine PatientRecord (FilterOutcome PatientRecord) :=
  messageFilter isValidRecord

/-- Stage 2: Exclusive content-based router separating invalid, private, and research-eligible records. -/
def medicalRouter :
    Machine (FilterOutcome PatientRecord) ((PatientRecord ⊕ PatientRecord) ⊕ PatientRecord) :=
  contentBasedRouter (fun outcome =>
    match outcome with
    | FilterOutcome.discarded r => Sum.inl (Sum.inl r)
    | FilterOutcome.accepted r =>
      if isPublicEligible r then Sum.inr r
      else Sum.inl (Sum.inr r))

/-- Stage 3: Parallel identity for bypass ports + Message Translator stripping PII on research port. -/
def medicalAnonymizer :
    Machine ((PatientRecord ⊕ PatientRecord) ⊕ PatientRecord)
            ((PatientRecord ⊕ PatientRecord) ⊕ AnonymizedRecord) :=
  Machine.id (PatientRecord ⊕ PatientRecord) ⊕ₘ messageTranslator anonymizeRecord

/-- Stage 4: Merge typed sum ports into `PipelineOutput`. -/
def mergeMedicalPorts : (PatientRecord ⊕ PatientRecord) ⊕ AnonymizedRecord → PipelineOutput
  | .inl (.inl r) => .invalidAudit r
  | .inl (.inr r) => .hospitalVault r
  | .inr anon => .publicResearch anon

/-- Complete Clinical Data Anonymization Pipeline built purely by composing EIP patterns. -/
def medicalPipeline : Machine PatientRecord PipelineOutput :=
  medicalFilter >>> medicalRouter >>> medicalAnonymizer >>> messageTranslator mergeMedicalPorts

end Integration.Examples.MedicalPipeline
