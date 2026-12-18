import Integration.Examples.MedicalPipeline.Pipeline

/-!
# Clinical Data Anonymization Pipeline — Formal Proofs (`Proofs.lean`)

**AGENT-EDITABLE PROOFS.** Discharges every frozen theorem declared in
`Integration.Examples.MedicalPipeline.Spec` (`VerifiedMedicalPipeline`),
plus verified single-pass fusion (`Bisim`).
-/

namespace Integration.Examples.MedicalPipeline

open Integration.Core
open Integration.Patterns

/-! ### Proof 1: Verified Single-Pass Fusion (`Bisim`) -/

/-- Single fused pure function equivalent to the entire 4-stage pipeline. -/
def fusedMedicalStep (r : PatientRecord) : PipelineOutput :=
  if isValidRecord r then
    if isPublicEligible r then .publicResearch (anonymizeRecord r)
    else .hospitalVault r
  else .invalidAudit r

/--
**Verified Pipeline Fusion Optimization:**
The 4-stage composed pipeline (`Filter >>> Router >>> Anonymizer >>> Merge`) is
bisimilar (observationally identical on every trace) to a single fused pass `fusedMedicalStep`.
-/
def medicalPipeline_fuses_to_single_pass :
    Bisim medicalPipeline (Machine.lift fusedMedicalStep) where
  rel _ _ := True
  init_rel := trivial
  step_rel s _ r _ := by
    rcases s with ⟨u1, u2, ⟨u3, u4⟩, u5⟩
    refine ⟨trivial, ?_⟩
    by_cases hv : isValidRecord r = true
    · by_cases he : isPublicEligible r = true <;>
      · simp [medicalPipeline, medicalFilter, medicalRouter, medicalAnonymizer,
              messageFilter, contentBasedRouter, messageTranslator,
              mergeMedicalPorts, fusedMedicalStep,
              Machine.seq, Machine.sum, Machine.id, Machine.lift, Machine.liftMany,
              Machine.runList, hv, he]
    · simp [medicalPipeline, medicalFilter, medicalRouter, medicalAnonymizer,
            messageFilter, contentBasedRouter, messageTranslator,
            mergeMedicalPorts, fusedMedicalStep,
            Machine.seq, Machine.sum, Machine.id, Machine.lift, Machine.liftMany,
            Machine.runList, hv]

/-- Exact trace characterization derived directly from fusion bisimulation. -/
theorem medicalPipeline_trace (xs : List PatientRecord) :
    (medicalPipeline.trace xs).2 = xs.map fusedMedicalStep := by
  rw [medicalPipeline_fuses_to_single_pass.trace_outputs_eq xs]
  simp [Machine.trace]

/-! ### Proof 2: Consent & Privacy Non-Leakage -/

/-- Every record reaching Public Research must originate from a submitted patient with
    positive age, explicit consent, non-restricted status, and stripped PII (`anonymizeRecord`). -/
theorem medicalPipeline_public_only_consented (xs : List PatientRecord) (anon : AnonymizedRecord)
    (h : PipelineOutput.publicResearch anon ∈ (medicalPipeline.trace xs).2) :
    ∃ r ∈ xs, 0 < r.age ∧ r.consented = true ∧ r.restricted = false ∧
      anon = anonymizeRecord r := by
  rw [medicalPipeline_trace] at h
  rcases List.mem_map.mp h with ⟨r, hrMem, hEq⟩
  unfold fusedMedicalStep at hEq
  by_cases hv : isValidRecord r = true
  · by_cases he : isPublicEligible r = true
    · simp only [hv, he, ↓reduceIte, PipelineOutput.publicResearch.injEq] at hEq
      have hage : 0 < r.age := by simpa [isValidRecord] using hv
      have ⟨hcons, hrest⟩ : r.consented = true ∧ r.restricted = false := by
        simpa [isPublicEligible, Bool.and_eq_true] using he
      exact ⟨r, hrMem, hage, hcons, hrest, hEq.symm⟩
    · simp [hv, he] at hEq
  · simp [hv] at hEq

/-- If every submitted patient record is invalid (`age = 0`), unconsented, or restricted,
    zero records can ever appear on the Public Research Feed. -/
theorem medicalPipeline_unconsented_never_public (xs : List PatientRecord)
    (hAllPrivate : ∀ r ∈ xs, r.age = 0 ∨ r.consented = false ∨ r.restricted = true) :
    ∀ anon, PipelineOutput.publicResearch anon ∉ (medicalPipeline.trace xs).2 := by
  intro anon hmem
  rcases medicalPipeline_public_only_consented xs anon hmem with ⟨r, hrMem, hage, hcons, hrest, _⟩
  rcases hAllPrivate r hrMem with hzero | hnocons | hisrest
  · omega
  · simp [hcons] at hnocons
  · simp [hrest] at hisrest

/-! ### Proof 3: Zero Record Loss (Compositional Conservation) -/

/-- Compositional conservation: every submitted patient record exits on exactly one output
    channel (`invalidAudit`, `hospitalVault`, or `publicResearch`) — zero silent drops. -/
theorem medicalPipeline_conserves_record :
    Conserves medicalPipeline (fun _ => 1) (fun _ => 0) (fun _ => 1) := by
  have h1 : Conserves medicalFilter (fun _ => 1) (fun _ => 0) (fun _ => 1) :=
    messageFilter_conserves isValidRecord (fun _ => 1)
  have h2 : Conserves medicalRouter (fun _ => 1) (fun _ => 0)
      (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 1)) (fun _ => 1)) := by
    apply contentBasedRouter_conserves
    intro out
    cases out with
    | discarded _ => rfl
    | accepted r => cases h : isPublicEligible r <;> simp [h]
  have h3 : Conserves medicalAnonymizer
      (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 1)) (fun _ => 1))
      (fun _ => 0 + 0)
      (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 1)) (fun _ => 1)) :=
    Conserves.sum (Conserves.id (Sum.elim (fun _ => 1) (fun _ => 1)))
                  (messageTranslator_conserves anonymizeRecord (fun _ => 1) (fun _ => 1) (fun _ => rfl))
  have h4 : Conserves (messageTranslator mergeMedicalPorts)
      (Sum.elim (Sum.elim (fun _ => 1) (fun _ => 1)) (fun _ => 1))
      (fun _ => 0)
      (fun _ => 1) := by
    apply messageTranslator_conserves
    intro x
    rcases x with (r | r) | anon <;> rfl
  have hComp := Conserves.seq h1 (Conserves.seq h2 (Conserves.seq h3 h4))
  exact {
    step_conserves := fun s i => by
      have h := hComp.step_conserves s i
      change 0 + 1 = 0 + listWeight (fun _ => 1) (medicalPipeline.step s i).2
      change 0 + (0 + (0 + 0 + 0)) + 1 =
        0 + (0 + (0 + 0 + 0)) + listWeight (fun _ => 1) (medicalPipeline.step s i).2 at h
      omega
  }

theorem medicalPipeline_count_preserved (xs : List PatientRecord) :
    (medicalPipeline.trace xs).2.length = xs.length := by
  have h := medicalPipeline_conserves_record.trace xs
  have hLen : ∀ {α : Type} (l : List α), listWeight (fun _ => 1) l = l.length := by
    intro α l
    induction l with
    | nil => rfl
    | cons _ t ih => simp [listWeight_cons, ih]; omega
  rw [hLen, hLen] at h
  omega

/-! ### Contract Witness (Discharges `Spec.lean`) -/

/-- Certified witness proving `medicalPipeline` satisfies every law in `VerifiedMedicalPipeline`. -/
def verifiedMedicalPipeline : VerifiedMedicalPipeline where
  pipeline := medicalPipeline
  stateWeight := fun _ => 0
  public_only_consented := medicalPipeline_public_only_consented
  unconsented_never_public := medicalPipeline_unconsented_never_public
  conserves_record := medicalPipeline_conserves_record
  count_preserved := medicalPipeline_count_preserved

end Integration.Examples.MedicalPipeline
