import Integration.Core.Machine
import Integration.Core.Properties
import Integration.Components.Envelope

/-!
# EIP Pattern 4: Splitter (Class 4 — Multi-Output `List`-Kleisli Morphism)

Decomposes a composite message into zero, one, or many fragments.
Includes both:
- `splitter`: generic `List`-Kleisli decomposition.
- `envelopeSplitter`: tags each emitted `Fragment K Q` with the originating `corrId`,
  0-based `seqIndex`, and `seqSize`.
-/

namespace Integration.Patterns

open Integration.Core
open Integration.Components

/-- Generic Splitter: lifts a decomposition `decompose : M → List F` into a stateless machine. -/
def splitter {M F : Type} (decompose : M → List F) : Machine M F :=
  Machine.liftMany decompose

/-- Helper that attaches sequence indices `[start, start+1, ...]` and `total` to items. -/
def indexFragments {K Q : Type} (corrId : K) (total : Nat) : Nat → List Q → List (Fragment K Q)
  | _, [] => []
  | idx, q :: qs =>
    { corrId := corrId, seqIndex := idx, seqSize := total, payload := q } ::
      indexFragments corrId total (idx + 1) qs

/-- Sequence-aware Envelope Splitter preserving correlation IDs and fragment counts. -/
def envelopeSplitter {K P Q : Type} (decompose : P → List Q) :
    Machine (Envelope K P) (Fragment K Q) :=
  splitter (fun e =>
    let items := decompose e.payload
    indexFragments e.corrId items.length 0 items)

theorem indexFragments_length {K Q : Type} (corrId : K) (total start : Nat) (qs : List Q) :
    (indexFragments corrId total start qs).length = qs.length := by
  induction qs generalizing start with
  | nil => rfl
  | cons q qs ih => simp [indexFragments, ih]

theorem indexFragments_payloads {K Q : Type} (corrId : K) (total start : Nat) (qs : List Q) :
    (indexFragments corrId total start qs).map Fragment.payload = qs := by
  induction qs generalizing start with
  | nil => rfl
  | cons q qs ih => simp [indexFragments, ih]

theorem indexFragments_meta {K Q : Type} (corrId : K) (total start : Nat) (qs : List Q)
    (f : Fragment K Q) (hf : f ∈ indexFragments corrId total start qs) :
    f.corrId = corrId ∧ f.seqSize = total ∧ start ≤ f.seqIndex ∧ f.seqIndex < start + qs.length := by
  induction qs generalizing start with
  | nil => simp [indexFragments] at hf
  | cons q qs ih =>
    simp only [indexFragments, List.mem_cons] at hf
    rcases hf with rfl | htail
    · refine ⟨rfl, rfl, Nat.le_refl _, ?_⟩
      simp only [List.length_cons]
      omega
    · have ⟨hc, hs, hlo, hhi⟩ := ih (start + 1) htail
      refine ⟨hc, hs, ?_, ?_⟩
      · omega
      · simp only [List.length_cons]
        omega

/-- Trace characterization of `splitter`. -/
theorem splitter_trace {M F : Type} (decompose : M → List F) (xs : List M) :
    ((splitter decompose).trace xs).2 = xs.flatMap decompose := by
  simp [splitter, Machine.trace]

/-- Information conservation for `splitter`: holds whenever decomposition preserves weight. -/
theorem splitter_conserves {M F : Type} (decompose : M → List F) (μM : M → Nat) (μF : F → Nat)
    (hpres : ∀ m, listWeight μF (decompose m) = μM m) :
    Conserves (splitter decompose) μM (fun _ => 0) μF :=
  Conserves.liftMany decompose μM μF hpres

/-- Every fragment emitted by `envelopeSplitter` has exact payloads, correlation ID, and valid index. -/
theorem envelopeSplitter_sound {K P Q : Type} (decompose : P → List Q) (e : Envelope K P) :
    let frags := ((envelopeSplitter decompose).step () e).2
    frags.length = (decompose e.payload).length ∧
    frags.map Fragment.payload = decompose e.payload ∧
    ∀ f ∈ frags, f.corrId = e.corrId ∧ f.seqSize = (decompose e.payload).length ∧
      f.seqIndex < f.seqSize := by
  change (indexFragments e.corrId (decompose e.payload).length 0 (decompose e.payload)).length =
           (decompose e.payload).length ∧
         (indexFragments e.corrId (decompose e.payload).length 0 (decompose e.payload)).map Fragment.payload =
           decompose e.payload ∧
         ∀ f ∈ indexFragments e.corrId (decompose e.payload).length 0 (decompose e.payload),
           f.corrId = e.corrId ∧ f.seqSize = (decompose e.payload).length ∧ f.seqIndex < f.seqSize
  refine ⟨indexFragments_length _ _ _ _, indexFragments_payloads _ _ _ _, ?_⟩
  intro f hf
  have ⟨hc, hs, _, hhi⟩ := indexFragments_meta _ _ _ _ f hf
  refine ⟨hc, hs, ?_⟩
  omega

/-- Conservation for `envelopeSplitter`: payload-level weight is conserved across split fragments. -/
theorem envelopeSplitter_conserves (K : Type) {P Q : Type} (decompose : P → List Q)
    (μP : P → Nat) (μQ : Q → Nat)
    (hpres : ∀ p, listWeight μQ (decompose p) = μP p) :
    Conserves (@envelopeSplitter K P Q decompose)
      (fun e => μP e.payload)
      (fun _ => 0)
      (fun f => μQ f.payload) := by
  apply splitter_conserves
  intro e
  have hmap :
      (indexFragments e.corrId (decompose e.payload).length 0 (decompose e.payload)).map
        (fun f => μQ f.payload) = (decompose e.payload).map μQ := by
    have hcomp :
        (indexFragments e.corrId (decompose e.payload).length 0 (decompose e.payload)).map
          (fun f => μQ f.payload) =
        ((indexFragments e.corrId (decompose e.payload).length 0 (decompose e.payload)).map
          Fragment.payload).map μQ := by
      rw [List.map_map]
      rfl
    rw [hcomp, indexFragments_payloads]
  change ((indexFragments e.corrId (decompose e.payload).length 0 (decompose e.payload)).map
      (fun f => μQ f.payload)).sum = μP e.payload
  rw [hmap]
  exact hpres e.payload

end Integration.Patterns
