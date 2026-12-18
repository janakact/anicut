import Integration.Core.Machine
import Integration.Core.Laws
import Integration.Core.Properties
import Integration.Components.Envelope

/-!
# EIP Pattern 1: Message Translator (Class 2 — Pure Morphism)

Transforms a message of type `I` into a message of type `O` using a pure function `f : I → O`.
Derived directly from `Machine.lift` with zero new primitives.
-/

namespace Integration.Patterns

open Integration.Core
open Integration.Components

/-- Message Translator: lifts a pure transformation `f : I → O` into a stateless `Machine`. -/
def messageTranslator {I O : Type} (f : I → O) : Machine I O :=
  Machine.lift f

/-- Envelope-preserving Message Translator: transforms payload while preserving `corrId`. -/
def envelopeTranslator {K P Q : Type} (f : P → Q) : Machine (Envelope K P) (Envelope K Q) :=
  messageTranslator (fun e => { corrId := e.corrId, payload := f e.payload })

/-- Every output in a trace corresponds directly to the input under `f`. -/
theorem messageTranslator_trace {I O : Type} (f : I → O) (xs : List I) :
    ((messageTranslator f).trace xs).2 = xs.map f := by
  simp [messageTranslator, Machine.trace]

/-- Two chained Message Translators fuse into a single translator (verified optimization). -/
def messageTranslator_fusion {I J K : Type} (f : I → J) (g : J → K) :
    Bisim (messageTranslator f >>> messageTranslator g) (messageTranslator (fun i => g (f i))) :=
  Bisim.lift_seq_lift f g

/-- Conservation: any measure preserved by `f` is conserved by `messageTranslator f`. -/
theorem messageTranslator_conserves {I O : Type} (f : I → O) (μI : I → Nat) (μO : O → Nat)
    (hf : ∀ i, μO (f i) = μI i) :
    Conserves (messageTranslator f) μI (fun _ => 0) μO :=
  Conserves.lift f μI μO hf

/-- An `envelopeTranslator` conserves every correlation key `target` without loss. -/
theorem envelopeTranslator_conserves_key {K P Q : Type} [BEq K] (f : P → Q) (target : K) :
    Conserves (envelopeTranslator f)
      (envelopeKeyWeight target)
      (fun _ => 0)
      (envelopeKeyWeight target) :=
  messageTranslator_conserves _ _ _ (fun _ => rfl)

end Integration.Patterns
