import Integration.Examples.MedicalPipeline
import Integration.Examples.WidgetGadgetOrder
import Integration.Examples.OrderGateway

/-!
# CI Verification Gate (`CheckSpecs.lean`)

**HUMAN-OWNED VERIFICATION GATE.**
Ensures every agent-implemented pipeline discharges its corresponding human-locked
specification contract (`Spec.lean`) and prints all axioms used by each witness.

Run via `scripts/verify_specs.sh`: any occurrence of `sorryAx` or custom axioms
fails the build immediately.
-/

namespace Integration.Examples.CheckSpecs

open Integration.Examples.MedicalPipeline
open Integration.Examples.WidgetGadgetOrder
open Integration.Examples.OrderGateway

/-- Type-level contract checks (fail to compile if any Spec theorem is missing or weakened). -/
example : VerifiedMedicalPipeline := verifiedMedicalPipeline
example (n : Nat) : VerifiedWidgetGadgetProcessor n := verifiedWidgetGadgetProcessor n
example : VerifiedOrderGateway := verifiedOrderGateway

#print axioms verifiedMedicalPipeline
#print axioms verifiedWidgetGadgetProcessor
#print axioms verifiedOrderGateway

end Integration.Examples.CheckSpecs
