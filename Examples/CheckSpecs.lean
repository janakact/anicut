import Examples.MedicalPipeline
import Examples.WidgetGadgetOrder
import Examples.OrderGateway
import Examples.GridArena
import Examples.DoubleEntryLedger
import Examples.DbBackedLedger
import Examples.SchemaEvolutionDemo

/-!
# CI Verification Gate (`CheckSpecs.lean`)

**HUMAN-OWNED VERIFICATION GATE.**
Ensures every agent-implemented backend discharges its corresponding human-locked
specification contract (`Spec.lean`) and prints all axioms used by each witness.

Run via `scripts/verify_specs.sh`: any occurrence of `sorryAx` or custom axioms
fails the build immediately.
-/

namespace Examples.CheckSpecs

open Examples.MedicalPipeline
open Examples.WidgetGadgetOrder
open Examples.OrderGateway
open Examples.GridArena
open Examples.DoubleEntryLedger
open Examples.DbBackedLedger
open Examples.SchemaEvolutionDemo

/-- Type-level contract checks (fail to compile if any Spec theorem is missing or weakened). -/
example : VerifiedMedicalPipeline := verifiedMedicalPipeline
example (n : Nat) : VerifiedWidgetGadgetProcessor n := verifiedWidgetGadgetProcessor n
example : VerifiedOrderGateway := verifiedOrderGateway
example : VerifiedGridArena := verifiedGridArena
example : VerifiedLedger := verifiedLedger
example : VerifiedDbLedger := verifiedDbLedger
example : VerifiedSchemaEvolutionDemo := verifiedSchemaEvolutionDemo

#print axioms verifiedMedicalPipeline
#print axioms verifiedWidgetGadgetProcessor
#print axioms verifiedOrderGateway
#print axioms verifiedGridArena
#print axioms verifiedLedger
#print axioms verifiedDbLedger
#print axioms verifiedSchemaEvolutionDemo

end Examples.CheckSpecs
