import Lean
import Anicut.Core.SchemaEvolution
import Anicut.Compile.Manifest

/-!
# Compile-Time Kernel Reflection for Formal Theorems & Schema Migrations (`Reflect.lean`)

Provides two compile-time kernel reflection elaborators:
1. `kernelTheorem% <ident> "<title>"`: inspects the live Lean 4 kernel `Environment` to extract
   declaration name, docstring, pretty-printed statement, axioms, and `verified` status.
2. `kernelMigration% <ident> <fromVer> <toVer>`: inspects a verified `LosslessMigration`,
   `AuditedMigration`, or `MigrationWitness` declaration directly from the Lean 4 kernel to
   produce a `MigrationAuditEntry` whose `classification`, `impacts`, `axioms`, and `verified`
   flag can **never** drift from the actual Lean proof.
-/

namespace Anicut.Compile.Reflect

open Lean Elab Term Meta

private def isStandardAxiom (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

private def mkBoolExpr (b : Bool) : Expr :=
  if b then mkConst ``Bool.true else mkConst ``Bool.false

private def mkStrListExpr : List String → Expr
  | [] => mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``String)
  | s :: ss =>
    mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``String) (mkStrLit s) (mkStrListExpr ss)

/-- Compile-time macro extracting a `TheoremSpec` directly from the Lean 4 kernel. -/
elab "kernelTheorem%" declIdent:ident titleLit:str : term => do
  let declName ← realizeGlobalConstNoOverloadWithInfo declIdent
  let env ← getEnv
  let some cinfo := env.find? declName
    | throwError "Declaration `{declName}` not found in Lean environment"
  let docStr := (← findDocString? env declName).getD "" |>.trimAscii |>.toString
  let typeFmt ← ppExpr cinfo.type
  let typeStr := typeFmt.pretty 76
  let axiomsArr ← Lean.collectAxioms declName
  let axiomsList := axiomsArr.toList
  let verified := axiomsList.all isStandardAxiom
  let axiomNames := axiomsList.map (fun n => n.toString)

  let titleStr := titleLit.getString
  let res := mkAppN (mkConst ``Anicut.Compile.TheoremSpec.mk) #[
    mkStrLit declName.toString,
    mkStrLit titleStr,
    mkStrLit docStr,
    mkStrLit typeStr,
    mkStrListExpr axiomNames,
    mkBoolExpr verified
  ]
  return res

/--
Compile-time macro extracting a `MigrationAuditEntry` directly from a verified
`LosslessMigration`, `AuditedMigration`, or `MigrationWitness` declaration in the Lean 4 kernel.
-/
elab "kernelMigration%" declIdent:ident fromVer:num toVer:num : term => do
  let declName ← realizeGlobalConstNoOverloadWithInfo declIdent
  let env ← getEnv
  let some cinfo := env.find? declName
    | throwError "Declaration `{declName}` not found in Lean environment"
  let ty ← whnf cinfo.type
  let headName := ty.getAppFn.constName?
  let impactsTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``Anicut.Core.FieldImpact)
  let (classExpr, impactsExpr) ← match headName with
    | some ``Anicut.Core.LosslessMigration =>
      let imp ← elabTerm (← `(Anicut.Core.LosslessMigration.impacts $declIdent)) (some impactsTy)
      pure (mkStrLit "LOSSLESS", imp)
    | some ``Anicut.Core.AuditedMigration =>
      let imp ← elabTerm (← `(Anicut.Core.AuditedMigration.impacts $declIdent)) (some impactsTy)
      pure (mkStrLit "EXPLICIT_IMPACT", imp)
    | some ``Anicut.Core.MigrationWitness =>
      let cls ← elabTerm (← `(Anicut.Core.MigrationWitness.classification $declIdent)) (some (mkConst ``String))
      let imp ← elabTerm (← `(Anicut.Core.MigrationWitness.impacts $declIdent)) (some impactsTy)
      pure (cls, imp)
    | _ =>
      throwError "Declaration `{declName}` must have type `LosslessMigration`, `AuditedMigration`, or `MigrationWitness`, got `{← ppExpr ty}`"
  let axiomsArr ← Lean.collectAxioms declName
  let axiomsList := axiomsArr.toList
  let verified := axiomsList.all isStandardAxiom
  let axiomNames := axiomsList.map (fun n => n.toString)

  let res := mkAppN (mkConst ``Anicut.Compile.MigrationAuditEntry.mk) #[
    mkNatLit fromVer.getNat,
    mkNatLit toVer.getNat,
    classExpr,
    impactsExpr,
    mkStrLit declName.toString,
    mkStrListExpr axiomNames,
    mkBoolExpr verified
  ]
  return res

end Anicut.Compile.Reflect
