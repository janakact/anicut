import Lean
import Integration.Compile.Manifest

/-!
# Compile-Time Kernel Reflection for Formal Theorems (`Reflect.lean`)

Provides the elaborator term `kernelTheorem% <ident> "<title>"`, which inspects the live
Lean 4 kernel `Environment` at compile time to extract:
1. The exact declaration name.
2. The real `/-- ... -/` docstring comment directly from the Lean source file.
3. The exact pretty-printed formal type signature from the kernel.
4. All axioms used (`Lean.collectAxioms`), computing `verified := true` ONLY when zero
   `sorryAx` and zero custom axioms are present.

This guarantees the theorem statements, descriptions, and verification badges rendered in
the HTML simulator can **never** drift from the actual Lean kernel proofs.
-/

namespace Integration.Compile.Reflect

open Lean Elab Term Meta

private def isStandardAxiom (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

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

  let mkStr (s : String) : Expr := mkStrLit s
  let mkBool (b : Bool) : Expr :=
    if b then mkConst ``Bool.true else mkConst ``Bool.false
  let rec mkStrList : List String → Expr
    | [] => mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``String)
    | s :: ss =>
      mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``String) (mkStr s) (mkStrList ss)

  let titleStr := titleLit.getString
  let res := mkAppN (mkConst ``Integration.Compile.TheoremSpec.mk) #[
    mkStr declName.toString,
    mkStr titleStr,
    mkStr docStr,
    mkStr typeStr,
    mkStrList axiomNames,
    mkBool verified
  ]
  return res

end Integration.Compile.Reflect
