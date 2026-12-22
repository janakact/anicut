/-!
# Shared Pure Domain Kernel IR (`Anicut/Compile/KernelIR.lean`)

Target-independent first-order intermediate representation for pure deterministic Lean 4
domain kernels (`structure`, `inductive`, `Nat`/`Int`/`Bool`/`String`/`Option`/`List`,
pure arithmetic, pattern matching, list folds, and client `Machine.step` / `rebase`).

Decouples the Lean domain definitions from target emitters:
- `Anicut/Compile/TsEmit.lean` emits strict zero-dependency TypeScript for Web/PWA/Mobile.
- Future emitters (e.g., `RustEmit.lean` for `wasm32-unknown-unknown` / `UniFFI`) consume
  this exact same IR.
-/

namespace Anicut.Compile

/-- First-order types supported by shared client/server pure kernels. -/
inductive KType where
  | nat
  | int
  | bool
  | string
  | option (inner : KType)
  | list   (elem : KType)
  | named  (name : String)
  deriving Repr, BEq

/-- Record or tagged-union type declaration exported to client targets. -/
inductive KTypeDecl where
  | structDecl (name : String) (fields : List (String × KType)) (doc : String := "")
  | enumDecl   (name : String) (variants : List (String × List (String × KType))) (doc : String := "")
  deriving Repr

/-- Binary operators with exact Lean 4 semantics. -/
inductive KBinOp where
  | natAdd | natSub | natMul | natDiv | natMod
  | intAdd | intSub | intMul | intDiv
  | eq | neq | lt | le | gt | ge
  | and | or | strConcat
  deriving Repr, BEq

/-- First-order pure expressions with explicit structural termination. -/
inductive KExpr where
  | var        (name : String)
  | litNat     (n : Nat)
  | litInt     (n : Int)
  | litBool    (b : Bool)
  | litStr     (s : String)
  | litNone
  | litSome    (e : KExpr)
  | litList    (elems : List KExpr)
  | field      (obj : KExpr) (fieldName : String)
  | mkStruct   (typeName : String) (fields : List (String × KExpr))
  | mkVariant  (tag : String) (fields : List (String × KExpr))
  | binOp      (op : KBinOp) (lhs rhs : KExpr)
  | notExpr    (e : KExpr)
  | negInt     (e : KExpr)
  | ofNat      (e : KExpr)
  | ite        (cond thenE elseE : KExpr)
  | letIn      (name : String) (val body : KExpr)
  | call       (fnName : String) (args : List KExpr)
  | listFoldl  (accName itemName : String) (stepBody init listE : KExpr)
  | listMap    (itemName : String) (body listE : KExpr)
  | listFilter (itemName : String) (pred listE : KExpr)
  | listAppend (lhs rhs : KExpr)
  | listLen    (listE : KExpr)
  | matchTag   (scrutinee : KExpr) (cases : List (String × KExpr)) (defaultCase : Option KExpr)
  deriving Repr

/-- Pure function exported to client targets. -/
structure KFn where
  name    : String
  params  : List (String × KType)
  retType : KType
  body    : KExpr
  doc     : String := ""
  deriving Repr

/-- Complete shared pure domain kernel module ready for client code emission. -/
structure KModule where
  name      : String
  doc       : String := ""
  types     : List KTypeDecl
  functions : List KFn
  deriving Repr

end Anicut.Compile
