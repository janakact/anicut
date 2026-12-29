/-!
# Formally Verified Schema Evolution (`Anicut/Core/SchemaEvolution.lean`)

First-class, kernel-checked schema migrations distinguishing:
1. **`LosslessMigration V1 V2`**: proves mathematically that zero bits of `V1` are lost
   (`∀ x, down (up x) = x`), with automatic transitivity across multi-hop upgrades.
2. **`AuditedMigration V1 V2 Kept`**: allows intentionally lossy or narrowing upgrades while
   requiring every affected field to be explicitly listed in `impacts` and proving that the
   entire preserved sub-schema `Kept` is carried across with zero loss (`projectNew (up x) = projectOld x`).
   An optional stronger predicate `IsLossContained` can also be proved when dropped fields have
   zero influence on `V2`.
3. **`MigrationChain Schema vFrom vTo`**: composable multi-hop chains (`v1 → v2 → ... → vK`)
   whose `up` transform, `isLossless` classification, and `impacts` list compose automatically.
4. **`SchemaRegistry Schema minVer curVer`**: step-by-step registry covering an active sliding
   support window `[minVer .. curVer]`, automatically synthesizing multi-hop `MigrationChain`s.

Zero external dependencies, zero `sorry`, standard Lean axioms only.
-/

namespace Anicut.Core

/-- Explicit classification of how a schema upgrade affects a specific field or variant. -/
inductive FieldImpact where
  | added       (field : String) (defaultRule : String)
  | renamed     (oldField newField : String)
  | transformed (field : String) (description : String)
  | narrowed    (field : String) (lossDescription : String)
  | dropped     (field : String) (reason : String)
  deriving Repr, DecidableEq

/-- True iff the declared field impact represents narrowing or dropping data. -/
def FieldImpact.isLossy : FieldImpact → Bool
  | .narrowed _ _ => true
  | .dropped _ _  => true
  | _             => false

/-- Strictly lossless schema migration: Lean proves zero bits of `V1` can be lost. -/
structure LosslessMigration (V1 V2 : Type) where
  up        : V1 → V2
  down      : V2 → V1
  roundtrip : ∀ x : V1, down (up x) = x
  impacts   : List FieldImpact := []

namespace LosslessMigration

/-- Identity lossless migration on any type `V`. -/
def id (V : Type) : LosslessMigration V V where
  up        := fun x => x
  down      := fun x => x
  roundtrip := fun _ => rfl
  impacts   := []

/-- Transitivity of losslessness: composing two lossless migrations yields a lossless migration. -/
def comp {V1 V2 V3 : Type}
    (m12 : LosslessMigration V1 V2) (m23 : LosslessMigration V2 V3) :
    LosslessMigration V1 V3 where
  up        := fun x => m23.up (m12.up x)
  down      := fun z => m12.down (m23.down z)
  roundtrip := fun x => by
    simp [m23.roundtrip, m12.roundtrip]
  impacts   := m12.impacts ++ m23.impacts

/-- Any lossless migration's `up` function is injective (no two distinct `V1` values collapse). -/
theorem up_injective {V1 V2 : Type} (m : LosslessMigration V1 V2) {x y : V1}
    (h : m.up x = m.up y) : x = y := by
  have h1 := congrArg m.down h
  simpa [m.roundtrip] using h1

/-- Lift a lossless migration over `Option`. -/
def mapOption {V1 V2 : Type} (m : LosslessMigration V1 V2) :
    LosslessMigration (Option V1) (Option V2) where
  up        := Option.map m.up
  down      := Option.map m.down
  roundtrip := fun ox => by
    cases ox with
    | none => rfl
    | some x => simp [m.roundtrip]
  impacts   := m.impacts

/-- Lift a lossless migration over `List`. -/
def mapList {V1 V2 : Type} (m : LosslessMigration V1 V2) :
    LosslessMigration (List V1) (List V2) where
  up        := List.map m.up
  down      := List.map m.down
  roundtrip := fun xs => by
    induction xs with
    | nil => rfl
    | cons x rest ih => simp [m.roundtrip, ih]
  impacts   := m.impacts

end LosslessMigration

/--
Audited (potentially lossy) schema migration:
Allows intentionally dropping, narrowing, or lossily transforming fields while requiring:
1. Every affected field is explicitly declared in `impacts`.
2. The preserved sub-schema `Kept` is carried across with **zero silent data loss**
   (`∀ x, projectNew (up x) = projectOld x`).
-/
structure AuditedMigration (V1 V2 Kept : Type) where
  up             : V1 → V2
  projectOld     : V1 → Kept
  projectNew     : V2 → Kept
  impacts        : List FieldImpact
  preserves_kept : ∀ x : V1, projectNew (up x) = projectOld x

namespace AuditedMigration

/--
Optional stronger isolation guarantee: two `V1` values agreeing on `Kept` must migrate to
identical `V2` values (proving dropped fields have zero side-effect on any surviving field).
-/
def IsLossContained {V1 V2 Kept : Type} (m : AuditedMigration V1 V2 Kept) : Prop :=
  ∀ x y : V1, m.projectOld x = m.projectOld y → m.up x = m.up y

/-- View any `LosslessMigration V1 V2` as an `AuditedMigration` keeping the entire `V1` schema. -/
def ofLossless {V1 V2 : Type} (m : LosslessMigration V1 V2) :
    AuditedMigration V1 V2 V1 where
  up             := m.up
  projectOld     := fun x => x
  projectNew     := m.down
  impacts        := m.impacts
  preserves_kept := m.roundtrip

theorem ofLossless_isLossContained {V1 V2 : Type} (m : LosslessMigration V1 V2) :
    (ofLossless m).IsLossContained := by
  intro x y h
  exact congrArg m.up h

/-- Post-compose an `AuditedMigration` with a `LosslessMigration`, preserving the same `Kept` sub-schema. -/
def compLossless {V1 V2 V3 Kept : Type}
    (m12 : AuditedMigration V1 V2 Kept) (m23 : LosslessMigration V2 V3) :
    AuditedMigration V1 V3 Kept where
  up             := fun x => m23.up (m12.up x)
  projectOld     := m12.projectOld
  projectNew     := fun z => m12.projectNew (m23.down z)
  impacts        := m12.impacts ++ m23.impacts
  preserves_kept := fun x => by
    simp [m23.roundtrip, m12.preserves_kept]

/-- Pre-compose a `LosslessMigration` with an `AuditedMigration`, preserving `Kept`. -/
def preCompLossless {V1 V2 V3 Kept : Type}
    (m12 : LosslessMigration V1 V2) (m23 : AuditedMigration V2 V3 Kept) :
    AuditedMigration V1 V3 Kept where
  up             := fun x => m23.up (m12.up x)
  projectOld     := fun x => m23.projectOld (m12.up x)
  projectNew     := m23.projectNew
  impacts        := m12.impacts ++ m23.impacts
  preserves_kept := fun x => m23.preserves_kept (m12.up x)

/-- Compose two `AuditedMigration`s sharing a common `Kept` projection. -/
def compSameKept {V1 V2 V3 Kept : Type}
    (m12 : AuditedMigration V1 V2 Kept) (m23 : AuditedMigration V2 V3 Kept)
    (hCompat : ∀ y : V2, m23.projectOld y = m12.projectNew y) :
    AuditedMigration V1 V3 Kept where
  up             := fun x => m23.up (m12.up x)
  projectOld     := m12.projectOld
  projectNew     := m23.projectNew
  impacts        := m12.impacts ++ m23.impacts
  preserves_kept := fun x => by
    rw [m23.preserves_kept, hCompat, m12.preserves_kept]

end AuditedMigration

/-- Unified migration witness with compile-time lossless vs. explicitly audited classification. -/
inductive MigrationWitness (V1 V2 : Type) : Type 1 where
  | lossless (m : LosslessMigration V1 V2)
  | audited  {Kept : Type} (m : AuditedMigration V1 V2 Kept)

namespace MigrationWitness

/-- Executable forward schema transform `V1 → V2` (lives in `Type 0`). -/
def up {V1 V2 : Type} : MigrationWitness V1 V2 → V1 → V2
  | .lossless m => m.up
  | .audited m  => m.up

/-- True iff the witness carries a kernel proof of strict losslessness. -/
def isLossless {V1 V2 : Type} : MigrationWitness V1 V2 → Bool
  | .lossless _ => true
  | .audited _  => false

/-- Declared field impacts recorded on this migration hop. -/
def impacts {V1 V2 : Type} : MigrationWitness V1 V2 → List FieldImpact
  | .lossless m => m.impacts
  | .audited m  => m.impacts

/-- Canonical release-audit classification string. -/
def classification {V1 V2 : Type} (w : MigrationWitness V1 V2) : String :=
  if w.isLossless then "LOSSLESS" else "EXPLICIT_IMPACT"

end MigrationWitness

/--
Composable multi-hop migration chain over a version-indexed schema family `Schema : Nat → Type`.
Supports arbitrary version jumps (`v1 → v2 → ... → vK`) with automatic `up`, `isLossless`,
and `impacts` composition.
-/
inductive MigrationChain (Schema : Nat → Type) : Nat → Nat → Type 1 where
  | refl (v : Nat) : MigrationChain Schema v v
  | step {v1 v2 v3 : Nat}
      (w : MigrationWitness (Schema v1) (Schema v2))
      (rest : MigrationChain Schema v2 v3) :
      MigrationChain Schema v1 v3

namespace MigrationChain

/-- Lift a single `MigrationWitness` into a one-hop `MigrationChain`. -/
def single {Schema : Nat → Type} {v1 v2 : Nat}
    (w : MigrationWitness (Schema v1) (Schema v2)) :
    MigrationChain Schema v1 v2 :=
  .step w (.refl v2)

/-- Executable multi-hop forward transform `Schema v1 → Schema v2`. -/
def up {Schema : Nat → Type} : ∀ {v1 v2 : Nat}, MigrationChain Schema v1 v2 → Schema v1 → Schema v2
  | _, _, .refl _, x        => x
  | _, _, .step w rest, x   => rest.up (w.up x)

/-- True iff every hop in the chain is strictly lossless. -/
def isLossless {Schema : Nat → Type} : ∀ {v1 v2 : Nat}, MigrationChain Schema v1 v2 → Bool
  | _, _, .refl _      => true
  | _, _, .step w rest => w.isLossless && rest.isLossless

/-- Concatenated list of all declared `FieldImpact`s across every hop in the chain. -/
def impacts {Schema : Nat → Type} : ∀ {v1 v2 : Nat}, MigrationChain Schema v1 v2 → List FieldImpact
  | _, _, .refl _      => []
  | _, _, .step w rest => w.impacts ++ rest.impacts

/-- Canonical release-audit classification for the full multi-hop chain. -/
def classification {Schema : Nat → Type} {v1 v2 : Nat} (c : MigrationChain Schema v1 v2) : String :=
  if c.isLossless then "LOSSLESS" else "EXPLICIT_IMPACT"

/-- Concatenate two adjacent migration chains (`v1 → v2` and `v2 → v3`) into `v1 → v3`. -/
def append {Schema : Nat → Type} :
    ∀ {v1 v2 v3 : Nat}, MigrationChain Schema v1 v2 → MigrationChain Schema v2 v3 → MigrationChain Schema v1 v3
  | _, _, _, .refl _, c2      => c2
  | _, _, _, .step w rest, c2 => .step w (rest.append c2)

theorem up_append {Schema : Nat → Type} {v1 v2 v3 : Nat}
    (c1 : MigrationChain Schema v1 v2) (c2 : MigrationChain Schema v2 v3) (x : Schema v1) :
    (c1.append c2).up x = c2.up (c1.up x) := by
  induction c1 with
  | refl _ => rfl
  | step w rest ih =>
    simp [append, up, ih]

theorem isLossless_append {Schema : Nat → Type} {v1 v2 v3 : Nat}
    (c1 : MigrationChain Schema v1 v2) (c2 : MigrationChain Schema v2 v3) :
    (c1.append c2).isLossless = (c1.isLossless && c2.isLossless) := by
  induction c1 with
  | refl _ => simp [append, isLossless]
  | step w rest ih =>
    simp [append, isLossless, ih, Bool.and_assoc]

theorem impacts_append {Schema : Nat → Type} {v1 v2 v3 : Nat}
    (c1 : MigrationChain Schema v1 v2) (c2 : MigrationChain Schema v2 v3) :
    (c1.append c2).impacts = c1.impacts ++ c2.impacts := by
  induction c1 with
  | refl _ => simp [append, impacts]
  | step w rest ih =>
    simp [append, impacts, ih, List.append_assoc]

/--
Extract a single proved `LosslessMigration (Schema v1) (Schema v2)` from any `MigrationChain`
whose hops are all lossless (`c.isLossless = true`).
-/
def toLossless {Schema : Nat → Type} :
    ∀ {v1 v2 : Nat} (c : MigrationChain Schema v1 v2),
      c.isLossless = true → LosslessMigration (Schema v1) (Schema v2)
  | v, _, .refl _, _ => LosslessMigration.id (Schema v)
  | _, _, .step w rest, h =>
    match w, h with
    | .lossless m, h =>
      have hRest : rest.isLossless = true := by
        simpa [isLossless, MigrationWitness.isLossless] using h
      m.comp (rest.toLossless hRest)
    | .audited _, h => by
      simp [isLossless, MigrationWitness.isLossless] at h

theorem toLossless_up {Schema : Nat → Type} {v1 v2 : Nat}
    (c : MigrationChain Schema v1 v2) (h : c.isLossless = true) (x : Schema v1) :
    (c.toLossless h).up x = c.up x := by
  induction c with
  | refl _ => rfl
  | step w rest ih =>
    cases w with
    | lossless m =>
      have hRest : rest.isLossless = true := by
        simpa [isLossless, MigrationWitness.isLossless] using h
      simp [toLossless, LosslessMigration.comp, up, MigrationWitness.up, ih hRest]
    | audited _ =>
      simp [isLossless, MigrationWitness.isLossless] at h

end MigrationChain

/--
Step-by-step schema registry over an active sliding window `[minVer .. curVer]`.
Given a single verified hop `v → v + 1` for every `v` in `[minVer .. curVer - 1]`,
automatically synthesizes multi-hop `MigrationChain`s from any supported `v` up to `curVer`.
-/
structure SchemaRegistry (Schema : Nat → Type) (minVer curVer : Nat) : Type 1 where
  hRange  : minVer ≤ curVer
  stepMig : (v : Nat) → minVer ≤ v → v < curVer → MigrationWitness (Schema v) (Schema (v + 1))

namespace SchemaRegistry

/-- Build the multi-hop `MigrationChain` from any supported version `v ∈ [minVer .. curVer]` to `curVer`. -/
def chainToCurrent {Schema : Nat → Type} {minVer curVer : Nat}
    (reg : SchemaRegistry Schema minVer curVer)
    (v : Nat) (hlo : minVer ≤ v) (hhi : v ≤ curVer) :
    MigrationChain Schema v curVer :=
  if hEq : v = curVer then
    cast (by rw [hEq]) (MigrationChain.refl curVer)
  else
    have hlt : v < curVer := Nat.lt_of_le_of_ne hhi hEq
    have hStepLo : minVer ≤ v + 1 := Nat.le_trans hlo (Nat.le_succ v)
    have hStepHi : v + 1 ≤ curVer := Nat.succ_le_of_lt hlt
    MigrationChain.step (reg.stepMig v hlo hlt) (chainToCurrent reg (v + 1) hStepLo hStepHi)
termination_by curVer - v
decreasing_by omega

/-- Executable multi-hop upgrade function from any supported version `v ∈ [minVer .. curVer]` to `curVer`. -/
def migrateToCurrent {Schema : Nat → Type} {minVer curVer : Nat}
    (reg : SchemaRegistry Schema minVer curVer)
    (v : Nat) (hlo : minVer ≤ v) (hhi : v ≤ curVer) (x : Schema v) : Schema curVer :=
  (reg.chainToCurrent v hlo hhi).up x

@[simp]
theorem migrateToCurrent_self {Schema : Nat → Type} {minVer curVer : Nat}
    (reg : SchemaRegistry Schema minVer curVer) (x : Schema curVer) :
    reg.migrateToCurrent curVer reg.hRange (Nat.le_refl curVer) x = x := by
  unfold migrateToCurrent
  rw [chainToCurrent]
  simp [MigrationChain.up]

theorem migrateToCurrent_step {Schema : Nat → Type} {minVer curVer : Nat}
    (reg : SchemaRegistry Schema minVer curVer)
    (v : Nat) (hlo : minVer ≤ v) (hlt : v < curVer) (x : Schema v) :
    reg.migrateToCurrent v hlo (Nat.le_of_lt hlt) x =
      reg.migrateToCurrent (v + 1) (Nat.le_trans hlo (Nat.le_succ v)) (Nat.succ_le_of_lt hlt)
        ((reg.stepMig v hlo hlt).up x) := by
  unfold migrateToCurrent
  rw [chainToCurrent]
  have hne : v ≠ curVer := Nat.ne_of_lt hlt
  simp [hne, MigrationChain.up]

end SchemaRegistry

end Anicut.Core
