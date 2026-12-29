import Anicut.Core.Machine
import Anicut.Core.Properties
import Anicut.Core.SchemaEvolution

/-!
# Machine Evolution, Invariant Transport & Event Replay Commutation (`Anicut/Core/MachineEvolution.lean`)

Formal upgrade contracts between two versions of a deterministic stateful `Machine`:
1. **`InvariantUpgrade m1 m2 P1 P2`**: proves that migrating any valid `m1` state produces a
   valid `m2` state satisfying `P2`, automatically lifting across all reachable `m1` states
   and all subsequent `m2` traces.
2. **`MachineUpgrade m1 m2`**: proves that upcasting old commands/events commutes with state
   migration (`step_commutes`), automatically yielding **`trace_commutes`** — guaranteeing that
   replaying a persisted `v1` journal on `v2` produces the **exact same state and upcast outputs**
   as executing on `v1` and migrating the snapshot!
3. **`ScopedMachineUpgrade m1 m2 LegacyCompatible`**: relaxed/audited upgrade contract for releases
   that intentionally tighten a guard or alter behavior on specific actions, explicitly parameterized
   by the compatibility predicate `LegacyCompatible : I1 → Prop`.

Zero `sorry`, standard Lean axioms only.
-/

namespace Anicut.Core

/-- Proves that upgrading a machine's state preserves domain consistency invariants. -/
structure InvariantUpgrade
    {I1 O1 I2 O2 : Type}
    (m1 : Machine I1 O1) (m2 : Machine I2 O2)
    (P1 : m1.State → Prop) (P2 : m2.State → Prop) where
  migrateState : m1.State → m2.State
  init_compat  : migrateState m1.init = m2.init
  preserves    : ∀ s1, P1 s1 → P2 (migrateState s1)

namespace InvariantUpgrade

/-- Compose two `InvariantUpgrade` contracts (`v1 → v2` and `v2 → v3`) into `v1 → v3`. -/
def comp {I1 O1 I2 O2 I3 O3 : Type}
    {m1 : Machine I1 O1} {m2 : Machine I2 O2} {m3 : Machine I3 O3}
    {P1 : m1.State → Prop} {P2 : m2.State → Prop} {P3 : m3.State → Prop}
    (u12 : InvariantUpgrade m1 m2 P1 P2) (u23 : InvariantUpgrade m2 m3 P2 P3) :
    InvariantUpgrade m1 m3 P1 P3 where
  migrateState := fun s1 => u23.migrateState (u12.migrateState s1)
  init_compat  := by rw [u12.init_compat, u23.init_compat]
  preserves    := fun s1 h1 => u23.preserves (u12.migrateState s1) (u12.preserves s1 h1)

/-- Any `m1`-reachable state, once migrated into `m2`, satisfies `P2`. -/
theorem lift_reachable {I1 O1 I2 O2 : Type}
    {m1 : Machine I1 O1} {m2 : Machine I2 O2}
    {P1 : m1.State → Prop} {P2 : m2.State → Prop}
    (u : InvariantUpgrade m1 m2 P1 P2)
    (hInv1 : Invariant m1 P1)
    {s1 : m1.State} (hr : m1.Reachable s1) :
    P2 (u.migrateState s1) :=
  u.preserves s1 (hInv1.holds_reachable hr)

/--
**Invariant Continuity Across Upgrade:**
Running `m1` on any historical trace `xs1`, migrating the resulting snapshot into `m2`,
and then continuing execution on `m2` with arbitrary new trace `xs2` strictly preserves `P2`.
-/
theorem lift_continuation {I1 O1 I2 O2 : Type}
    {m1 : Machine I1 O1} {m2 : Machine I2 O2}
    {P1 : m1.State → Prop} {P2 : m2.State → Prop}
    (u : InvariantUpgrade m1 m2 P1 P2)
    (hInv1 : Invariant m1 P1) (hInv2 : Invariant m2 P2)
    (xs1 : List I1) (xs2 : List I2) :
    P2 (m2.runList (u.migrateState (m1.trace xs1).1) xs2).1 := by
  have h1 : P1 (m1.trace xs1).1 := hInv1.holds_trace xs1
  have h2 : P2 (u.migrateState (m1.trace xs1).1) := u.preserves _ h1
  exact hInv2.runList h2 xs2

end InvariantUpgrade

/--
Proves that upcasting old commands/events commutes with state migration (safe log replay
and backward-compatible command execution).
-/
structure MachineUpgrade
    {I1 O1 I2 O2 : Type}
    (m1 : Machine I1 O1) (m2 : Machine I2 O2) where
  migrateState  : m1.State → m2.State
  upcastInput   : I1 → I2
  upcastOutput  : O1 → O2
  init_compat   : migrateState m1.init = m2.init
  step_commutes : ∀ s1 i1,
    let (s1', os1) := m1.step s1 i1
    m2.step (migrateState s1) (upcastInput i1) =
      (migrateState s1', os1.map upcastOutput)

namespace MachineUpgrade

/-- Identity machine upgrade on any machine `m`. -/
def id {I O : Type} (m : Machine I O) : MachineUpgrade m m where
  migrateState  := fun s => s
  upcastInput   := fun i => i
  upcastOutput  := fun o => o
  init_compat   := rfl
  step_commutes := fun s i => by simp

/-- Transitivity of machine upgrades: compose `v1 → v2` and `v2 → v3` into `v1 → v3`. -/
def comp {I1 O1 I2 O2 I3 O3 : Type}
    {m1 : Machine I1 O1} {m2 : Machine I2 O2} {m3 : Machine I3 O3}
    (u12 : MachineUpgrade m1 m2) (u23 : MachineUpgrade m2 m3) :
    MachineUpgrade m1 m3 where
  migrateState  := fun s1 => u23.migrateState (u12.migrateState s1)
  upcastInput   := fun i1 => u23.upcastInput (u12.upcastInput i1)
  upcastOutput  := fun o1 => u23.upcastOutput (u12.upcastOutput o1)
  init_compat   := by rw [u12.init_compat, u23.init_compat]
  step_commutes := fun s1 i1 => by
    have h12 := u12.step_commutes s1 i1
    have h23 := u23.step_commutes (u12.migrateState s1) (u12.upcastInput i1)
    simp only at h12 h23 ⊢
    change m3.step _ _ = _ at h23
    rw [h23]
    have h12f : (m2.step (u12.migrateState s1) (u12.upcastInput i1)).1 = u12.migrateState (m1.step s1 i1).1 :=
      congrArg Prod.fst h12
    have h12s : (m2.step (u12.migrateState s1) (u12.upcastInput i1)).2 = (m1.step s1 i1).2.map u12.upcastOutput :=
      congrArg Prod.snd h12
    change (u23.migrateState (m2.step _ _).1, (m2.step _ _).2.map u23.upcastOutput) = _
    rw [h12f, h12s, List.map_map]
    rfl

/-- Lift `step_commutes` to `runList` from any starting state `s1`. -/
theorem runList_commutes {I1 O1 I2 O2 : Type}
    {m1 : Machine I1 O1} {m2 : Machine I2 O2}
    (u : MachineUpgrade m1 m2) (s1 : m1.State) (xs : List I1) :
    let (s1', os1) := m1.runList s1 xs
    m2.runList (u.migrateState s1) (xs.map u.upcastInput) =
      (u.migrateState s1', os1.map u.upcastOutput) := by
  induction xs generalizing s1 with
  | nil =>
    simp [Machine.runList]
  | cons x rest ih =>
    simp only [List.map_cons, Machine.runList]
    have hstep := u.step_commutes s1 x
    have hf : (m2.step (u.migrateState s1) (u.upcastInput x)).1 = u.migrateState (m1.step s1 x).1 :=
      congrArg Prod.fst hstep
    have hs : (m2.step (u.migrateState s1) (u.upcastInput x)).2 = (m1.step s1 x).2.map u.upcastOutput :=
      congrArg Prod.snd hstep
    have hrest := ih (m1.step s1 x).1
    simp only at hrest
    change ((m2.runList (m2.step _ _).1 _).1, (m2.step _ _).2 ++ (m2.runList (m2.step _ _).1 _).2) = _
    rw [hf, hs, hrest]
    simp [List.map_append]

/--
**Trace Replay Equivalence (Full State + Output Pair):**
Replaying an upcast historical journal `xs` from `m2.init` yields the **exact same state**
and **upcast output stream** as running `xs` on `m1` and migrating the final snapshot.
-/
theorem trace_commutes_full {I1 O1 I2 O2 : Type}
    {m1 : Machine I1 O1} {m2 : Machine I2 O2}
    (u : MachineUpgrade m1 m2) (xs : List I1) :
    let (s1', os1) := m1.trace xs
    m2.trace (xs.map u.upcastInput) = (u.migrateState s1', os1.map u.upcastOutput) := by
  unfold Machine.trace
  rw [← u.init_compat]
  exact u.runList_commutes m1.init xs

/-- **Trace Replay Equivalence (State Projection):** -/
theorem trace_commutes {I1 O1 I2 O2 : Type}
    {m1 : Machine I1 O1} {m2 : Machine I2 O2}
    (u : MachineUpgrade m1 m2) (xs : List I1) :
    (m2.trace (xs.map u.upcastInput)).1 = u.migrateState (m1.trace xs).1 := by
  have h := u.trace_commutes_full xs
  dsimp only at h
  rw [h]

/-- **Trace Replay Equivalence (Output Projection):** -/
theorem trace_outputs_commute {I1 O1 I2 O2 : Type}
    {m1 : Machine I1 O1} {m2 : Machine I2 O2}
    (u : MachineUpgrade m1 m2) (xs : List I1) :
    (m2.trace (xs.map u.upcastInput)).2 = (m1.trace xs).2.map u.upcastOutput := by
  have h := u.trace_commutes_full xs
  dsimp only at h
  rw [h]

/-- Any `m1`-reachable state migrates to an `m2`-reachable state! -/
theorem reachable_migrate {I1 O1 I2 O2 : Type}
    {m1 : Machine I1 O1} {m2 : Machine I2 O2}
    (u : MachineUpgrade m1 m2) {s1 : m1.State} (hr : m1.Reachable s1) :
    m2.Reachable (u.migrateState s1) := by
  induction hr with
  | init =>
    rw [u.init_compat]
    exact Machine.Reachable.init
  | @step s i _ ih =>
    have hstep := u.step_commutes s i
    dsimp only at hstep
    have hEq : u.migrateState (m1.step s i).1 = (m2.step (u.migrateState s) (u.upcastInput i)).1 := by
      rw [hstep]
    rw [hEq]
    exact Machine.Reachable.step (u.upcastInput i) ih

/-- Build an `InvariantUpgrade` directly from a `MachineUpgrade` + `Invariant m2 P2` (no `P1` proof needed!). -/
def toInvariantUpgrade {I1 O1 I2 O2 : Type}
    {m1 : Machine I1 O1} {m2 : Machine I2 O2}
    (u : MachineUpgrade m1 m2) {P2 : m2.State → Prop}
    (hInv2 : Invariant m2 P2) :
    InvariantUpgrade m1 m2 m1.Reachable P2 where
  migrateState := u.migrateState
  init_compat  := u.init_compat
  preserves    := fun _ hr => hInv2.holds_reachable (u.reachable_migrate hr)

end MachineUpgrade

/--
Relaxed / audited machine upgrade when `v2` intentionally tightens a guard or alters outputs
for specific inputs. Explicitly parameterized by `LegacyCompatible : I1 → Prop` (and `impacts`)
so affected actions are documented and kernel-checked.
-/
structure ScopedMachineUpgrade
    {I1 O1 I2 O2 : Type}
    (m1 : Machine I1 O1) (m2 : Machine I2 O2)
    (LegacyCompatible : I1 → Prop) where
  migrateState  : m1.State → m2.State
  upcastInput   : I1 → I2
  upcastOutput  : O1 → O2
  init_compat   : migrateState m1.init = m2.init
  impacts       : List FieldImpact := []
  step_commutes : ∀ s1 i1, LegacyCompatible i1 →
    let (s1', os1) := m1.step s1 i1
    m2.step (migrateState s1) (upcastInput i1) =
      (migrateState s1', os1.map upcastOutput)

namespace ScopedMachineUpgrade

/-- Replay equivalence holds for every historical trace whose actions satisfy `LegacyCompatible`. -/
theorem runList_commutes {I1 O1 I2 O2 : Type}
    {m1 : Machine I1 O1} {m2 : Machine I2 O2}
    {LegacyCompatible : I1 → Prop}
    (u : ScopedMachineUpgrade m1 m2 LegacyCompatible)
    (s1 : m1.State) (xs : List I1)
    (hAll : ∀ x ∈ xs, LegacyCompatible x) :
    let (s1', os1) := m1.runList s1 xs
    m2.runList (u.migrateState s1) (xs.map u.upcastInput) =
      (u.migrateState s1', os1.map u.upcastOutput) := by
  induction xs generalizing s1 with
  | nil => simp [Machine.runList]
  | cons x rest ih =>
    simp only [List.map_cons, Machine.runList]
    have hx : LegacyCompatible x := hAll x (by simp)
    have hstep := u.step_commutes s1 x hx
    have hf : (m2.step (u.migrateState s1) (u.upcastInput x)).1 = u.migrateState (m1.step s1 x).1 :=
      congrArg Prod.fst hstep
    have hs : (m2.step (u.migrateState s1) (u.upcastInput x)).2 = (m1.step s1 x).2.map u.upcastOutput :=
      congrArg Prod.snd hstep
    have hrest := ih (m1.step s1 x).1 (fun y hy => hAll y (by simp [hy]))
    simp only at hrest
    change ((m2.runList (m2.step _ _).1 _).1, (m2.step _ _).2 ++ (m2.runList (m2.step _ _).1 _).2) = _
    rw [hf, hs, hrest]
    simp [List.map_append]

theorem trace_commutes {I1 O1 I2 O2 : Type}
    {m1 : Machine I1 O1} {m2 : Machine I2 O2}
    {LegacyCompatible : I1 → Prop}
    (u : ScopedMachineUpgrade m1 m2 LegacyCompatible)
    (xs : List I1)
    (hAll : ∀ x ∈ xs, LegacyCompatible x) :
    (m2.trace (xs.map u.upcastInput)).1 = u.migrateState (m1.trace xs).1 := by
  unfold Machine.trace
  rw [← u.init_compat]
  have h := u.runList_commutes m1.init xs hAll
  dsimp only at h
  rw [h]

end ScopedMachineUpgrade

end Anicut.Core
