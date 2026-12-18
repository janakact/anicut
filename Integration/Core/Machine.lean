/-!
# Core Open Integration Machines

This module defines `Machine I O`, a deterministic stateful multi-output transducer
(a Mealy coalgebra `State → I → State × List O`), together with finite-trace execution
and compositional combinators (`id`, `lift`, `liftMany`, `seq`, `sum`, `dimap`, `loopScheduled`).
-/

namespace Integration.Core

/-- Remove the element at index `n` from a list, returning the removed element and remaining list. -/
def removeAt {α : Type} : List α → Nat → Option (α × List α)
  | [], _ => none
  | x :: xs, 0 => some (x, xs)
  | x :: xs, n + 1 =>
    match removeAt xs n with
    | none => none
    | some (y, ys) => some (y, x :: ys)

/-- Partition a list of tagged values `O ⊕ F` into `(List O, List F)` preserving relative order. -/
def partitionSum {O F : Type} : List (O ⊕ F) → List O × List F
  | [] => ([], [])
  | Sum.inl o :: rest =>
    let (os, fs) := partitionSum rest
    (o :: os, fs)
  | Sum.inr f :: rest =>
    let (os, fs) := partitionSum rest
    (os, f :: fs)

/--
A deterministic stateful multi-output integration component.
Given its current internal `State` and an input event `I`, `step` produces
the next `State` and zero, one, or many output events `List O`.
-/
structure Machine (I O : Type) where
  State : Type
  init : State
  step : State → I → State × List O

namespace Machine

/-- Run a machine sequentially over a list of inputs starting from state `s`. -/
def runList {I O : Type} (m : Machine I O) : m.State → List I → m.State × List O
  | s, [] => (s, [])
  | s, i :: is =>
    let (s₁, os₁) := m.step s i
    let (s₂, os₂) := m.runList s₁ is
    (s₂, os₁ ++ os₂)

/-- Run a machine from its initial state on a finite input trace. -/
def trace {I O : Type} (m : Machine I O) (inputs : List I) : m.State × List O :=
  m.runList m.init inputs

@[simp] theorem runList_nil {I O : Type} (m : Machine I O) (s : m.State) :
    m.runList s [] = (s, []) := rfl

theorem runList_cons {I O : Type} (m : Machine I O) (s : m.State) (i : I) (is : List I) :
    m.runList s (i :: is) =
      let (s₁, os₁) := m.step s i
      let (s₂, os₂) := m.runList s₁ is
      (s₂, os₁ ++ os₂) := rfl

theorem runList_singleton {I O : Type} (m : Machine I O) (s : m.State) (i : I) :
    m.runList s [i] = m.step s i := by
  simp [runList]

theorem runList_append {I O : Type} (m : Machine I O) (s : m.State) (xs ys : List I) :
    m.runList s (xs ++ ys) =
      let (s₁, os₁) := m.runList s xs
      let (s₂, os₂) := m.runList s₁ ys
      (s₂, os₁ ++ os₂) := by
  induction xs generalizing s with
  | nil => simp [runList]
  | cons x xs ih =>
    simp only [List.cons_append, runList]
    rw [ih (m.step s x).1]
    simp [List.append_assoc]

/-- Reachable internal states from `m.init` under finite input sequences. -/
inductive Reachable {I O : Type} (m : Machine I O) : m.State → Prop where
  | init : m.Reachable m.init
  | step {s : m.State} (i : I) : m.Reachable s → m.Reachable (m.step s i).1

theorem reachable_runList {I O : Type} (m : Machine I O) {s : m.State}
    (hr : m.Reachable s) (is : List I) : m.Reachable (m.runList s is).1 := by
  induction is generalizing s with
  | nil => simpa [runList] using hr
  | cons i is ih =>
    simp only [runList]
    have hr₁ : m.Reachable (m.step s i).1 := Reachable.step i hr
    exact ih hr₁

theorem reachable_trace {I O : Type} (m : Machine I O) (is : List I) :
    m.Reachable (m.trace is).1 :=
  m.reachable_runList Reachable.init is

/-! ### Core Combinators -/

/-- Identity pass-through component. -/
def id (I : Type) : Machine I I where
  State := Unit
  init := ()
  step _ i := ((), [i])

/-- Lift a pure multi-output (`List`-Kleisli) function into a stateless machine. -/
def liftMany {I O : Type} (f : I → List O) : Machine I O where
  State := Unit
  init := ()
  step _ i := ((), f i)

/-- Lift a pure single-output function into a stateless machine. -/
def lift {I O : Type} (f : I → O) : Machine I O :=
  liftMany (fun i => [f i])

/-- Sequential pipeline composition: every output of `a` feeds into `b` in order. -/
def seq {I J K : Type} (a : Machine I J) (b : Machine J K) : Machine I K where
  State := a.State × b.State
  init := (a.init, b.init)
  step s i :=
    let (sA, osA) := a.step s.1 i
    let (sB, osB) := b.runList s.2 osA
    ((sA, sB), osB)

/-- Independent parallel (coproduct/tagged-port) composition of two machines. -/
def sum {I₁ O₁ I₂ O₂ : Type} (a : Machine I₁ O₁) (b : Machine I₂ O₂) :
    Machine (I₁ ⊕ I₂) (O₁ ⊕ O₂) where
  State := a.State × b.State
  init := (a.init, b.init)
  step s i :=
    match i with
    | Sum.inl i₁ =>
      let (sA, osA) := a.step s.1 i₁
      ((sA, s.2), osA.map Sum.inl)
    | Sum.inr i₂ =>
      let (sB, osB) := b.step s.2 i₂
      ((s.1, sB), osB.map Sum.inr)

/-- Interface adaptation (profunctor `dimap`): adapt input contravariantly and output covariantly. -/
def dimap {I I' O O' : Type} (pre : I' → I) (post : O → O') (m : Machine I O) : Machine I' O' where
  State := m.State
  init := m.init
  step s i' :=
    let (s', os) := m.step s (pre i')
    (s', os.map post)

/--
Explicitly scheduled feedback combinator.
Given a machine `m : Machine (I ⊕ F) (O ⊕ F)`, internal feedback messages `F`
are stored in an explicit in-flight buffer `List F`.
- Input `Sum.inl i` delivers an external input `i : I` to `m`.
- Input `Sum.inr idx` delivers the `idx`-th pending in-flight message `f : F` back to `m`
  (or performs a no-op if `idx` is out of bounds).
Passing `Sum.inr 0` models strict FIFO delivery; passing arbitrary indices models
arbitrary asynchronous message reordering.
-/
def loopScheduled {I O F : Type} (m : Machine (I ⊕ F) (O ⊕ F)) : Machine (I ⊕ Nat) O where
  State := m.State × List F
  init := (m.init, [])
  step s input :=
    match input with
    | Sum.inl i =>
      let (s', mixed) := m.step s.1 (Sum.inl i)
      let (os, fs) := partitionSum mixed
      ((s', s.2 ++ fs), os)
    | Sum.inr idx =>
      match removeAt s.2 idx with
      | none => (s, [])
      | some (f, buf') =>
        let (s', mixed) := m.step s.1 (Sum.inr f)
        let (os, fs) := partitionSum mixed
        ((s', buf' ++ fs), os)

infixr:60 " >>> " => Machine.seq
infixr:65 " ⊕ₘ " => Machine.sum

/-! ### Helper unfolding lemmas -/

@[simp] theorem id_step {I : Type} (u : (Machine.id I).State) (i : I) :
    (Machine.id I).step u i = ((), [i]) := rfl

@[simp] theorem liftMany_step {I O : Type} (f : I → List O) (u : (Machine.liftMany f).State) (i : I) :
    (Machine.liftMany f).step u i = ((), f i) := rfl

@[simp] theorem lift_step {I O : Type} (f : I → O) (u : (Machine.lift f).State) (i : I) :
    (Machine.lift f).step u i = ((), [f i]) := rfl

@[simp] theorem seq_step {I J K : Type} (a : Machine I J) (b : Machine J K)
    (sA : a.State) (sB : b.State) (i : I) :
    (a >>> b).step (sA, sB) i =
      let (sA', osA) := a.step sA i
      let (sB', osB) := b.runList sB osA
      ((sA', sB'), osB) := rfl

@[simp] theorem id_runList {I : Type} (u : (Machine.id I).State) (xs : List I) :
    (Machine.id I).runList u xs = ((), xs) := by
  induction xs generalizing u with
  | nil => cases u; rfl
  | cons x xs ih =>
    unfold runList
    simp only [id_step, List.singleton_append]
    rw [ih ()]
    rfl

@[simp] theorem liftMany_runList {I O : Type} (f : I → List O)
    (u : (Machine.liftMany f).State) (xs : List I) :
    (Machine.liftMany f).runList u xs = ((), xs.flatMap f) := by
  induction xs generalizing u with
  | nil => cases u; rfl
  | cons x xs ih =>
    unfold runList
    simp only [liftMany_step, List.flatMap_cons]
    rw [ih ()]
    rfl

@[simp] theorem lift_runList {I O : Type} (f : I → O)
    (u : (Machine.lift f).State) (xs : List I) :
    (Machine.lift f).runList u xs = ((), xs.map f) := by
  induction xs generalizing u with
  | nil => cases u; rfl
  | cons x xs ih =>
    unfold runList
    simp only [lift_step, List.singleton_append, List.map_cons]
    rw [ih ()]
    rfl

theorem seq_runList {I J K : Type} (a : Machine I J) (b : Machine J K)
    (sA : a.State) (sB : b.State) (xs : List I) :
    (a >>> b).runList (sA, sB) xs =
      let (sA', js) := a.runList sA xs
      let (sB', ks) := b.runList sB js
      ((sA', sB'), ks) := by
  induction xs generalizing sA sB with
  | nil => rfl
  | cons x xs ih =>
    have hstep : (a >>> b).runList (sA, sB) (x :: xs) =
        let p := (a >>> b).step (sA, sB) x
        let q := (a >>> b).runList p.1 xs
        (q.1, p.2 ++ q.2) := rfl
    rw [hstep, seq_step]
    dsimp only
    rw [ih (a.step sA x).1 (b.runList sB (a.step sA x).2).1]
    simp only [runList_cons, runList_append]

end Machine
end Integration.Core
