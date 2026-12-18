import Integration.Core.Machine

/-!
# Compositional Verification Properties

This module provides generic, compositional verification frameworks for `Machine I O`:
1. `Invariant m P`: inductive state invariants over all reachable states.
2. `OutputPred m P Q`: output safety guarantees for reachable states satisfying `P`.
3. `Conserves m μI μS μO`: **information conservation** ("no information is ever lost"),
   together with automatic compositional lifting across `id`, `lift`, `liftMany`, `>>>`,
   `⊕ₘ`, `dimap`, `loopScheduled`, and arbitrary finite traces.
-/

namespace Integration.Core

/-! ### Helper arithmetic lemmas for lists -/

def listWeight {α : Type} (μ : α → Nat) (xs : List α) : Nat :=
  (xs.map μ).sum

@[simp] theorem listWeight_nil {α : Type} (μ : α → Nat) :
    listWeight μ [] = 0 := rfl

@[simp] theorem listWeight_cons {α : Type} (μ : α → Nat) (x : α) (xs : List α) :
    listWeight μ (x :: xs) = μ x + listWeight μ xs := rfl

theorem listWeight_append {α : Type} (μ : α → Nat) (xs ys : List α) :
    listWeight μ (xs ++ ys) = listWeight μ xs + listWeight μ ys := by
  simp [listWeight, List.map_append, List.sum_append]

theorem listWeight_map {α β : Type} (f : α → β) (μ : β → Nat) (xs : List α) :
    listWeight μ (xs.map f) = listWeight (fun a => μ (f a)) xs := by
  simp [listWeight, List.map_map, Function.comp_def]

theorem listWeight_removeAt {α : Type} (μ : α → Nat) (xs : List α) (n : Nat) (y : α) (ys : List α)
    (h : removeAt xs n = some (y, ys)) :
    listWeight μ xs = μ y + listWeight μ ys := by
  induction xs generalizing n y ys with
  | nil => simp [removeAt] at h
  | cons x xs ih =>
    cases n with
    | zero =>
      simp [removeAt] at h
      rcases h with ⟨rfl, rfl⟩
      simp [listWeight]
    | succ n =>
      simp only [removeAt] at h
      cases hrem : removeAt xs n with
      | none => simp [hrem] at h
      | some p =>
        rcases p with ⟨y', ys'⟩
        simp [hrem] at h
        rcases h with ⟨rfl, rfl⟩
        have ih' := ih n y' ys' hrem
        simp only [listWeight_cons]
        omega

theorem listWeight_partitionSum {O F : Type} (μO : O → Nat) (μF : F → Nat) (xs : List (O ⊕ F)) :
    listWeight (Sum.elim μO μF) xs =
      listWeight μO (partitionSum xs).1 + listWeight μF (partitionSum xs).2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inl o =>
      simp only [partitionSum, listWeight_cons, Sum.elim_inl]
      omega
    | inr f =>
      simp only [partitionSum, listWeight_cons, Sum.elim_inr]
      omega

/-! ### 1. Inductive State Invariants -/

/-- An inductive state invariant `P` for machine `m`. -/
structure Invariant {I O : Type} (m : Machine I O) (P : m.State → Prop) : Prop where
  init : P m.init
  step : ∀ s i, P s → P (m.step s i).1

namespace Invariant

theorem runList {I O : Type} {m : Machine I O} {P : m.State → Prop}
    (hInv : Invariant m P) {s : m.State} (hs : P s) (is : List I) :
    P (m.runList s is).1 := by
  induction is generalizing s with
  | nil => simpa [Machine.runList] using hs
  | cons i is ih =>
    simp only [Machine.runList]
    exact ih (hInv.step s i hs)

theorem holds_reachable {I O : Type} {m : Machine I O} {P : m.State → Prop}
    (hInv : Invariant m P) {s : m.State} (hr : m.Reachable s) : P s := by
  induction hr with
  | init => exact hInv.init
  | step i _ ih => exact hInv.step _ i ih

theorem holds_trace {I O : Type} {m : Machine I O} {P : m.State → Prop}
    (hInv : Invariant m P) (is : List I) : P (m.trace is).1 :=
  hInv.holds_reachable (m.reachable_trace is)

theorem trivial {I O : Type} (m : Machine I O) : Invariant m (fun _ => True) where
  init := True.intro
  step _ _ _ := True.intro

theorem seq {I J K : Type} {a : Machine I J} {b : Machine J K}
    {PA : a.State → Prop} {PB : b.State → Prop}
    (hA : Invariant a PA) (hB : Invariant b PB) :
    Invariant (a >>> b) (fun s => PA s.1 ∧ PB s.2) where
  init := ⟨hA.init, hB.init⟩
  step s i h := by
    simp only [Machine.seq]
    exact ⟨hA.step s.1 i h.1, hB.runList h.2 (a.step s.1 i).2⟩

theorem sum {I₁ O₁ I₂ O₂ : Type} {a : Machine I₁ O₁} {b : Machine I₂ O₂}
    {PA : a.State → Prop} {PB : b.State → Prop}
    (hA : Invariant a PA) (hB : Invariant b PB) :
    Invariant (a ⊕ₘ b) (fun s => PA s.1 ∧ PB s.2) where
  init := ⟨hA.init, hB.init⟩
  step s i h := by
    cases i with
    | inl i₁ =>
      simp only [Machine.sum]
      exact ⟨hA.step s.1 i₁ h.1, h.2⟩
    | inr i₂ =>
      simp only [Machine.sum]
      exact ⟨h.1, hB.step s.2 i₂ h.2⟩

theorem dimap {I I' O O' : Type} (pre : I' → I) (post : O → O')
    {m : Machine I O} {P : m.State → Prop} (hInv : Invariant m P) :
    Invariant (m.dimap pre post) P where
  init := hInv.init
  step s i' hs := hInv.step s (pre i') hs

theorem loopScheduled {I O F : Type} {m : Machine (I ⊕ F) (O ⊕ F)}
    {P : m.State → Prop} (hInv : Invariant m P) :
    Invariant m.loopScheduled (fun s => P s.1) where
  init := hInv.init
  step s input hs := by
    cases input with
    | inl i =>
      simp only [Machine.loopScheduled]
      exact hInv.step s.1 (Sum.inl i) hs
    | inr idx =>
      simp only [Machine.loopScheduled]
      cases hrem : removeAt s.2 idx with
      | none => exact hs
      | some p =>
        exact hInv.step s.1 (Sum.inr p.1) hs

end Invariant

/-! ### 2. Output Safety Predicates -/

/-- Every output emitted from any state satisfying invariant `P` satisfies `Q`. -/
structure OutputPred {I O : Type} (m : Machine I O) (P : m.State → Prop) (Q : O → Prop) : Prop where
  inv : Invariant m P
  step_out : ∀ s i, P s → ∀ o ∈ (m.step s i).2, Q o

namespace OutputPred

theorem runList {I O : Type} {m : Machine I O} {P : m.State → Prop} {Q : O → Prop}
    (h : OutputPred m P Q) {s : m.State} (hs : P s) (is : List I) :
    ∀ o ∈ (m.runList s is).2, Q o := by
  induction is generalizing s with
  | nil => simp [Machine.runList]
  | cons i is ih =>
    simp only [Machine.runList]
    intro o ho
    rcases List.mem_append.mp ho with h₁ | h₂
    · exact h.step_out s i hs o h₁
    · exact ih (h.inv.step s i hs) o h₂

theorem trace {I O : Type} {m : Machine I O} {P : m.State → Prop} {Q : O → Prop}
    (h : OutputPred m P Q) (is : List I) :
    ∀ o ∈ (m.trace is).2, Q o :=
  h.runList h.inv.init is

end OutputPred

/-! ### 3. Information Conservation ("No Information Is Ever Lost") -/

/--
Information conservation law for `m : Machine I O`.
With respect to weight/accounting functions `μI : I → Nat`, `μS : m.State → Nat`, and `μO : O → Nat`,
every logical step preserves the total information measure:
`μS s + μI i = μS s' + listWeight μO os`.

Instantiating `μ` with indicator functions (e.g., counting messages with a given correlation ID
or specific payload value) proves that no information can ever be silently dropped or fabricated.
-/
structure Conserves {I O : Type} (m : Machine I O)
    (μI : I → Nat) (μS : m.State → Nat) (μO : O → Nat) : Prop where
  step_conserves : ∀ s i,
    μS s + μI i = μS (m.step s i).1 + listWeight μO (m.step s i).2

namespace Conserves

/-- Conservation lifts automatically from single steps to arbitrary input lists. -/
theorem runList {I O : Type} {m : Machine I O} {μI : I → Nat} {μS : m.State → Nat} {μO : O → Nat}
    (hc : Conserves m μI μS μO) (s : m.State) (is : List I) :
    μS s + listWeight μI is =
      μS (m.runList s is).1 + listWeight μO (m.runList s is).2 := by
  induction is generalizing s with
  | nil => simp [Machine.runList]
  | cons i is ih =>
    have hstep := hc.step_conserves s i
    have hrest := ih (m.step s i).1
    have hrun : m.runList s (i :: is) =
        ((m.runList (m.step s i).1 is).1, (m.step s i).2 ++ (m.runList (m.step s i).1 is).2) := rfl
    rw [hrun, listWeight_cons, listWeight_append]
    dsimp only
    omega

/-- Trace-level conservation: all input information is either still in state or emitted as output. -/
theorem trace {I O : Type} {m : Machine I O} {μI : I → Nat} {μS : m.State → Nat} {μO : O → Nat}
    (hc : Conserves m μI μS μO) (is : List I) :
    μS m.init + listWeight μI is =
      μS (m.trace is).1 + listWeight μO (m.trace is).2 :=
  hc.runList m.init is

/-- Corollary: if `m.init` has weight 0 and final state has weight 0 (drained), inputs = outputs. -/
theorem trace_drained {I O : Type} {m : Machine I O}
    {μI : I → Nat} {μS : m.State → Nat} {μO : O → Nat}
    (hc : Conserves m μI μS μO) (is : List I)
    (hinit : μS m.init = 0) (hfinal : μS (m.trace is).1 = 0) :
    listWeight μI is = listWeight μO (m.trace is).2 := by
  have ht := hc.trace is
  omega

theorem id {I : Type} (μ : I → Nat) :
    Conserves (Machine.id I) μ (fun _ => 0) μ where
  step_conserves _ i := by simp [Machine.id]

theorem lift {I O : Type} (f : I → O) (μI : I → Nat) (μO : O → Nat)
    (hf : ∀ i, μO (f i) = μI i) :
    Conserves (Machine.lift f) μI (fun _ => 0) μO where
  step_conserves _ i := by
    simp [Machine.lift, Machine.liftMany, hf i]

theorem liftMany {I O : Type} (f : I → List O) (μI : I → Nat) (μO : O → Nat)
    (hf : ∀ i, listWeight μO (f i) = μI i) :
    Conserves (Machine.liftMany f) μI (fun _ => 0) μO where
  step_conserves _ i := by
    simp [Machine.liftMany, hf i]

/-- Compositional conservation for sequential pipelines `a >>> b`. -/
theorem seq {I J K : Type} {a : Machine I J} {b : Machine J K}
    {μI : I → Nat} {μJ : J → Nat} {μK : K → Nat}
    {μSA : a.State → Nat} {μSB : b.State → Nat}
    (hA : Conserves a μI μSA μJ) (hB : Conserves b μJ μSB μK) :
    Conserves (a >>> b) μI (fun s => μSA s.1 + μSB s.2) μK where
  step_conserves s i := by
    rcases s with ⟨sA, sB⟩
    have h1 := hA.step_conserves sA i
    have h2 := hB.runList sB (a.step sA i).2
    change μSA sA + μSB sB + μI i =
      (μSA (a.step sA i).1 + μSB (b.runList sB (a.step sA i).2).1) +
      listWeight μK (b.runList sB (a.step sA i).2).2
    omega

/-- Compositional conservation for independent parallel composition `a ⊕ₘ b`. -/
theorem sum {I₁ O₁ I₂ O₂ : Type} {a : Machine I₁ O₁} {b : Machine I₂ O₂}
    {μI₁ : I₁ → Nat} {μO₁ : O₁ → Nat} {μI₂ : I₂ → Nat} {μO₂ : O₂ → Nat}
    {μSA : a.State → Nat} {μSB : b.State → Nat}
    (hA : Conserves a μI₁ μSA μO₁) (hB : Conserves b μI₂ μSB μO₂) :
    Conserves (a ⊕ₘ b) (Sum.elim μI₁ μI₂) (fun s => μSA s.1 + μSB s.2) (Sum.elim μO₁ μO₂) where
  step_conserves s i := by
    rcases s with ⟨sA, sB⟩
    cases i with
    | inl i₁ =>
      change μSA sA + μSB sB + μI₁ i₁ =
        μSA (a.step sA i₁).1 + μSB sB + listWeight (Sum.elim μO₁ μO₂) ((a.step sA i₁).2.map Sum.inl)
      rw [listWeight_map]
      have h1 := hA.step_conserves sA i₁
      change μSA sA + μSB sB + μI₁ i₁ =
        μSA (a.step sA i₁).1 + μSB sB + listWeight μO₁ (a.step sA i₁).2
      omega
    | inr i₂ =>
      change μSA sA + μSB sB + μI₂ i₂ =
        μSA sA + μSB (b.step sB i₂).1 + listWeight (Sum.elim μO₁ μO₂) ((b.step sB i₂).2.map Sum.inr)
      rw [listWeight_map]
      have h2 := hB.step_conserves sB i₂
      change μSA sA + μSB sB + μI₂ i₂ =
        μSA sA + μSB (b.step sB i₂).1 + listWeight μO₂ (b.step sB i₂).2
      omega

/-- Compositional conservation for interface adaptation `dimap`. -/
theorem dimap {I I' O O' : Type} (pre : I' → I) (post : O → O')
    {m : Machine I O}
    {μI : I → Nat} {μS : m.State → Nat} {μO : O → Nat}
    {μI' : I' → Nat} {μO' : O' → Nat}
    (hm : Conserves m μI μS μO)
    (hpre : ∀ i', μI (pre i') = μI' i')
    (hpost : ∀ o, μO' (post o) = μO o) :
    Conserves (m.dimap pre post) μI' μS μO' where
  step_conserves s i' := by
    change μS s + μI' i' = μS (m.step s (pre i')).1 + listWeight μO' ((m.step s (pre i')).2.map post)
    rw [listWeight_map]
    have h1 := hm.step_conserves s (pre i')
    have h2 : listWeight (fun a => μO' (post a)) (m.step s (pre i')).2 =
              listWeight μO (m.step s (pre i')).2 := by
      simp only [listWeight]
      congr 1
      exact List.map_congr_left (fun o _ => hpost o)
    rw [h2, ← hpre i']
    exact h1

/--
Compositional conservation for explicitly scheduled feedback `loopScheduled`.
Regardless of delivery order or reordering indices, total information across
internal machine state, in-flight feedback buffer, and external outputs is conserved.
-/
theorem loopScheduled {I O F : Type} {m : Machine (I ⊕ F) (O ⊕ F)}
    {μI : I → Nat} {μF : F → Nat} {μS : m.State → Nat} {μO : O → Nat}
    (hm : Conserves m (Sum.elim μI μF) μS (Sum.elim μO μF)) :
    Conserves m.loopScheduled
      (Sum.elim μI (fun _ => 0))
      (fun s => μS s.1 + listWeight μF s.2)
      μO where
  step_conserves s input := by
    rcases s with ⟨sM, buf⟩
    cases input with
    | inl i =>
      change μS sM + listWeight μF buf + μI i =
        μS (m.step sM (Sum.inl i)).1 +
        listWeight μF (buf ++ (partitionSum (m.step sM (Sum.inl i)).2).2) +
        listWeight μO (partitionSum (m.step sM (Sum.inl i)).2).1
      rw [listWeight_append]
      have h1 := hm.step_conserves sM (Sum.inl i)
      simp only [Sum.elim_inl] at h1
      have hpart := listWeight_partitionSum μO μF (m.step sM (Sum.inl i)).2
      omega
    | inr idx =>
      change μS sM + listWeight μF buf + 0 = _
      dsimp only [Machine.loopScheduled]
      cases hrem : removeAt buf idx with
      | none =>
        simp
      | some p =>
        rcases p with ⟨f, buf'⟩
        change μS sM + listWeight μF buf + 0 =
          μS (m.step sM (Sum.inr f)).1 +
          listWeight μF (buf' ++ (partitionSum (m.step sM (Sum.inr f)).2).2) +
          listWeight μO (partitionSum (m.step sM (Sum.inr f)).2).1
        rw [listWeight_append]
        have hremW := listWeight_removeAt μF buf idx f buf' hrem
        have h1 := hm.step_conserves sM (Sum.inr f)
        simp only [Sum.elim_inr] at h1
        have hpart := listWeight_partitionSum μO μF (m.step sM (Sum.inr f)).2
        omega

end Conserves
end Integration.Core
