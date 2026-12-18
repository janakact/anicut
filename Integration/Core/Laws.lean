import Integration.Core.Machine

/-!
# Algebraic Laws and Behavioral Equivalence

This module defines bisimulation (`Bisim`) between machines with the same interface `I → List O`,
proves that bisimilar machines produce identical output traces on every input sequence,
and establishes the category and fusion laws for `Machine`.
-/

namespace Integration.Core

/--
A bisimulation witness between two machines `a` and `b` with identical input/output interfaces.
If `Bisim a b` holds, then `a` and `b` are observationally indistinguishable on all traces.
-/
structure Bisim {I O : Type} (a b : Machine I O) where
  rel : a.State → b.State → Prop
  init_rel : rel a.init b.init
  step_rel : ∀ sA sB i, rel sA sB →
    rel (a.step sA i).1 (b.step sB i).1 ∧ (a.step sA i).2 = (b.step sB i).2

namespace Bisim

theorem runList_eq {I O : Type} {a b : Machine I O} (h : Bisim a b)
    {sA : a.State} {sB : b.State} (hr : h.rel sA sB) (xs : List I) :
    h.rel (a.runList sA xs).1 (b.runList sB xs).1 ∧
    (a.runList sA xs).2 = (b.runList sB xs).2 := by
  induction xs generalizing sA sB with
  | nil => exact ⟨hr, rfl⟩
  | cons x xs ih =>
    simp only [Machine.runList]
    have ⟨hr₁, ho₁⟩ := h.step_rel sA sB x hr
    have ⟨hr₂, ho₂⟩ := ih hr₁
    refine ⟨hr₂, ?_⟩
    rw [ho₁, ho₂]

/-- Bisimilar machines emit identical output traces for every input sequence. -/
theorem trace_outputs_eq {I O : Type} {a b : Machine I O} (h : Bisim a b) (xs : List I) :
    (a.trace xs).2 = (b.trace xs).2 :=
  (h.runList_eq h.init_rel xs).2

def refl {I O : Type} (m : Machine I O) : Bisim m m where
  rel s₁ s₂ := s₁ = s₂
  init_rel := rfl
  step_rel s₁ s₂ i h := by subst h; exact ⟨rfl, rfl⟩

def symm {I O : Type} {a b : Machine I O} (h : Bisim a b) : Bisim b a where
  rel sB sA := h.rel sA sB
  init_rel := h.init_rel
  step_rel sB sA i hr :=
    let ⟨hs, ho⟩ := h.step_rel sA sB i hr
    ⟨hs, ho.symm⟩

def trans {I O : Type} {a b c : Machine I O} (h₁ : Bisim a b) (h₂ : Bisim b c) : Bisim a c where
  rel sA sC := ∃ sB, h₁.rel sA sB ∧ h₂.rel sB sC
  init_rel := ⟨b.init, h₁.init_rel, h₂.init_rel⟩
  step_rel sA sC i := by
    rintro ⟨sB, hr₁, hr₂⟩
    have ⟨hs₁, ho₁⟩ := h₁.step_rel sA sB i hr₁
    have ⟨hs₂, ho₂⟩ := h₂.step_rel sB sC i hr₂
    exact ⟨⟨(b.step sB i).1, hs₁, hs₂⟩, ho₁.trans ho₂⟩

/-! ### Category Laws for `Machine` -/

/-- Left identity: `id >>> m ≈ m`. -/
def id_seq {I O : Type} (m : Machine I O) : Bisim (Machine.id I >>> m) m where
  rel s₁ s₂ := s₁.2 = s₂
  init_rel := rfl
  step_rel s₁ s₂ i h := by
    cases s₁ with
    | mk u sM =>
      simp only at h
      subst h
      simp [Machine.seq, Machine.id, Machine.runList]

/-- Right identity: `m >>> id ≈ m`. -/
def seq_id {I O : Type} (m : Machine I O) : Bisim (m >>> Machine.id O) m where
  rel s₁ s₂ := s₁.1 = s₂
  init_rel := rfl
  step_rel s₁ s₂ i h := by
    cases s₁ with
    | mk sM u =>
      simp only at h
      subst h
      simp [Machine.seq]

/-- Associativity: `(a >>> b) >>> c ≈ a >>> (b >>> c)`. -/
def seq_assoc {I J K L : Type} (a : Machine I J) (b : Machine J K) (c : Machine K L) :
    Bisim ((a >>> b) >>> c) (a >>> (b >>> c)) where
  rel sL sR := sL.1.1 = sR.1 ∧ sL.1.2 = sR.2.1 ∧ sL.2 = sR.2.2
  init_rel := ⟨rfl, rfl, rfl⟩
  step_rel sL sR i h := by
    rcases sL with ⟨⟨sA, sB⟩, sC⟩
    rcases sR with ⟨sA', sB', sC'⟩
    rcases h with ⟨rfl, rfl, rfl⟩
    have hR := Machine.seq_runList b c sB sC (a.step sA i).2
    change (((a.step sA i).1 = (a.step sA i).1 ∧
             (b.runList sB (a.step sA i).2).1 = ((b >>> c).runList (sB, sC) (a.step sA i).2).1.1 ∧
             (c.runList sC (b.runList sB (a.step sA i).2).2).1 = ((b >>> c).runList (sB, sC) (a.step sA i).2).1.2) ∧
            (c.runList sC (b.runList sB (a.step sA i).2).2).2 = ((b >>> c).runList (sB, sC) (a.step sA i).2).2)
    rw [hR]
    exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

/-! ### Fusion & Adaptation Laws -/

/-- Pipeline fusion for pure single-output functions (Message Translators). -/
def lift_seq_lift {I J K : Type} (f : I → J) (g : J → K) :
    Bisim (Machine.lift f >>> Machine.lift g) (Machine.lift (fun i => g (f i))) where
  rel _ _ := True
  init_rel := trivial
  step_rel s₁ _ i _ := by
    rcases s₁ with ⟨u₁, u₂⟩
    have h := Machine.lift_runList g u₂ [f i]
    change True ∧ ((Machine.lift g).runList u₂ [f i]).2 = [g (f i)]
    rw [h]
    exact ⟨trivial, rfl⟩

/-- Pipeline fusion for pure multi-output (`List`-Kleisli) functions. -/
def liftMany_seq_liftMany {I J K : Type} (f : I → List J) (g : J → List K) :
    Bisim (Machine.liftMany f >>> Machine.liftMany g) (Machine.liftMany (fun i => (f i).flatMap g)) where
  rel _ _ := True
  init_rel := trivial
  step_rel s₁ _ i _ := by
    rcases s₁ with ⟨u₁, u₂⟩
    have h := Machine.liftMany_runList g u₂ (f i)
    change True ∧ ((Machine.liftMany g).runList u₂ (f i)).2 = (f i).flatMap g
    rw [h]
    exact ⟨trivial, rfl⟩

/-- `dimap` is bisimilar to sandwiching with `lift`. -/
def dimap_eq_seq {I I' O O' : Type} (pre : I' → I) (post : O → O') (m : Machine I O) :
    Bisim (m.dimap pre post) (Machine.lift pre >>> m >>> Machine.lift post) where
  rel s₁ s₂ := s₁ = s₂.2.1
  init_rel := rfl
  step_rel s₁ s₂ i h := by
    rcases s₂ with ⟨u₁, sM, u₂⟩
    change s₁ = sM at h
    subst s₁
    have hL := Machine.lift_runList post u₂ (m.step sM (pre i)).2
    have hS := Machine.runList_singleton (m >>> Machine.lift post) (sM, u₂) (pre i)
    change (m.step sM (pre i)).1 = ((m >>> Machine.lift post).runList (sM, u₂) [pre i]).1.1 ∧
           (m.step sM (pre i)).2.map post = ((m >>> Machine.lift post).runList (sM, u₂) [pre i]).2
    rw [hS]
    change (m.step sM (pre i)).1 = (m.step sM (pre i)).1 ∧
           (m.step sM (pre i)).2.map post = ((Machine.lift post).runList u₂ (m.step sM (pre i)).2).2
    rw [hL]
    exact ⟨rfl, rfl⟩

/-- Sequential composition respects bisimulation (congruence). -/
def seq_congr {I J K : Type} {a₁ a₂ : Machine I J} {b₁ b₂ : Machine J K}
    (ha : Bisim a₁ a₂) (hb : Bisim b₁ b₂) : Bisim (a₁ >>> b₁) (a₂ >>> b₂) where
  rel s₁ s₂ := ha.rel s₁.1 s₂.1 ∧ hb.rel s₁.2 s₂.2
  init_rel := ⟨ha.init_rel, hb.init_rel⟩
  step_rel s₁ s₂ i h := by
    rcases s₁ with ⟨sA₁, sB₁⟩
    rcases s₂ with ⟨sA₂, sB₂⟩
    rcases h with ⟨hrA, hrB⟩
    simp only [Machine.seq]
    have ⟨hsA, hoA⟩ := ha.step_rel sA₁ sA₂ i hrA
    rw [hoA]
    have ⟨hsB, hoB⟩ := hb.runList_eq hrB (a₂.step sA₂ i).2
    exact ⟨⟨hsA, hsB⟩, hoB⟩

/-- Parallel composition respects bisimulation (congruence). -/
def sum_congr {I₁ O₁ I₂ O₂ : Type} {a₁ a₂ : Machine I₁ O₁} {b₁ b₂ : Machine I₂ O₂}
    (ha : Bisim a₁ a₂) (hb : Bisim b₁ b₂) : Bisim (a₁ ⊕ₘ b₁) (a₂ ⊕ₘ b₂) where
  rel s₁ s₂ := ha.rel s₁.1 s₂.1 ∧ hb.rel s₁.2 s₂.2
  init_rel := ⟨ha.init_rel, hb.init_rel⟩
  step_rel s₁ s₂ i h := by
    rcases s₁ with ⟨sA₁, sB₁⟩
    rcases s₂ with ⟨sA₂, sB₂⟩
    rcases h with ⟨hrA, hrB⟩
    cases i with
    | inl i₁ =>
      simp only [Machine.sum]
      have ⟨hsA, hoA⟩ := ha.step_rel sA₁ sA₂ i₁ hrA
      exact ⟨⟨hsA, hrB⟩, congrArg (List.map Sum.inl) hoA⟩
    | inr i₂ =>
      simp only [Machine.sum]
      have ⟨hsB, hoB⟩ := hb.step_rel sB₁ sB₂ i₂ hrB
      exact ⟨⟨hrA, hsB⟩, congrArg (List.map Sum.inr) hoB⟩

end Bisim
end Integration.Core
