import Integration.Core.Machine
import Integration.Core.Properties

/-!
# EIP Pattern 3: Content-Based Router (Class 3 — Exclusive Choice Morphism)

Routes each incoming message exclusively to one typed branch based on message content.
Includes both binary routing (`M → A ⊕ B`) and general N-way typed routing (`M → Sigma Out`).
-/

namespace Integration.Patterns

open Integration.Core

/-- Binary exclusive Content-Based Router. -/
def contentBasedRouter {M A B : Type} (route : M → A ⊕ B) : Machine M (A ⊕ B) :=
  Machine.lift route

/-- N-way typed exclusive Content-Based Router over an arbitrary branch index type `K`. -/
def contentBasedRouterN {M K : Type} {Out : K → Type} (route : M → Sigma Out) :
    Machine M (Sigma Out) :=
  Machine.lift route

/-- Exclusivity: for every input `m`, exactly one branch receives the routed message. -/
theorem contentBasedRouter_exclusive {M A B : Type} (route : M → A ⊕ B) (m : M) :
    (∃ a, route m = Sum.inl a ∧ ((contentBasedRouter route).step () m).2 = [Sum.inl a]) ∨
    (∃ b, route m = Sum.inr b ∧ ((contentBasedRouter route).step () m).2 = [Sum.inr b]) := by
  cases h : route m with
  | inl a =>
    left
    exact ⟨a, rfl, by simp [contentBasedRouter, Machine.lift, Machine.liftMany, h]⟩
  | inr b =>
    right
    exact ⟨b, rfl, by simp [contentBasedRouter, Machine.lift, Machine.liftMany, h]⟩

/-- Information conservation for binary Content-Based Router. -/
theorem contentBasedRouter_conserves {M A B : Type} (route : M → A ⊕ B)
    (μM : M → Nat) (μA : A → Nat) (μB : B → Nat)
    (hpres : ∀ m, Sum.elim μA μB (route m) = μM m) :
    Conserves (contentBasedRouter route) μM (fun _ => 0) (Sum.elim μA μB) :=
  Conserves.lift route μM (Sum.elim μA μB) hpres

/-- Information conservation for N-way Content-Based Router. -/
theorem contentBasedRouterN_conserves {M K : Type} {Out : K → Type}
    (route : M → Sigma Out) (μM : M → Nat) (μOut : (k : K) → Out k → Nat)
    (hpres : ∀ m, μOut (route m).1 (route m).2 = μM m) :
    Conserves (contentBasedRouterN route) μM (fun _ => 0) (fun s => μOut s.1 s.2) :=
  Conserves.lift route μM (fun s => μOut s.1 s.2) hpres

end Integration.Patterns
