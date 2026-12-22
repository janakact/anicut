/-!
# Verified Last-Write-Wins Register (`Anicut/Distributed/Crdt/LWWRegister.lean`)

State-based CRDT for catalog metadata (e.g., item prices, product names, tax rates)
with deterministic `(timestamp, replicaId)` tie-breaking. Proves join-semilattice laws
(`merge_comm`, `merge_assoc`, `merge_idem`) with zero `sorry`.
-/

namespace Anicut.Distributed.Crdt

/-- Value tagged with a monotonic logical timestamp and deterministic tie-breaker `replicaId`. -/
structure LWWRegister (V : Type) where
  val       : V
  timestamp : Nat
  replicaId : Nat
  deriving Repr, DecidableEq

namespace LWWRegister

/-- Strict lexicographic ordering on `(timestamp, replicaId)`. -/
def ltKey {V : Type} (a b : LWWRegister V) : Bool :=
  decide (a.timestamp < b.timestamp ∨ (a.timestamp = b.timestamp ∧ a.replicaId < b.replicaId))

/-- Deterministic merge: picks the higher `(timestamp, replicaId)` entry. -/
def merge {V : Type} (a b : LWWRegister V) : LWWRegister V :=
  if ltKey a b then b else a

/-- Coherent pair predicate: equal `(timestamp, replicaId)` implies equal values. -/
def Coherent {V : Type} (a b : LWWRegister V) : Prop :=
  a.timestamp = b.timestamp → a.replicaId = b.replicaId → a.val = b.val

theorem ltKey_iff {V : Type} (a b : LWWRegister V) :
    ltKey a b = true ↔ (a.timestamp < b.timestamp ∨ (a.timestamp = b.timestamp ∧ a.replicaId < b.replicaId)) := by
  simp [ltKey]

theorem ltKey_trans {V : Type} {a b c : LWWRegister V}
    (h1 : ltKey a b = true) (h2 : ltKey b c = true) : ltKey a c = true := by
  rw [ltKey_iff] at h1 h2 ⊢
  omega

theorem ltKey_asymm {V : Type} {a b : LWWRegister V}
    (h1 : ltKey a b = true) (h2 : ltKey b a = true) : False := by
  rw [ltKey_iff] at h1 h2
  omega

theorem eq_of_not_lt {V : Type} {a b : LWWRegister V}
    (hCoh : Coherent a b) (h1 : ltKey a b = false) (h2 : ltKey b a = false) : a = b := by
  cases a with | mk va ta ra =>
  cases b with | mk vb tb rb =>
  have h1' : ¬ (ta < tb ∨ (ta = tb ∧ ra < rb)) := by
    intro h; have := (ltKey_iff ⟨va, ta, ra⟩ ⟨vb, tb, rb⟩).mpr h; simp [this] at h1
  have h2' : ¬ (tb < ta ∨ (tb = ta ∧ rb < ra)) := by
    intro h; have := (ltKey_iff ⟨vb, tb, rb⟩ ⟨va, ta, ra⟩).mpr h; simp [this] at h2
  have ht : ta = tb := by omega
  have hr : ra = rb := by omega
  have hv : va = vb := hCoh ht hr
  subst ht hr hv
  rfl

theorem merge_idem {V : Type} (a : LWWRegister V) :
    merge a a = a := by
  simp [merge, ltKey]

theorem merge_comm {V : Type} (a b : LWWRegister V) (hCoh : Coherent a b) :
    merge a b = merge b a := by
  simp only [merge]
  cases hab : ltKey a b with
  | true =>
    cases hba : ltKey b a with
    | true => exact absurd hba (fun h => ltKey_asymm hab h)
    | false => rfl
  | false =>
    cases hba : ltKey b a with
    | true => rfl
    | false => exact eq_of_not_lt hCoh hab hba

theorem merge_assoc {V : Type} (a b c : LWWRegister V) :
    merge (merge a b) c = merge a (merge b c) := by
  simp only [merge]
  by_cases hab : ltKey a b = true
  · by_cases hbc : ltKey b c = true
    · have hac : ltKey a c = true := ltKey_trans hab hbc
      simp [hab, hbc, hac]
    · simp [hab, hbc]
  · by_cases hbc : ltKey b c = true
    · by_cases hac : ltKey a c = true
      · simp [hab, hbc, hac]
      · simp [hab, hbc, hac]
    · have hnotac : ¬ (ltKey a c = true) := by
        intro hac
        rw [ltKey_iff] at hac
        have h1 : ¬ (a.timestamp < b.timestamp ∨ a.timestamp = b.timestamp ∧ a.replicaId < b.replicaId) := by
          intro h; exact hab ((ltKey_iff a b).mpr h)
        have h2 : ¬ (b.timestamp < c.timestamp ∨ b.timestamp = c.timestamp ∧ b.replicaId < c.replicaId) := by
          intro h; exact hbc ((ltKey_iff b c).mpr h)
        omega
      simp [hab, hbc, hnotac]

end LWWRegister

end Anicut.Distributed.Crdt
