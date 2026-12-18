import Integration.Core.Properties

/-!
# Verified Key-Value Store (`KVMap`)

A simple, pure association-list key-value map (`List (K × V)`) with duplicate-free keys
and verified lookup, upsert, erase, and total-weight arithmetic lemmas.
Used by stateful correlation EIP patterns such as `Aggregator`.
-/

namespace Integration.Components

/-- A pure key-value map represented as an association list. -/
abbrev KVMap (K V : Type) := List (K × V)

namespace KVMap

/-- Lookup the first value associated with key `k`. -/
def lookup {K V : Type} [DecidableEq K] (k : K) : KVMap K V → Option V
  | [] => none
  | (k', v) :: rest => if k' = k then some v else lookup k rest

/-- Insert or replace the value for key `k` (preserving uniqueness if keys were unique). -/
def upsert {K V : Type} [DecidableEq K] (k : K) (v : V) : KVMap K V → KVMap K V
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k' = k then (k, v) :: rest
    else (k', v') :: upsert k v rest

/-- Remove the entry for key `k` (and return its previous value if present). -/
def take {K V : Type} [DecidableEq K] (k : K) : KVMap K V → Option V × KVMap K V
  | [] => (none, [])
  | (k', v') :: rest =>
    if k' = k then (some v', rest)
    else
      let (found, rest') := take k rest
      (found, (k', v') :: rest')

/-- Total information weight stored across all values in the map. -/
def weight {K V : Type} (μV : V → Nat) : KVMap K V → Nat
  | [] => 0
  | (_, v) :: rest => μV v + weight μV rest

/-- Key-uniqueness invariant (`Nodup` on keys). -/
def NoDupKeys {K V : Type} : KVMap K V → Prop
  | [] => True
  | (k, _) :: rest => (∀ p ∈ rest, p.1 ≠ k) ∧ NoDupKeys rest

/-- Every `(k, v)` entry in the map satisfies predicate `P k v`. -/
def AllEntries {K V : Type} (P : K → V → Prop) (m : KVMap K V) : Prop :=
  ∀ k v, (k, v) ∈ m → P k v

theorem lookup_mem {K V : Type} [DecidableEq K] {k : K} {v : V} {m : KVMap K V}
    (h : lookup k m = some v) : (k, v) ∈ m := by
  induction m with
  | nil => simp [lookup] at h
  | cons entry rest ih =>
    rcases entry with ⟨k', v'⟩
    simp only [lookup] at h
    split at h
    · rename_i heq
      cases h
      subst heq
      exact List.Mem.head rest
    · exact List.Mem.tail _ (ih h)

theorem mem_upsert {K V : Type} [DecidableEq K] {k k' : K} {v v' : V} {m : KVMap K V}
    (h : (k', v') ∈ upsert k v m) : (k' = k ∧ v' = v) ∨ (k', v') ∈ m := by
  induction m with
  | nil =>
    simp [upsert] at h
    exact Or.inl h
  | cons entry rest ih =>
    rcases entry with ⟨k₀, v₀⟩
    simp only [upsert] at h
    split at h
    · rcases List.mem_cons.mp h with hhead | htail
      · injection hhead with hk hv
        exact Or.inl ⟨hk, hv⟩
      · exact Or.inr (List.Mem.tail _ htail)
    · rcases List.mem_cons.mp h with hhead | htail
      · exact Or.inr (hhead ▸ List.Mem.head rest)
      · rcases ih htail with heq | hmem
        · exact Or.inl heq
        · exact Or.inr (List.Mem.tail _ hmem)

theorem mem_take_snd {K V : Type} [DecidableEq K] {k k' : K} {v' : V} {m : KVMap K V}
    (h : (k', v') ∈ (take k m).2) : (k', v') ∈ m := by
  induction m with
  | nil => simp [take] at h
  | cons entry rest ih =>
    rcases entry with ⟨k₀, v₀⟩
    simp only [take] at h
    split at h
    · exact List.Mem.tail _ h
    · rcases List.mem_cons.mp h with hhead | htail
      · exact hhead ▸ List.Mem.head rest
      · exact List.Mem.tail _ (ih htail)

theorem allEntries_upsert {K V : Type} [DecidableEq K] {P : K → V → Prop} {m : KVMap K V}
    (hm : AllEntries P m) {k : K} {v : V} (hv : P k v) :
    AllEntries P (upsert k v m) := by
  intro k' v' hmem
  rcases mem_upsert hmem with ⟨rfl, rfl⟩ | hold
  · exact hv
  · exact hm k' v' hold

theorem allEntries_take {K V : Type} [DecidableEq K] {P : K → V → Prop} {m : KVMap K V}
    (hm : AllEntries P m) (k : K) :
    AllEntries P (take k m).2 := by
  intro k' v' hmem
  exact hm k' v' (mem_take_snd hmem)

theorem weight_upsert_none {K V : Type} [DecidableEq K] (μV : V → Nat) (k : K) (v : V) (m : KVMap K V)
    (hnone : lookup k m = none) :
    weight μV (upsert k v m) = weight μV m + μV v := by
  induction m with
  | nil => simp [upsert, weight]
  | cons entry rest ih =>
    rcases entry with ⟨k₀, v₀⟩
    simp only [lookup] at hnone
    split at hnone
    · simp at hnone
    · rename_i hne
      simp only [upsert, hne, ↓reduceIte, weight]
      have ih' := ih hnone
      omega

theorem weight_upsert_some {K V : Type} [DecidableEq K] (μV : V → Nat) (k : K) (vOld vNew : V)
    (m : KVMap K V) (hsome : lookup k m = some vOld) :
    weight μV (upsert k vNew m) + μV vOld = weight μV m + μV vNew := by
  induction m with
  | nil => simp [lookup] at hsome
  | cons entry rest ih =>
    rcases entry with ⟨k₀, v₀⟩
    simp only [lookup] at hsome
    split at hsome
    · rename_i heq
      cases hsome
      simp only [upsert, heq, ↓reduceIte, weight]
      omega
    · rename_i hne
      simp only [upsert, hne, ↓reduceIte, weight]
      have ih' := ih hsome
      omega

theorem take_fst_eq_lookup {K V : Type} [DecidableEq K] (k : K) (m : KVMap K V) :
    (take k m).1 = lookup k m := by
  induction m with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨k₀, v₀⟩
    simp only [take, lookup]
    split
    · rfl
    · exact ih

theorem weight_take_none {K V : Type} [DecidableEq K] (μV : V → Nat) (k : K) (m : KVMap K V)
    (hnone : lookup k m = none) :
    weight μV (take k m).2 = weight μV m := by
  induction m with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨k₀, v₀⟩
    simp only [lookup] at hnone
    split at hnone
    · simp at hnone
    · rename_i hne
      simp only [take, hne, ↓reduceIte, weight]
      rw [ih hnone]

theorem weight_take_some {K V : Type} [DecidableEq K] (μV : V → Nat) (k : K) (v : V) (m : KVMap K V)
    (hsome : lookup k m = some v) :
    weight μV m = μV v + weight μV (take k m).2 := by
  induction m with
  | nil => simp [lookup] at hsome
  | cons entry rest ih =>
    rcases entry with ⟨k₀, v₀⟩
    simp only [lookup] at hsome
    split at hsome
    · rename_i heq
      cases hsome
      simp only [take, heq, ↓reduceIte, weight]
    · rename_i hne
      simp only [take, hne, ↓reduceIte, weight]
      have ih' := ih hsome
      omega

end KVMap
end Integration.Components
