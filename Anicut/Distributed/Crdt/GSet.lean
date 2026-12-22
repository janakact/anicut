/-!
# Verified Grow-Only Set (`Anicut/Distributed/Crdt/GSet.lean`)

State-based CRDT for append-only immutable receipts, audit entries, and processed outbox IDs.
Proves join-semilattice laws (`merge_comm`, `merge_assoc`, `merge_idem`) with zero `sorry`.
-/

namespace Anicut.Distributed.Crdt

/-- Predicate-based Grow-Only Set (`α → Bool`) with pure pointwise OR merge. -/
structure GSet (α : Type) where
  contains : α → Bool

namespace GSet

def empty {α : Type} : GSet α :=
  { contains := fun _ => false }

def insert {α : Type} [DecidableEq α] (s : GSet α) (x : α) : GSet α :=
  { contains := fun y => y == x || s.contains y }

def merge {α : Type} (a b : GSet α) : GSet α :=
  { contains := fun x => a.contains x || b.contains x }

theorem insert_mem {α : Type} [DecidableEq α] (s : GSet α) (x : α) :
    (s.insert x).contains x = true := by
  simp [insert]

theorem merge_comm {α : Type} (a b : GSet α) :
    merge a b = merge b a := by
  cases a; cases b
  simp only [merge, GSet.mk.injEq]
  funext x
  exact Bool.or_comm _ _

theorem merge_assoc {α : Type} (a b c : GSet α) :
    merge (merge a b) c = merge a (merge b c) := by
  cases a; cases b; cases c
  simp only [merge, GSet.mk.injEq]
  funext x
  exact Bool.or_assoc _ _ _

theorem merge_idem {α : Type} (a : GSet α) :
    merge a a = a := by
  cases a
  simp only [merge, GSet.mk.injEq]
  funext x
  exact Bool.or_self _

end GSet

end Anicut.Distributed.Crdt
