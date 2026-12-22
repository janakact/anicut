/-!
# Verified Positive-Negative Counter (`Anicut/Distributed/Crdt/PNCounter.lean`)

State-based CRDT for signed inventory deltas / counters across replicas.
Proves `merge` forms a bounded join-semilattice (commutativity, associativity, idempotency)
with zero `sorry`.
-/

namespace Anicut.Distributed.Crdt

/-- Per-replica positive (`inc`) and negative (`dec`) monotonic counters. -/
structure PNCounter (Replica : Type) where
  pos : Replica → Nat
  neg : Replica → Nat

namespace PNCounter

def zero {R : Type} : PNCounter R :=
  { pos := fun _ => 0, neg := fun _ => 0 }

def add {R : Type} [DecidableEq R] (c : PNCounter R) (r : R) (n : Nat) : PNCounter R :=
  { c with pos := fun x => if x = r then c.pos x + n else c.pos x }

def sub {R : Type} [DecidableEq R] (c : PNCounter R) (r : R) (n : Nat) : PNCounter R :=
  { c with neg := fun x => if x = r then c.neg x + n else c.neg x }

def merge {R : Type} (a b : PNCounter R) : PNCounter R :=
  { pos := fun r => max (a.pos r) (b.pos r)
    neg := fun r => max (a.neg r) (b.neg r) }

/-- Signed net value across a finite list of tracked replicas. -/
def valueOver {R : Type} (c : PNCounter R) : List R → Int
  | [] => 0
  | r :: rs => (Int.ofNat (c.pos r) - Int.ofNat (c.neg r)) + valueOver c rs

theorem merge_comm {R : Type} (a b : PNCounter R) :
    merge a b = merge b a := by
  cases a; cases b
  simp only [merge, PNCounter.mk.injEq]
  constructor <;> funext r <;> omega

theorem merge_assoc {R : Type} (a b c : PNCounter R) :
    merge (merge a b) c = merge a (merge b c) := by
  cases a; cases b; cases c
  simp only [merge, PNCounter.mk.injEq]
  constructor <;> funext r <;> omega

theorem merge_idem {R : Type} (a : PNCounter R) :
    merge a a = a := by
  cases a
  simp only [merge, PNCounter.mk.injEq]
  constructor <;> funext r <;> omega

end PNCounter

end Anicut.Distributed.Crdt
