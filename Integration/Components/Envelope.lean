import Integration.Core.Properties

/-!
# Algebraic Message & Envelope Types (EIP Class 1)

Defines typed message wrappers used across correlation-based patterns:
- `Envelope K P`: a payload `P` tagged with a correlation identifier `K`.
- `Fragment K P`: a sequenced fragment emitted by a `Splitter` and consumed by an `Aggregator`.
- Indicator weight functions for proving per-key and per-payload information conservation.
-/

namespace Integration.Components

/-- A message carrying an explicit correlation identifier `corrId : K` and payload `P`. -/
structure Envelope (K P : Type) where
  corrId : K
  payload : P
  deriving DecidableEq, Repr

/-- A sequenced message fragment belonging to a correlation group `corrId : K`. -/
structure Fragment (K P : Type) where
  corrId : K
  seqIndex : Nat
  seqSize : Nat
  payload : P
  deriving DecidableEq, Repr

/-- Indicator weight: `1` if `k₁ == k₂`, else `0`. -/
def keyIndicator {K : Type} [BEq K] (target : K) (k : K) : Nat :=
  if k == target then 1 else 0

/-- Weight of an `Envelope` with respect to a target correlation key. -/
def envelopeKeyWeight {K P : Type} [BEq K] (target : K) (e : Envelope K P) : Nat :=
  keyIndicator target e.corrId

/-- Weight of a `Fragment` with respect to a target correlation key. -/
def fragmentKeyWeight {K P : Type} [BEq K] (target : K) (f : Fragment K P) : Nat :=
  keyIndicator target f.corrId

end Integration.Components
