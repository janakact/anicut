import Anicut.Core.Machine
import Anicut.Core.Properties

/-!
# Idempotent Receiver & Per-Device Causal Ordering (`Anicut/Patterns/IdempotentReceiver.lean`)

Reusable stateful EIP wrapper protecting any deterministic `Machine I O` from
unreliable mobile / offline-sync networks that duplicate or reorder batched envelopes:

1. `idempotentReceiver`: deduplicates by `EventId`, caching emitted outputs so duplicate
   deliveries return the cached ACK without re-stepping the inner machine `m`.
2. `causalSequencer`: enforces strictly monotonic per-device sequence numbers (`seq = 0, 1, 2, ...`),
   buffering out-of-order future events (`seq > nextSeq`) and ignoring stale events (`seq < nextSeq`).
3. `idempotentCausalReceiver`: combines both into a single production receiver wrapper.

Every theorem (`duplicate_noop`, `causal_monotonic`, `invariant_lift`, `conserves_lift`)
is proved with zero `sorry` and standard Lean axioms only.
-/

namespace Anicut.Patterns

open Anicut.Core

/-- Wire envelope carrying per-device causal sequence and globally unique `eventId`. -/
structure EventEnvelope (DeviceId EventId I : Type) where
  deviceId : DeviceId
  seq      : Nat
  eventId  : EventId
  payload  : I
  deriving Repr, DecidableEq

/-- Output emitted by an idempotent receiver: either a fresh execution or a cached duplicate ACK. -/
inductive ReceiverOut (EventId O : Type) where
  | fresh     (eventId : EventId) (outputs : List O)
  | duplicate (eventId : EventId) (cached : List O)
  | buffered  (eventId : EventId) (seq : Nat)
  | stale     (eventId : EventId) (seq : Nat)
  deriving Repr, DecidableEq

/-! ### 1. Idempotent Receiver (Deduplication by `EventId`) -/

/-- State of an `idempotentReceiver` wrapping inner machine `m`. -/
structure IdemState (S EventId O : Type) where
  inner : S
  seen  : List (EventId × List O)

/-- Look up a previously processed `EventId` in the seen cache. -/
def lookupSeen {EventId O : Type} [DecidableEq EventId]
    (seen : List (EventId × List O)) (eid : EventId) : Option (List O) :=
  match seen.find? (fun p => p.1 == eid) with
  | some (_, outs) => some outs
  | none => none

/-- Wrap any `Machine I O` so duplicate `eventId` deliveries are pure no-ops on `m.State`. -/
def idempotentReceiver {DeviceId EventId I O : Type} [DecidableEq EventId]
    (m : Machine I O) :
    Machine (EventEnvelope DeviceId EventId I) (ReceiverOut EventId O) where
  State := IdemState m.State EventId O
  init  := { inner := m.init, seen := [] }
  step  := fun s env =>
    match lookupSeen s.seen env.eventId with
    | some cached =>
      (s, [.duplicate env.eventId cached])
    | none =>
      let (inner', outs) := m.step s.inner env.payload
      ({ inner := inner', seen := (env.eventId, outs) :: s.seen }, [.fresh env.eventId outs])

/-- Re-submitting any already-processed `EventEnvelope` leaves inner state unchanged and emits cached ACK. -/
theorem idempotentReceiver_duplicate_noop {DeviceId EventId I O : Type} [DecidableEq EventId]
    (m : Machine I O) (s : IdemState m.State EventId O)
    (env : EventEnvelope DeviceId EventId I) (cached : List O)
    (hSeen : lookupSeen s.seen env.eventId = some cached) :
    (idempotentReceiver m).step s env = (s, [.duplicate env.eventId cached]) := by
  simp [idempotentReceiver, hSeen]

/-- After processing a fresh `EventEnvelope`, immediately re-submitting it is a no-op. -/
theorem idempotentReceiver_repeat_is_noop {DeviceId EventId I O : Type} [DecidableEq EventId]
    (m : Machine I O) (s : IdemState m.State EventId O)
    (env : EventEnvelope DeviceId EventId I) :
    let (s1, _) := (idempotentReceiver m).step s env
    ((idempotentReceiver m).step s1 env).1 = s1 := by
  dsimp only [idempotentReceiver]
  cases h : lookupSeen s.seen env.eventId with
  | some cached =>
    simp [h]
  | none =>
    simp [lookupSeen, List.find?]

/-- Any inductive invariant `Invariant m P` lifts automatically through `idempotentReceiver`. -/
theorem idempotentReceiver_invariant_lift {DeviceId EventId I O : Type} [DecidableEq EventId]
    {m : Machine I O} {P : m.State → Prop} (hInv : Invariant m P) :
    Invariant (idempotentReceiver (DeviceId := DeviceId) (EventId := EventId) m) (fun s => P s.inner) where
  init := hInv.init
  step := fun s env hs => by
    dsimp only [idempotentReceiver]
    cases h : lookupSeen s.seen env.eventId with
    | some _ => exact hs
    | none => exact hInv.step s.inner env.payload hs

/-- Extract fresh domain outputs (ignoring duplicate/buffered/stale ACKs) for conservation accounting. -/
def freshOutputs {EventId O : Type} : ReceiverOut EventId O → List O
  | .fresh _ outs => outs
  | .duplicate _ _ => []
  | .buffered _ _ => []
  | .stale _ _ => []

/-- Conservation lifts cleanly across `idempotentReceiver` (duplicates contribute 0 fresh weight). -/
theorem idempotentReceiver_conserves_fresh {DeviceId EventId I O : Type} [DecidableEq EventId]
    {m : Machine I O} {μI : I → Nat} {μS : m.State → Nat} {μO : O → Nat}
    (hC : Conserves m μI μS μO)
    (s : IdemState m.State EventId O) (env : EventEnvelope DeviceId EventId I) :
    let (s', routs) := (idempotentReceiver m).step s env
    let addedWeight := match lookupSeen s.seen env.eventId with
      | some _ => 0
      | none   => μI env.payload
    μS s.inner + addedWeight =
      μS s'.inner + listWeight (fun r => listWeight μO (freshOutputs r)) routs := by
  dsimp only [idempotentReceiver]
  cases h : lookupSeen s.seen env.eventId with
  | some cached =>
    simp [freshOutputs, listWeight]
  | none =>
    have hstep := hC.step_conserves s.inner env.payload
    simp [freshOutputs, listWeight, hstep]

/-! ### 2. Per-Device Causal Sequencer + Idempotent Receiver -/

/-- State of a combined idempotent + per-device causal receiver. -/
structure CausalIdemState (S DeviceId EventId I O : Type) where
  inner   : S
  nextSeq : DeviceId → Nat
  seen    : List (EventId × List O)
  pending : List (EventEnvelope DeviceId EventId I)
  execLog : List (DeviceId × Nat)   -- ghost/observable history of executed `(deviceId, seq)` pairs

/-- Extract a single matching `(deviceId, seq)` envelope from the holdback buffer. -/
def popReady {DeviceId EventId I : Type} [DecidableEq DeviceId]
    (dev : DeviceId) (targetSeq : Nat) :
    List (EventEnvelope DeviceId EventId I) →
    Option (EventEnvelope DeviceId EventId I × List (EventEnvelope DeviceId EventId I))
  | [] => none
  | e :: rest =>
    if e.deviceId == dev && e.seq == targetSeq then
      some (e, rest)
    else
      match popReady dev targetSeq rest with
      | none => none
      | some (found, rem) => some (found, e :: rem)

/-- Drain contiguous ready buffered envelopes for `dev` in strictly increasing `seq` order. -/
def drainReady {DeviceId EventId I O : Type} [DecidableEq DeviceId] [DecidableEq EventId]
    (m : Machine I O) (dev : DeviceId) :
    Nat → CausalIdemState m.State DeviceId EventId I O →
    CausalIdemState m.State DeviceId EventId I O × List (ReceiverOut EventId O)
  | 0, s => (s, [])
  | fuel + 1, s =>
    let expected := s.nextSeq dev
    match popReady dev expected s.pending with
    | none => (s, [])
    | some (env, remPending) =>
      match lookupSeen s.seen env.eventId with
      | some cached =>
        let s1 := { s with pending := remPending }
        let (s2, more) := drainReady m dev fuel s1
        (s2, .duplicate env.eventId cached :: more)
      | none =>
        let (inner', outs) := m.step s.inner env.payload
        let s1 : CausalIdemState m.State DeviceId EventId I O := {
          inner   := inner'
          nextSeq := fun d => if d = dev then expected + 1 else s.nextSeq d
          seen    := (env.eventId, outs) :: s.seen
          pending := remPending
          execLog := s.execLog ++ [(dev, expected)]
        }
        let (s2, more) := drainReady m dev fuel s1
        (s2, .fresh env.eventId outs :: more)

/--
Production `idempotentCausalReceiver`:
- Duplicates (matching `eventId` in `seen`) immediately return `.duplicate` without touching `inner`.
- Stale sequence numbers (`env.seq < nextSeq env.deviceId`) return `.stale` without touching `inner`.
- Future out-of-order sequence numbers (`env.seq > nextSeq env.deviceId`) are buffered in `pending`.
- In-order envelopes (`env.seq = nextSeq env.deviceId`) execute `m.step`, advance `nextSeq`, and
  automatically drain any contiguous buffered successors in strictly increasing `seq` order.
-/
def idempotentCausalReceiver {DeviceId EventId I O : Type} [DecidableEq DeviceId] [DecidableEq EventId]
    (m : Machine I O) :
    Machine (EventEnvelope DeviceId EventId I) (ReceiverOut EventId O) where
  State := CausalIdemState m.State DeviceId EventId I O
  init  := { inner := m.init, nextSeq := fun _ => 0, seen := [], pending := [], execLog := [] }
  step  := fun s env =>
    match lookupSeen s.seen env.eventId with
    | some cached =>
      (s, [.duplicate env.eventId cached])
    | none =>
      let expected := s.nextSeq env.deviceId
      if env.seq < expected then
        (s, [.stale env.eventId env.seq])
      else if env.seq > expected then
        ({ s with pending := env :: s.pending }, [.buffered env.eventId env.seq])
      else
        let (inner', outs) := m.step s.inner env.payload
        let s1 : CausalIdemState m.State DeviceId EventId I O := {
          inner   := inner'
          nextSeq := fun d => if d = env.deviceId then expected + 1 else s.nextSeq d
          seen    := (env.eventId, outs) :: s.seen
          pending := s.pending
          execLog := s.execLog ++ [(env.deviceId, expected)]
        }
        let (s2, drained) := drainReady m env.deviceId s1.pending.length s1
        (s2, .fresh env.eventId outs :: drained)

/-- Duplicate delivery on `idempotentCausalReceiver` is a pure no-op on inner state and sequence numbers. -/
theorem causalIdem_duplicate_noop {DeviceId EventId I O : Type} [DecidableEq DeviceId] [DecidableEq EventId]
    (m : Machine I O) (s : CausalIdemState m.State DeviceId EventId I O)
    (env : EventEnvelope DeviceId EventId I) (cached : List O)
    (hSeen : lookupSeen s.seen env.eventId = some cached) :
    (idempotentCausalReceiver m).step s env = (s, [.duplicate env.eventId cached]) := by
  simp [idempotentCausalReceiver, hSeen]

/-- Helper: `drainReady` preserves any inductive invariant `P` of inner machine `m`. -/
theorem drainReady_preserves_inv {DeviceId EventId I O : Type} [DecidableEq DeviceId] [DecidableEq EventId]
    {m : Machine I O} {P : m.State → Prop} (hInv : Invariant m P)
    (dev : DeviceId) (fuel : Nat) (s : CausalIdemState m.State DeviceId EventId I O)
    (hs : P s.inner) :
    P (drainReady m dev fuel s).1.inner := by
  induction fuel generalizing s with
  | zero => simpa [drainReady] using hs
  | succ f ih =>
    dsimp only [drainReady]
    cases popReady dev (s.nextSeq dev) s.pending with
    | none => exact hs
    | some p =>
      rcases p with ⟨env, rem⟩
      dsimp only
      cases lookupSeen s.seen env.eventId with
      | some cached => dsimp only; exact ih _ hs
      | none => dsimp only; exact ih _ (hInv.step s.inner env.payload hs)

/-- Any inductive invariant `Invariant m P` lifts automatically through `idempotentCausalReceiver`. -/
theorem causalIdem_invariant_lift {DeviceId EventId I O : Type} [DecidableEq DeviceId] [DecidableEq EventId]
    {m : Machine I O} {P : m.State → Prop} (hInv : Invariant m P) :
    Invariant (idempotentCausalReceiver (DeviceId := DeviceId) (EventId := EventId) m) (fun s => P s.inner) where
  init := hInv.init
  step := fun s env hs => by
    dsimp only [idempotentCausalReceiver]
    cases lookupSeen s.seen env.eventId with
    | some _ => exact hs
    | none =>
      by_cases hlt : env.seq < s.nextSeq env.deviceId
      · simp [hlt, hs]
      · by_cases hgt : env.seq > s.nextSeq env.deviceId
        · simp [hlt, hgt, hs]
        · simp only [hlt, hgt, ↓reduceIte]
          exact drainReady_preserves_inv hInv env.deviceId _ _ (hInv.step s.inner env.payload hs)

/-- Per-device causal monotonicity predicate: all logged executions for `d` are strictly below `nextSeq d`
    and recorded in strictly increasing `seq` order. -/
def CausalOrdered {S DeviceId EventId I O : Type} [DecidableEq DeviceId]
    (s : CausalIdemState S DeviceId EventId I O) : Prop :=
  ∀ d,
    (∀ k, (d, k) ∈ s.execLog → k < s.nextSeq d) ∧
    (s.execLog.filter (fun p => decide (p.1 = d)) |>.map Prod.snd).Pairwise (· < ·)

private theorem pairwise_append_gt {xs : List Nat} {n : Nat}
    (hp : xs.Pairwise (· < ·)) (hall : ∀ x ∈ xs, x < n) :
    (xs ++ [n]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨hp, List.pairwise_singleton _ _, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst hb
  exact hall a ha

private theorem causalOrdered_step_log {S DeviceId EventId I O : Type} [DecidableEq DeviceId]
    (s : CausalIdemState S DeviceId EventId I O) (dev : DeviceId)
    (inner' : S) (seen' : List (EventId × List O)) (pending' : List (EventEnvelope DeviceId EventId I))
    (hOrd : CausalOrdered s) :
    CausalOrdered {
      inner   := inner'
      nextSeq := fun d => if d = dev then s.nextSeq dev + 1 else s.nextSeq d
      seen    := seen'
      pending := pending'
      execLog := s.execLog ++ [(dev, s.nextSeq dev)]
    } := by
  intro d
  rcases hOrd d with ⟨hBound, hPair⟩
  by_cases hEq : d = dev
  · subst hEq
    constructor
    · intro k hk
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hk
      rcases hk with hkOld | ⟨_, rfl⟩
      · simp only [↓reduceIte]; have := hBound k hkOld; omega
      · simp only [↓reduceIte]; omega
    · simp only [List.filter_append, List.filter_cons, decide_true, List.filter_nil, List.map_append]
      apply pairwise_append_gt hPair
      intro x hx
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
      rcases hx with ⟨⟨d', k'⟩, ⟨hmem, rfl⟩, rfl⟩
      exact hBound k' hmem
  · constructor
    · intro k hk
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hk
      rcases hk with hkOld | ⟨hDeq, _⟩
      · simp only [hEq, ↓reduceIte]; exact hBound k hkOld
      · exact absurd hDeq hEq
    · have hNe : (dev = d) = False := propext ⟨fun h => hEq h.symm, False.elim⟩
      simp [List.filter_append, hNe, hPair]

private theorem drainReady_preserves_causal {DeviceId EventId I O : Type}
    [DecidableEq DeviceId] [DecidableEq EventId]
    (m : Machine I O) (dev : DeviceId) (fuel : Nat)
    (s : CausalIdemState m.State DeviceId EventId I O)
    (hOrd : CausalOrdered s) :
    CausalOrdered (drainReady m dev fuel s).1 := by
  induction fuel generalizing s with
  | zero => simpa [drainReady] using hOrd
  | succ f ih =>
    dsimp only [drainReady]
    cases popReady dev (s.nextSeq dev) s.pending with
    | none => exact hOrd
    | some p =>
      rcases p with ⟨env, rem⟩
      dsimp only
      cases lookupSeen s.seen env.eventId with
      | some _ => dsimp only; exact ih _ hOrd
      | none => dsimp only; exact ih _ (causalOrdered_step_log s dev _ _ _ hOrd)

/-- **Causal Order Theorem:** For EVERY device and ANY adversarial reordering/duplication trace,
    `idempotentCausalReceiver` executes inner `m` strictly in monotonically increasing `seq` order. -/
theorem causalIdem_causal_order {DeviceId EventId I O : Type} [DecidableEq DeviceId] [DecidableEq EventId]
    (m : Machine I O) :
    Invariant (idempotentCausalReceiver (DeviceId := DeviceId) (EventId := EventId) m) CausalOrdered where
  init := by
    intro d
    constructor
    · intro k hk; cases hk
    · simp [idempotentCausalReceiver]
  step := fun s env hOrd => by
    dsimp only [idempotentCausalReceiver]
    cases lookupSeen s.seen env.eventId with
    | some _ => exact hOrd
    | none =>
      by_cases hlt : env.seq < s.nextSeq env.deviceId
      · simp [hlt]; exact hOrd
      · by_cases hgt : env.seq > s.nextSeq env.deviceId
        · simp [hlt, hgt]; exact hOrd
        · simp only [hlt, hgt, ↓reduceIte]
          exact drainReady_preserves_causal m env.deviceId _ _ (causalOrdered_step_log s env.deviceId _ _ _ hOrd)

end Anicut.Patterns
