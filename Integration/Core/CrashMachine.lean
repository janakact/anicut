import Integration.Core.Machine
import Integration.Core.Properties

/-!
# Crash-Restart Semantics (`Integration/Core/CrashMachine.lean`)

Reusable formal model for stateful machines running with an **external durable
storage client** (e.g., PostgreSQL + Kafka).

Key design principle:
- The Lean core contains **no database driver or internal storage engine**.
- Every committed state transition emits a serialized checkpoint on the
  `storagePersist` output channel for the external storage client to persist.
- An unexpected shutdown (`CrashInput.crash`) wipes volatile RAM back to `m.init`
  and puts the machine into `RunStatus.recovering`, blocking all domain commands
  until recovery completes.
- Recovery (`CrashInput.restoreFromLog` or validated `CrashInput.restoreBlob`)
  decodes the persisted wire representation through a `VerifiedCodec` and resumes
  `RunStatus.ready`.

Any inductive state invariant `Invariant m P` lifts automatically to survive
arbitrary crash/restart interleavings.
-/

namespace Integration.Core

/-- Lossless serialization contract between internal durable state `D` and wire format `W`. -/
structure VerifiedCodec (D W : Type) where
  encode    : D → W
  decode    : W → Option D
  roundtrip : ∀ d, decode (encode d) = some d

/-- Runtime lifecycle status of a crash-aware machine. -/
inductive RunStatus where
  | ready
  | recovering
  deriving Repr, DecidableEq

/-- Inputs to a crash-resilient machine: normal domain commands, crashes, and storage restores. -/
inductive CrashInput (I W : Type) where
  | domain         (input : I)
  | crash
  | restoreFromLog
  | restoreBlob    (blob : W)
  deriving Repr, DecidableEq

/-- Outputs of a crash-resilient machine: domain outputs + storage & lifecycle events. -/
inductive CrashOutput (O W : Type) where
  | domainOut        (out : O)
  | storagePersist   (blob : W)
  | blockedRecovering
  | crashed
  | restored         (ok : Bool)
  deriving Repr, DecidableEq

/-- Combined state of volatile process RAM and the external durable storage log. -/
structure CrashState (S W : Type) where
  status  : RunStatus
  ram     : S
  durable : Option W
  deriving Repr, DecidableEq

/--
Lift any deterministic `Machine I O` with a `VerifiedCodec m.State W` and an optional
runtime checkpoint validator `validate : m.State → Bool` into a crash-resilient machine.

- While `status = .recovering`, incoming domain commands are blocked (`blockedRecovering`).
- On `.crash`, volatile `ram` is wiped to `m.init` and `status` becomes `.recovering`,
  while `durable` (held by the external Postgres/Kafka storage client) survives.
- On `.restoreFromLog`, the machine decodes `durable` via `codec.decode` and restores
  the exact pre-crash state.
- On `.restoreBlob blob` (cold OS restart receiving a checkpoint over TCP/Kafka from
  Postgres), the machine decodes `blob` AND verifies `validate s = true` before resuming.
-/
def crashLift {I O W : Type} (m : Machine I O)
    (codec : VerifiedCodec m.State W)
    (validate : m.State → Bool) :
    Machine (CrashInput I W) (CrashOutput O W) where
  State := CrashState m.State W
  init  := { status := .ready, ram := m.init, durable := none }
  step  := fun cs ev =>
    match ev with
    | .domain i =>
      match cs.status with
      | .recovering =>
        (cs, [.blockedRecovering])
      | .ready =>
        let (s', outs) := m.step cs.ram i
        let blob := codec.encode s'
        let cs' : CrashState m.State W := {
          status  := .ready
          ram     := s'
          durable := some blob
        }
        (cs', outs.map CrashOutput.domainOut ++ [.storagePersist blob])
    | .crash =>
      ({ status := .recovering, ram := m.init, durable := cs.durable }, [.crashed])
    | .restoreFromLog =>
      match cs.durable with
      | none =>
        ({ status := .ready, ram := m.init, durable := none }, [.restored true])
      | some blob =>
        match codec.decode blob with
        | some s =>
          ({ status := .ready, ram := s, durable := some blob }, [.restored true])
        | none =>
          (cs, [.restored false])
    | .restoreBlob blob =>
      match codec.decode blob with
      | some s =>
        if validate s then
          ({ status := .ready, ram := s, durable := some blob }, [.restored true])
        else
          (cs, [.restored false])
      | none =>
        (cs, [.restored false])

/-- Extract only domain-level outputs emitted by a `crashLift` machine. -/
def crashDomainOutputs {O W : Type} : List (CrashOutput O W) → List O
  | [] => []
  | .domainOut o :: rest => o :: crashDomainOutputs rest
  | _ :: rest            => crashDomainOutputs rest

theorem crashDomainOutputs_append {O W : Type} (a b : List (CrashOutput O W)) :
    crashDomainOutputs (a ++ b) = crashDomainOutputs a ++ crashDomainOutputs b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [crashDomainOutputs, ih]

theorem crashDomainOutputs_map_domainOut {O W : Type} (os : List O) :
    crashDomainOutputs (os.map (CrashOutput.domainOut (W := W))) = os := by
  induction os with
  | nil => rfl
  | cons o os ih => simp [crashDomainOutputs, ih]

/-- Lifted invariant on `CrashState`: both volatile RAM and any persisted durable checkpoint
    satisfy `P`. -/
def CrashInv {I O W : Type} (m : Machine I O) (codec : VerifiedCodec m.State W)
    (P : m.State → Prop) (cs : CrashState m.State W) : Prop :=
  P cs.ram ∧
  (∀ blob, cs.durable = some blob → ∃ d, codec.decode blob = some d ∧ P d)

/--
**Universal Crash-Safety Lifting Theorem:**
If `P` is an inductive invariant of `m` and the runtime checkpoint validator `validate`
is sound (`validate s = true → P s`), then `P` holds across EVERY arbitrary sequence of
domain commands, unexpected crashes, log restores, and external checkpoint restores.
-/
theorem crashLift_invariant {I O W : Type} {m : Machine I O}
    (codec : VerifiedCodec m.State W)
    (validate : m.State → Bool)
    {P : m.State → Prop}
    (hInv : Invariant m P)
    (hVal : ∀ s, validate s = true → P s) :
    Invariant (crashLift m codec validate) (CrashInv m codec P) where
  init := ⟨hInv.init, fun _ h => nomatch h⟩
  step := fun cs ev h => by
    rcases h with ⟨hRam, hDur⟩
    cases ev with
    | domain i =>
      cases hst : cs.status with
      | recovering =>
        simp only [crashLift, hst]
        exact ⟨hRam, hDur⟩
      | ready =>
        simp only [crashLift, hst]
        have hStep : P (m.step cs.ram i).1 := hInv.step cs.ram i hRam
        refine ⟨hStep, fun blob hb => ?_⟩
        cases hb
        exact ⟨(m.step cs.ram i).1, codec.roundtrip _, hStep⟩
    | crash =>
      simp only [crashLift]
      exact ⟨hInv.init, hDur⟩
    | restoreFromLog =>
      simp only [crashLift]
      cases hdb : cs.durable with
      | none =>
        exact ⟨hInv.init, fun _ h => nomatch h⟩
      | some blob =>
        rcases hDur blob hdb with ⟨d, hdec, hPd⟩
        simp only [hdec]
        refine ⟨hPd, fun b hb => ?_⟩
        cases hb
        exact ⟨d, hdec, hPd⟩
    | restoreBlob blob =>
      simp only [crashLift]
      cases hdec : codec.decode blob with
      | none =>
        exact ⟨hRam, hDur⟩
      | some s =>
        by_cases hv : validate s = true
        · simp only [hv, ↓reduceIte]
          have hPs := hVal s hv
          refine ⟨hPs, fun b hb => ?_⟩
          cases hb
          exact ⟨s, hdec, hPs⟩
        · simp only [hv, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hRam, hDur⟩

/-- **Recovery Isolation Theorem:** While `status = .recovering`, no domain output can ever be emitted. -/
theorem crashLift_no_domain_output_while_recovering {I O W : Type}
    (m : Machine I O) (codec : VerifiedCodec m.State W) (validate : m.State → Bool)
    (cs : CrashState m.State W) (i : I) (hrec : cs.status = .recovering) :
    crashDomainOutputs ((crashLift m codec validate).step cs (.domain i)).2 = [] := by
  simp [crashLift, hrec, crashDomainOutputs]

/--
**Log-Replay Equivalence Theorem:**
For traces without external blob injection (only `.domain`, `.crash`, and `.restoreFromLog`),
the volatile state after a `.crash` followed immediately by `.restoreFromLog` is **identical**
to the pre-crash state whenever a durable checkpoint was persisted (and `m.init` before any commit).
-/
theorem crashLift_crash_then_restore_eq {I O W : Type}
    (m : Machine I O) (codec : VerifiedCodec m.State W) (validate : m.State → Bool)
    (s : m.State) :
    let cs : CrashState m.State W := { status := .ready, ram := s, durable := some (codec.encode s) }
    let csCrashed := ((crashLift m codec validate).step cs .crash).1
    let csRestored := ((crashLift m codec validate).step csCrashed .restoreFromLog).1
    csRestored = cs := by
  simp [crashLift, codec.roundtrip]

end Integration.Core
