import Anicut.Core.CrashMachine
import Anicut.Core.SchemaEvolution
import Anicut.Core.MachineEvolution

/-!
# Multi-Version Checkpoint Codec & Cold-Restart Upgrades (`Anicut/Core/VersionedCodec.lean`)

Extends `Anicut/Core/CrashMachine.lean` (`VerifiedCodec`) to handle durable checkpoints written
by historical application versions `v ∈ [minVer .. curVer]`.

Key Properties:
1. **`VersionedCodec.encodeCurrent`**: tags persisted checkpoints with `curVer`.
2. **`VersionedCodec.decodeAny`**: dispatches by `blob.schemaVer`, decodes with the historical
   version's `VerifiedCodec`, and deterministically migrates up to `Schema curVer`.
3. **`VersionedCodec.toVerifiedCodec`**: induces a standard `VerifiedCodec (Schema curVer) (VersionedBlob W)`
   that plugs directly into `CrashMachine.crashLift` with zero changes to `CrashMachine.lean`.
4. **`crashLift_cold_upgrade_succeeds`**: proves that cold-restarting a `v_cur` binary from any
   valid durable checkpoint written by `v_old ∈ [minVer .. curVer]` recovers deterministically
   into `migrate sOld` and preserves the new version's invariant `P_cur`!

Zero `sorry`, standard Lean axioms only.
-/

namespace Anicut.Core

/-- Version-tagged persisted checkpoint envelope wrapping a raw wire payload `W`. -/
structure VersionedBlob (W : Type) where
  schemaVer : Nat
  payload   : W
  deriving Repr, DecidableEq

/--
Multi-version durable checkpoint codec over an active support window `[minVer .. curVer]`.
Pairs a lossless `VerifiedCodec (Schema v) W` for each supported historical version `v`
with a deterministic migration function `Schema v → Schema curVer`.
-/
structure VersionedCodec (Schema : Nat → Type) (minVer curVer : Nat) (W : Type) where
  hRange       : minVer ≤ curVer
  codecAt      : (v : Nat) → minVer ≤ v → v ≤ curVer → VerifiedCodec (Schema v) W
  migrate      : (v : Nat) → minVer ≤ v → v ≤ curVer → Schema v → Schema curVer
  migrate_self : ∀ x : Schema curVer, migrate curVer hRange (Nat.le_refl curVer) x = x

namespace VersionedCodec

/-- Build a `VersionedCodec` directly from a `SchemaRegistry` and per-version `VerifiedCodec`s. -/
def ofRegistry {Schema : Nat → Type} {minVer curVer : Nat} {W : Type}
    (reg : SchemaRegistry Schema minVer curVer)
    (codecAt : (v : Nat) → minVer ≤ v → v ≤ curVer → VerifiedCodec (Schema v) W) :
    VersionedCodec Schema minVer curVer W where
  hRange       := reg.hRange
  codecAt      := codecAt
  migrate      := fun v hlo hhi x => reg.migrateToCurrent v hlo hhi x
  migrate_self := fun x => reg.migrateToCurrent_self x

/-- Encode a current-version state as a `VersionedBlob` tagged with `curVer`. -/
def encodeCurrent {Schema : Nat → Type} {minVer curVer : Nat} {W : Type}
    (vc : VersionedCodec Schema minVer curVer W) (d : Schema curVer) : VersionedBlob W :=
  { schemaVer := curVer
    payload   := (vc.codecAt curVer vc.hRange (Nat.le_refl curVer)).encode d }

/-- Decode a checkpoint from any supported historical version `v ∈ [minVer .. curVer]` and migrate to `curVer`. -/
def decodeAny {Schema : Nat → Type} {minVer curVer : Nat} {W : Type}
    (vc : VersionedCodec Schema minVer curVer W) (blob : VersionedBlob W) :
    Option (Schema curVer) :=
  if h : minVer ≤ blob.schemaVer ∧ blob.schemaVer ≤ curVer then
    ((vc.codecAt blob.schemaVer h.1 h.2).decode blob.payload).map
      (vc.migrate blob.schemaVer h.1 h.2)
  else
    none

/-- **Current-Version Roundtrip:** Encoding and decoding a `curVer` state recovers it identically. -/
theorem roundtrip_current {Schema : Nat → Type} {minVer curVer : Nat} {W : Type}
    (vc : VersionedCodec Schema minVer curVer W) (d : Schema curVer) :
    vc.decodeAny (vc.encodeCurrent d) = some d := by
  unfold decodeAny encodeCurrent
  have h : minVer ≤ curVer ∧ curVer ≤ curVer := ⟨vc.hRange, Nat.le_refl curVer⟩
  simp [h, (vc.codecAt curVer vc.hRange (Nat.le_refl curVer)).roundtrip, vc.migrate_self]

/-- **Historical Checkpoint Upgrade:** Every supported `v ∈ [minVer .. curVer]` decodes deterministically to its migrated value. -/
theorem decodes_historical {Schema : Nat → Type} {minVer curVer : Nat} {W : Type}
    (vc : VersionedCodec Schema minVer curVer W)
    (v : Nat) (hlo : minVer ≤ v) (hhi : v ≤ curVer) (old : Schema v) :
    vc.decodeAny ⟨v, (vc.codecAt v hlo hhi).encode old⟩ = some (vc.migrate v hlo hhi old) := by
  unfold decodeAny
  have h : minVer ≤ v ∧ v ≤ curVer := ⟨hlo, hhi⟩
  simp [h, (vc.codecAt v hlo hhi).roundtrip]

/-- **Unsupported Version Rejection:** Blobs outside `[minVer .. curVer]` are safely rejected with `none`. -/
theorem rejects_unsupported_ver {Schema : Nat → Type} {minVer curVer : Nat} {W : Type}
    (vc : VersionedCodec Schema minVer curVer W) (blob : VersionedBlob W)
    (hOut : blob.schemaVer < minVer ∨ curVer < blob.schemaVer) :
    vc.decodeAny blob = none := by
  unfold decodeAny
  have hNot : ¬ (minVer ≤ blob.schemaVer ∧ blob.schemaVer ≤ curVer) := by omega
  simp [hNot]

/-- Lift any `VersionedCodec` into a standard `VerifiedCodec` compatible with `CrashMachine.crashLift`. -/
def toVerifiedCodec {Schema : Nat → Type} {minVer curVer : Nat} {W : Type}
    (vc : VersionedCodec Schema minVer curVer W) :
    VerifiedCodec (Schema curVer) (VersionedBlob W) where
  encode    := vc.encodeCurrent
  decode    := vc.decodeAny
  roundtrip := vc.roundtrip_current

/--
**Cold-Restart Binary Upgrade Theorem:**
Restarting a `v_cur` `crashLift` machine from an external durable checkpoint written by an
older version `vOld ∈ [minVer .. curVer]` deterministically restores `vc.migrate vOld ... sOld`,
emits `[.restored true]`, and satisfies `P_cur` whenever `sOld` satisfied `P_old` and the
upgrade preserves invariants (`hPres`) and passes the runtime validator (`hValComplete`).
-/
theorem crashLift_cold_upgrade_succeeds
    {I O W : Type} {Schema : Nat → Type} {minVer curVer : Nat}
    (mCur : Machine I O) (hState : mCur.State = Schema curVer)
    (vc : VersionedCodec Schema minVer curVer W)
    (validate : Schema curVer → Bool)
    {P_old : ∀ v, minVer ≤ v → v ≤ curVer → Schema v → Prop}
    {P_cur : Schema curVer → Prop}
    (hPres : ∀ v hlo hhi s, P_old v hlo hhi s → P_cur (vc.migrate v hlo hhi s))
    (hValComplete : ∀ s, P_cur s → validate s = true)
    (cs : CrashState (Schema curVer) (VersionedBlob W))
    (vOld : Nat) (hlo : minVer ≤ vOld) (hhi : vOld ≤ curVer)
    (sOld : Schema vOld) (hOldValid : P_old vOld hlo hhi sOld) :
    let mCompat : Machine I O := {
      State := Schema curVer
      init  := hState ▸ mCur.init
      step  := fun s i =>
        let (s', os) := mCur.step (hState.symm ▸ s) i
        (hState ▸ s', os)
    }
    let blob : VersionedBlob W := ⟨vOld, (vc.codecAt vOld hlo hhi).encode sOld⟩
    let (cs', outs) := (crashLift mCompat vc.toVerifiedCodec validate).step cs (.restoreBlob blob)
    cs'.status = .ready ∧
    cs'.ram = vc.migrate vOld hlo hhi sOld ∧
    P_cur cs'.ram ∧
    outs = [.restored true] := by
  dsimp only [crashLift, VersionedCodec.toVerifiedCodec]
  have hDec := vc.decodes_historical vOld hlo hhi sOld
  have hPcur : P_cur (vc.migrate vOld hlo hhi sOld) := hPres vOld hlo hhi sOld hOldValid
  have hVal : validate (vc.migrate vOld hlo hhi sOld) = true := hValComplete _ hPcur
  simp [hDec, hVal, hPcur]

end VersionedCodec

end Anicut.Core
