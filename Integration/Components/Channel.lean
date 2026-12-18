import Integration.Core.Machine
import Integration.Core.Properties

/-!
# Explicit Message Channels (EIP Class 5)

Models asynchronous communication explicitly as stateful `Machine` components:
- `fifoChannel M`: Point-to-Point FIFO queue channel.
- `reorderingChannel M`: Asynchronous channel allowing arbitrary indexed message delivery.

Both are proved to satisfy **strict information conservation** for every weight function `μ : M → Nat`.
-/

namespace Integration.Components

open Integration.Core

/-- Input commands for a FIFO Point-to-Point Channel. -/
inductive ChannelInput (M : Type) where
  | enqueue (msg : M)
  | deliver
  deriving DecidableEq, Repr

/-- Input commands for an asynchronous reordering channel (deliver message at `idx`). -/
inductive BagChannelInput (M : Type) where
  | enqueue (msg : M)
  | deliverAt (idx : Nat)
  deriving DecidableEq, Repr

/-- Point-to-Point FIFO Message Channel. -/
def fifoChannel (M : Type) : Machine (ChannelInput M) M where
  State := List M
  init := []
  step q cmd :=
    match cmd with
    | .enqueue m => (q ++ [m], [])
    | .deliver =>
      match q with
      | [] => ([], [])
      | m :: rest => (rest, [m])

/-- Asynchronous channel supporting arbitrary indexed delivery order. -/
def reorderingChannel (M : Type) : Machine (BagChannelInput M) M where
  State := List M
  init := []
  step buf cmd :=
    match cmd with
    | .enqueue m => (buf ++ [m], [])
    | .deliverAt idx =>
      match removeAt buf idx with
      | none => (buf, [])
      | some (m, rest) => (rest, [m])

/-- Input weight for `ChannelInput`: enqueued messages contribute `μ m`, `deliver` contributes `0`. -/
def channelInputWeight {M : Type} (μ : M → Nat) : ChannelInput M → Nat
  | .enqueue m => μ m
  | .deliver => 0

/-- Input weight for `BagChannelInput`: enqueued messages contribute `μ m`, `deliverAt` contributes `0`. -/
def bagChannelInputWeight {M : Type} (μ : M → Nat) : BagChannelInput M → Nat
  | .enqueue m => μ m
  | .deliverAt _ => 0

/-- The FIFO Message Channel never loses or fabricates information under any measure `μ`. -/
theorem fifoChannel_conserves {M : Type} (μ : M → Nat) :
    Conserves (fifoChannel M) (channelInputWeight μ) (listWeight μ) μ where
  step_conserves q cmd := by
    cases cmd with
    | enqueue m =>
      have hw : listWeight μ (List.append q [m]) = listWeight μ q + listWeight μ [m] :=
        listWeight_append μ q [m]
      change listWeight μ q + μ m = listWeight μ (List.append q [m]) + listWeight μ []
      rw [hw]
      simp [listWeight]
    | deliver =>
      cases q with
      | nil => rfl
      | cons m rest =>
        change listWeight μ (m :: rest) + 0 = listWeight μ rest + listWeight μ [m]
        simp only [listWeight_cons, listWeight_nil]
        omega

/-- The asynchronous reordering channel conserves information under every delivery order. -/
theorem reorderingChannel_conserves {M : Type} (μ : M → Nat) :
    Conserves (reorderingChannel M) (bagChannelInputWeight μ) (listWeight μ) μ where
  step_conserves buf cmd := by
    cases cmd with
    | enqueue m =>
      have hw : listWeight μ (List.append buf [m]) = listWeight μ buf + listWeight μ [m] :=
        listWeight_append μ buf [m]
      change listWeight μ buf + μ m = listWeight μ (List.append buf [m]) + listWeight μ []
      rw [hw]
      simp [listWeight]
    | deliverAt idx =>
      dsimp only [reorderingChannel, bagChannelInputWeight]
      cases hrem : removeAt buf idx with
      | none =>
        simp
      | some p =>
        rcases p with ⟨m, rest⟩
        have hw := listWeight_removeAt μ buf idx m rest hrem
        simp only [listWeight_cons, listWeight_nil]
        omega

end Integration.Components
