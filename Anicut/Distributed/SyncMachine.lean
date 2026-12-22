import Anicut.Core.Machine
import Anicut.Core.Properties

/-!
# Partitioned Client-Server Composition (`Anicut/Distributed/SyncMachine.lean`)

First-class formal combinator modeling **N offline-capable client machines + 1 authoritative
server machine** communicating over an adversarial network that can:
- Deliver messages out of order (`deliverC2S`, `deliverS2C`)
- Duplicate messages on retries (`duplicateC2S`)
- Drop packets during outages/partitions (`dropC2S`, `dropS2C`)
- Crash/restart individual client terminals (`clientCrash`)

Composes into a standard `Machine (NetEvent ClientId LocalCmd) ((ClientId × ClientOut) ⊕ ServerOut)`
so all existing `Anicut.Core` tools (`Invariant`, `OutputPred`, `Conserves`, `Bisim`) apply directly
to distributed offline-first traces.
-/

namespace Anicut.Distributed

open Anicut.Core

/-- Adversarial network and local execution events driving a distributed client-server system. -/
inductive NetEvent (ClientId LocalCmd : Type) where
  | localCmd     (cid : ClientId) (cmd : LocalCmd)
  | deliverC2S   (idx : Nat)
  | deliverS2C   (idx : Nat)
  | duplicateC2S (idx : Nat)
  | dropC2S      (idx : Nat)
  | dropS2C      (idx : Nat)
  | clientCrash  (cid : ClientId)
  deriving Repr, DecidableEq

/-- Specification of an offline-capable client machine paired with an authoritative server machine. -/
structure ClientServerSystem (ClientId LocalCmd ClientOut ServerOut SyncUp SyncDown : Type) where
  client    : Machine (LocalCmd ⊕ SyncDown) (ClientOut ⊕ SyncUp)
  server    : Machine (ClientId × SyncUp) (ServerOut ⊕ (ClientId × SyncDown))
  /-- Behavior when a client terminal experiences an unexpected crash/reboot (defaults to wiping to `client.init`
      or invoking durable local restore). -/
  onCrash   : client.State → client.State := fun _ => client.init

/-- Global state of all client terminals, the authoritative server, and in-flight network queues. -/
structure NetState (ClientId ClientState ServerState SyncUp SyncDown : Type) where
  clients  : ClientId → ClientState
  server   : ServerState
  c2sQueue : List (ClientId × SyncUp)
  s2cQueue : List (ClientId × SyncDown)

/--
Compose `sys : ClientServerSystem` into a single deterministic `Machine` driven by `NetEvent`s.
-/
def composeClientServer
    {ClientId LocalCmd ClientOut ServerOut SyncUp SyncDown : Type}
    [DecidableEq ClientId]
    (sys : ClientServerSystem ClientId LocalCmd ClientOut ServerOut SyncUp SyncDown) :
    Machine (NetEvent ClientId LocalCmd) ((ClientId × ClientOut) ⊕ ServerOut) where
  State := NetState ClientId sys.client.State sys.server.State SyncUp SyncDown
  init  := {
    clients  := fun _ => sys.client.init
    server   := sys.server.init
    c2sQueue := []
    s2cQueue := []
  }
  step := fun s ev =>
    match ev with
    | .localCmd cid cmd =>
      let (cs', rawOuts) := sys.client.step (s.clients cid) (.inl cmd)
      let (cOuts, syncUps) := partitionSum rawOuts
      let s' := {
        s with
        clients  := fun c => if c = cid then cs' else s.clients c
        c2sQueue := s.c2sQueue ++ syncUps.map (fun u => (cid, u))
      }
      (s', cOuts.map (fun o => .inl (cid, o)))

    | .deliverC2S idx =>
      match removeAt s.c2sQueue idx with
      | none => (s, [])
      | some ((cid, msg), remQ) =>
        let (ss', rawOuts) := sys.server.step s.server (cid, msg)
        let (sOuts, syncDowns) := partitionSum rawOuts
        let s' := {
          s with
          server   := ss'
          c2sQueue := remQ
          s2cQueue := s.s2cQueue ++ syncDowns
        }
        (s', sOuts.map Sum.inr)

    | .duplicateC2S idx =>
      match removeAt s.c2sQueue idx with
      | none => (s, [])
      | some ((cid, msg), _) =>
        -- Keep the original message queued AND deliver a duplicate copy to the server!
        let (ss', rawOuts) := sys.server.step s.server (cid, msg)
        let (sOuts, syncDowns) := partitionSum rawOuts
        let s' := {
          s with
          server   := ss'
          s2cQueue := s.s2cQueue ++ syncDowns
        }
        (s', sOuts.map Sum.inr)

    | .deliverS2C idx =>
      match removeAt s.s2cQueue idx with
      | none => (s, [])
      | some ((cid, msg), remQ) =>
        let (cs', rawOuts) := sys.client.step (s.clients cid) (.inr msg)
        let (cOuts, syncUps) := partitionSum rawOuts
        let s' := {
          s with
          clients  := fun c => if c = cid then cs' else s.clients c
          c2sQueue := s.c2sQueue ++ syncUps.map (fun u => (cid, u))
          s2cQueue := remQ
        }
        (s', cOuts.map (fun o => .inl (cid, o)))

    | .dropC2S idx =>
      match removeAt s.c2sQueue idx with
      | none => (s, [])
      | some (_, remQ) => ({ s with c2sQueue := remQ }, [])

    | .dropS2C idx =>
      match removeAt s.s2cQueue idx with
      | none => (s, [])
      | some (_, remQ) => ({ s with s2cQueue := remQ }, [])

    | .clientCrash cid =>
      ({ s with clients := fun c => if c = cid then sys.onCrash (s.clients cid) else s.clients c }, [])

/-! ### Reusable Distributed Theorems -/

/--
**Offline Availability Theorem:**
Any client `cid` executes `.localCmd cid cmd` with exact local semantics and outputs
regardless of network partitions, server state, or arbitrary prior packet drops.
-/
theorem offline_availability
    {ClientId LocalCmd ClientOut ServerOut SyncUp SyncDown : Type}
    [DecidableEq ClientId]
    (sys : ClientServerSystem ClientId LocalCmd ClientOut ServerOut SyncUp SyncDown)
    (s : NetState ClientId sys.client.State sys.server.State SyncUp SyncDown)
    (cid : ClientId) (cmd : LocalCmd) :
    let (s', outs) := (composeClientServer sys).step s (.localCmd cid cmd)
    let (cs', rawOuts) := sys.client.step (s.clients cid) (.inl cmd)
    s'.clients cid = cs' ∧
    s'.server = s.server ∧
    outs = (partitionSum rawOuts).1.map (fun o => .inl (cid, o)) := by
  simp [composeClientServer]

/--
**Server Invariant Lifting:**
Any inductive server invariant `Invariant sys.server P` holds across ALL distributed `NetEvent`s
(including local offline edits, packet drops, duplicate retries, and client crashes).
-/
theorem server_invariant_lift
    {ClientId LocalCmd ClientOut ServerOut SyncUp SyncDown : Type}
    [DecidableEq ClientId]
    {sys : ClientServerSystem ClientId LocalCmd ClientOut ServerOut SyncUp SyncDown}
    {P : sys.server.State → Prop}
    (hInv : Invariant sys.server P) :
    Invariant (composeClientServer sys) (fun s => P s.server) where
  init := hInv.init
  step := fun s ev hs => by
    cases ev with
    | localCmd cid cmd => exact hs
    | deliverC2S idx =>
      dsimp only [composeClientServer]
      cases hrem : removeAt s.c2sQueue idx with
      | none => exact hs
      | some p =>
        rcases p with ⟨⟨cid, msg⟩, remQ⟩
        exact hInv.step s.server (cid, msg) hs
    | duplicateC2S idx =>
      dsimp only [composeClientServer]
      cases hrem : removeAt s.c2sQueue idx with
      | none => exact hs
      | some p =>
        rcases p with ⟨⟨cid, msg⟩, _⟩
        exact hInv.step s.server (cid, msg) hs
    | deliverS2C idx =>
      dsimp only [composeClientServer]
      cases hrem : removeAt s.s2cQueue idx with
      | none => exact hs
      | some _ => exact hs
    | dropC2S idx =>
      dsimp only [composeClientServer]
      cases hrem : removeAt s.c2sQueue idx with
      | none => exact hs
      | some _ => exact hs
    | dropS2C idx =>
      dsimp only [composeClientServer]
      cases hrem : removeAt s.s2cQueue idx with
      | none => exact hs
      | some _ => exact hs
    | clientCrash cid => exact hs

/--
**Client Invariant Lifting:**
Any inductive client invariant preserved by `sys.onCrash` holds simultaneously for EVERY
client terminal across ALL distributed `NetEvent`s.
-/
theorem client_invariant_lift
    {ClientId LocalCmd ClientOut ServerOut SyncUp SyncDown : Type}
    [DecidableEq ClientId]
    {sys : ClientServerSystem ClientId LocalCmd ClientOut ServerOut SyncUp SyncDown}
    {P : sys.client.State → Prop}
    (hInv : Invariant sys.client P)
    (hCrash : ∀ cs, P cs → P (sys.onCrash cs)) :
    Invariant (composeClientServer sys) (fun s => ∀ cid, P (s.clients cid)) where
  init := fun _ => hInv.init
  step := fun s ev hs cid => by
    cases ev with
    | localCmd c cmd =>
      dsimp only [composeClientServer]
      by_cases hEq : cid = c
      · subst hEq; simp only [↓reduceIte]; exact hInv.step (s.clients cid) (.inl cmd) (hs cid)
      · simp only [hEq, ↓reduceIte]; exact hs cid
    | deliverC2S idx =>
      dsimp only [composeClientServer]
      cases removeAt s.c2sQueue idx with
      | none => exact hs cid
      | some _ => exact hs cid
    | duplicateC2S idx =>
      dsimp only [composeClientServer]
      cases removeAt s.c2sQueue idx with
      | none => exact hs cid
      | some _ => exact hs cid
    | deliverS2C idx =>
      dsimp only [composeClientServer]
      cases hrem : removeAt s.s2cQueue idx with
      | none => exact hs cid
      | some p =>
        rcases p with ⟨⟨c, msg⟩, _⟩
        by_cases hEq : cid = c
        · subst hEq; simp only [↓reduceIte]; exact hInv.step (s.clients cid) (.inr msg) (hs cid)
        · simp only [hEq, ↓reduceIte]; exact hs cid
    | dropC2S idx =>
      dsimp only [composeClientServer]
      cases removeAt s.c2sQueue idx with
      | none => exact hs cid
      | some _ => exact hs cid
    | dropS2C idx =>
      dsimp only [composeClientServer]
      cases removeAt s.s2cQueue idx with
      | none => exact hs cid
      | some _ => exact hs cid
    | clientCrash c =>
      dsimp only [composeClientServer]
      by_cases hEq : cid = c
      · subst hEq; simp only [↓reduceIte]; exact hCrash (s.clients cid) (hs cid)
      · simp only [hEq, ↓reduceIte]; exact hs cid

/--
**Cross-Partition Signed Accounting Conservation:**
Given a signed invariant `TotalWeight s = initialTotal` (e.g., `serverStock + Σ unackedOutboxes`)
preserved by each local step, delivery, duplicate, drop, and crash, the exact conservation equation
holds at every step of ANY finite distributed trace.
-/
theorem cross_partition_conservation
    {ClientId LocalCmd ClientOut ServerOut SyncUp SyncDown : Type}
    [DecidableEq ClientId]
    {sys : ClientServerSystem ClientId LocalCmd ClientOut ServerOut SyncUp SyncDown}
    (μ : NetState ClientId sys.client.State sys.server.State SyncUp SyncDown → Int)
    (hStep : ∀ s ev, μ ((composeClientServer sys).step s ev).1 = μ s) :
    ∀ (events : List (NetEvent ClientId LocalCmd)),
      μ ((composeClientServer sys).trace events).1 = μ (composeClientServer sys).init := by
  have hInv : Invariant (composeClientServer sys) (fun s => μ s = μ (composeClientServer sys).init) := {
    init := rfl
    step := fun s ev hs => by rw [hStep s ev, hs]
  }
  intro events
  exact hInv.runList hInv.init events

/--
**Eventual Convergence Predicate:**
When network queues have drained (`c2sQueue = []`, `s2cQueue = []`) and a client's unacked
outbox is empty, if the system maintains a `QuiescentSynced` invariant linking every synced client
to the server's projection, then every drained client agrees identically with the server.
-/
def Quiescent {ClientId CS SS U D : Type} (s : NetState ClientId CS SS U D) : Prop :=
  s.c2sQueue = [] ∧ s.s2cQueue = []

theorem eventual_convergence
    {ClientId LocalCmd ClientOut ServerOut SyncUp SyncDown View : Type}
    [DecidableEq ClientId]
    {sys : ClientServerSystem ClientId LocalCmd ClientOut ServerOut SyncUp SyncDown}
    (projClient : sys.client.State → View)
    (projServer : sys.server.State → View)
    (outboxEmpty : sys.client.State → Prop)
    (hSyncInv : Invariant (composeClientServer sys)
      (fun s => Quiescent s → ∀ cid, outboxEmpty (s.clients cid) →
        projClient (s.clients cid) = projServer s.server))
    (events : List (NetEvent ClientId LocalCmd))
    (hQ : Quiescent ((composeClientServer sys).trace events).1) :
    ∀ cid, outboxEmpty (((composeClientServer sys).trace events).1.clients cid) →
      projClient (((composeClientServer sys).trace events).1.clients cid) =
        projServer ((composeClientServer sys).trace events).1.server := by
  exact hSyncInv.runList hSyncInv.init events hQ

end Anicut.Distributed
