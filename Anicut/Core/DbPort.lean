import Anicut.Core.Machine
import Anicut.Core.Properties

/-!
# Assume-Guarantee External Database Port (`Anicut/Core/DbPort.lean`)

Minimal Tier-2 (`DbQuery → DbResult`) abstraction allowing stateful Lean 4
machines to push storage and indexed read queries into an external trusted
database (e.g. PostgreSQL over Kafka) while keeping formal proofs over **both
writes and read queries**.

Design:
1. `DbQuery K V Q` / `DbResult K V`: typed wire protocol supporting single-key
   reads (`get`), two-key reads (`getPair`), atomic multi-write transactions
   (`tx`), and typed read-query pushdown (`query q`).
2. `TrustedDb K V Q evalQuery`: formal assume-guarantee contract stating what
   the external PostgreSQL service guarantees (read-your-writes, atomic `tx`,
   and faithful query pushdown matching `evalQuery`).
3. `connectDb`: composes an application machine
   `Machine (AppIn ⊕ DbResult K V) (AppOut ⊕ DbQuery K V Q)` with ANY
   `pg : TrustedDb K V Q evalQuery` for end-to-end proofs. At runtime in Rust,
   only the application machine is compiled; PostgreSQL + Kafka fulfills the
   `dbQuery` / `dbResult` ports externally.
-/

namespace Anicut.Core

/-- Atomic write operation executed inside a PostgreSQL `BEGIN ... COMMIT` transaction. -/
inductive DbOp (K V : Type) where
  | put (key : K) (val : V)
  deriving Repr, DecidableEq

/-- Typed database requests emitted by a Lean application machine on its `dbQuery` port. -/
inductive DbQuery (K V Q : Type) where
  | get     (key : K)
  | getPair (k1 k2 : K)
  | tx      (ops : List (DbOp K V))
  | query   (q : Q)
  deriving Repr, DecidableEq

/-- Typed responses returned by the external PostgreSQL client on the `dbResult` ingress. -/
inductive DbResult (K V : Type) where
  | found     (val : Option V)
  | foundPair (v1 v2 : Option V)
  | committed (ok : Bool)
  | rows      (entries : List (K × V))
  deriving Repr, DecidableEq

/-- Pure functional semantics of applying a list of atomic write ops to a DB key-value map. -/
def applyDbOps {K V : Type} [DecidableEq K] (m : K → Option V) : List (DbOp K V) → (K → Option V)
  | [] => m
  | .put k v :: rest => applyDbOps (fun k' => if k' = k then some v else m k') rest

/--
Formal Assume-Guarantee contract for a trusted external database (e.g. PostgreSQL).

All application theorems quantify universally over `∀ (pg : TrustedDb K V Q evalQuery)` so
they hold for ANY database engine honoring:
- `get_spec` / `getPair_spec`: read-your-writes consistency
- `tx_spec`: atomic all-or-nothing batch commits
- `query_spec`: faithful predicate pushdown (`SELECT * FROM ... WHERE <q>`)
-/
structure TrustedDb (K V Q : Type) [DecidableEq K] (evalQuery : Q → K → V → Bool) where
  db    : Machine (DbQuery K V Q) (DbResult K V)
  model : db.State → (K → Option V)

  /-- Single-key read returns the exact value stored in `model`. -/
  get_spec : ∀ s k,
    db.step s (.get k) = (s, [.found (model s k)])

  /-- Pair read returns both keys' values in one round-trip without mutating DB state. -/
  getPair_spec : ∀ s k1 k2,
    db.step s (.getPair k1 k2) = (s, [.foundPair (model s k1) (model s k2)])

  /-- Atomic transaction commits all ops together and updates `model` via `applyDbOps`. -/
  tx_spec : ∀ s ops,
    ∃ s', db.step s (.tx ops) = (s', [.committed true]) ∧
          model s' = applyDbOps (model s) ops

  /-- Read-query pushdown returns all and only rows matching `evalQuery q` without mutating state. -/
  query_spec : ∀ s q,
    ∃ rs, db.step s (.query q) = (s, [.rows rs]) ∧
          (∀ kv, kv ∈ rs ↔ model s kv.1 = some kv.2 ∧ evalQuery q kv.1 kv.2 = true)

/-- Resolve up to `fuel` synchronous DB request/reply hops between `app` and `pg.db`. -/
def resolveDb {AppIn AppOut K V Q : Type} [DecidableEq K] {evalQ : Q → K → V → Bool}
    (app : Machine (AppIn ⊕ DbResult K V) (AppOut ⊕ DbQuery K V Q))
    (pg  : TrustedDb K V Q evalQ) :
    Nat → app.State → pg.db.State → List (DbQuery K V Q) →
    app.State × pg.db.State × List AppOut
  | 0, sa, sd, _ => (sa, sd, [])
  | _ + 1, sa, sd, [] => (sa, sd, [])
  | fuel + 1, sa, sd, q :: qs =>
    let (sd1, resps) := pg.db.step sd q
    let (sa1, outs1) := app.runList sa (resps.map Sum.inr)
    let (appOuts1, moreQs) := partitionSum outs1
    let (sa2, sd2, appOuts2) := resolveDb app pg fuel sa1 sd1 (qs ++ moreQs)
    (sa2, sd2, appOuts1 ++ appOuts2)

/--
Compose an application machine `app` with ANY trusted external database `pg : TrustedDb`.
Used in Lean proofs to verify end-to-end write and read-query properties universally over `pg`.
-/
def connectDb {AppIn AppOut K V Q : Type} [DecidableEq K] {evalQ : Q → K → V → Bool}
    (maxHops : Nat)
    (app : Machine (AppIn ⊕ DbResult K V) (AppOut ⊕ DbQuery K V Q))
    (pg  : TrustedDb K V Q evalQ) :
    Machine AppIn AppOut where
  State := app.State × pg.db.State
  init  := (app.init, pg.db.init)
  step  := fun (sa, sd) input =>
    let (sa1, outs0) := app.step sa (Sum.inl input)
    let (appOuts0, queries0) := partitionSum outs0
    let (sa2, sd2, appOuts1) := resolveDb app pg maxHops sa1 sd queries0
    ((sa2, sd2), appOuts0 ++ appOuts1)

/-! ### Reusable Finite-Sum Accounting Helpers Over `K → Option Nat` -/

/-- Sum of `Nat` balances over a finite list of tracked account keys in an external DB model. -/
def dbSumOver {K : Type} (m : K → Option Nat) : List K → Nat
  | [] => 0
  | k :: ks => (m k).getD 0 + dbSumOver m ks

theorem dbSumOver_congr {K : Type} (m1 m2 : K → Option Nat) (ks : List K)
    (h : ∀ k ∈ ks, m1 k = m2 k) :
    dbSumOver m1 ks = dbSumOver m2 ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [dbSumOver]
    rw [h k List.mem_cons_self]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem dbSumOver_update {K : Type} [DecidableEq K]
    (m : K → Option Nat) (ks : List K) (k : K) (oldVal newVal : Nat)
    (hnd : ks.Nodup) (hmem : k ∈ ks) (hcur : m k = some oldVal) :
    dbSumOver (fun x => if x = k then some newVal else m x) ks + oldVal =
      dbSumOver m ks + newVal := by
  induction ks with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.nodup_cons] at hnd
    rcases hnd with ⟨hdNotIn, hndTl⟩
    simp only [dbSumOver]
    by_cases hEq : hd = k
    · subst hEq
      have hRest : dbSumOver (fun x => if x = hd then some newVal else m x) tl = dbSumOver m tl := by
        apply dbSumOver_congr
        intro x hx
        have hne : x ≠ hd := fun heq => hdNotIn (heq ▸ hx)
        simp [hne]
      rw [hRest, hcur]
      simp only [↓reduceIte, Option.getD_some]
      omega
    · have hmemTl : k ∈ tl := by
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact absurd rfl hEq
        · exact ht
      have ih' := ih hndTl hmemTl
      simp only [hEq, ↓reduceIte]
      omega

/-- Core double-entry conservation lemma for ANY two-account atomic `DbOp.put` transaction! -/
theorem dbSumOver_transfer {K : Type} [DecidableEq K]
    (m : K → Option Nat) (ks : List K) (k1 k2 : K) (b1 b2 amt : Nat)
    (hnd : ks.Nodup) (hk1 : k1 ∈ ks) (hk2 : k2 ∈ ks) (hne : k1 ≠ k2)
    (hb1 : m k1 = some b1) (hb2 : m k2 = some b2) (hle : amt ≤ b1) :
    dbSumOver (applyDbOps m [.put k1 (b1 - amt), .put k2 (b2 + amt)]) ks =
      dbSumOver m ks := by
  simp only [applyDbOps]
  let m1 : K → Option Nat := fun x => if x = k1 then some (b1 - amt) else m x
  have hm1_k2 : m1 k2 = some b2 := by
    simp [m1, Ne.symm hne, hb2]
  have hStep1 := dbSumOver_update m ks k1 b1 (b1 - amt) hnd hk1 hb1
  change dbSumOver m1 ks + b1 = dbSumOver m ks + (b1 - amt) at hStep1
  have hStep2 := dbSumOver_update m1 ks k2 b2 (b2 + amt) hnd hk2 hm1_k2
  change dbSumOver (fun x => if x = k2 then some (b2 + amt) else m1 x) ks = dbSumOver m ks
  omega

/-! ### Reusable Signed Finite-Sum Accounting Helpers Over `K → Option Int` -/

/-- Sum of signed `Int` values (e.g., inventory with oversell variance or credit/debit balances). -/
def dbIntSumOver {K : Type} (m : K → Option Int) : List K → Int
  | [] => 0
  | k :: ks => (m k).getD 0 + dbIntSumOver m ks

theorem dbIntSumOver_congr {K : Type} (m1 m2 : K → Option Int) (ks : List K)
    (h : ∀ k ∈ ks, m1 k = m2 k) :
    dbIntSumOver m1 ks = dbIntSumOver m2 ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [dbIntSumOver]
    rw [h k List.mem_cons_self]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem dbIntSumOver_update {K : Type} [DecidableEq K]
    (m : K → Option Int) (ks : List K) (k : K) (oldVal newVal : Int)
    (hnd : ks.Nodup) (hmem : k ∈ ks) (hcur : m k = some oldVal) :
    dbIntSumOver (fun x => if x = k then some newVal else m x) ks + oldVal =
      dbIntSumOver m ks + newVal := by
  induction ks with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.nodup_cons] at hnd
    rcases hnd with ⟨hdNotIn, hndTl⟩
    simp only [dbIntSumOver]
    by_cases hEq : hd = k
    · subst hEq
      have hRest : dbIntSumOver (fun x => if x = hd then some newVal else m x) tl =
          dbIntSumOver m tl := by
        apply dbIntSumOver_congr
        intro x hx
        have hne : x ≠ hd := fun heq => hdNotIn (heq ▸ hx)
        simp [hne]
      rw [hRest, hcur]
      simp only [↓reduceIte, Option.getD_some]
      omega
    · have hmemTl : k ∈ tl := by
        rcases List.mem_cons.mp hmem with rfl | ht
        · exact absurd rfl hEq
        · exact ht
      have ih' := ih hndTl hmemTl
      simp only [hEq, ↓reduceIte]
      omega

/-- Signed double-entry conservation lemma for ANY two-key `Int` transfer (allows negative balances/oversells). -/
theorem dbIntSumOver_transfer {K : Type} [DecidableEq K]
    (m : K → Option Int) (ks : List K) (k1 k2 : K) (b1 b2 delta : Int)
    (hnd : ks.Nodup) (hk1 : k1 ∈ ks) (hk2 : k2 ∈ ks) (hne : k1 ≠ k2)
    (hb1 : m k1 = some b1) (hb2 : m k2 = some b2) :
    dbIntSumOver (applyDbOps m [.put k1 (b1 - delta), .put k2 (b2 + delta)]) ks =
      dbIntSumOver m ks := by
  simp only [applyDbOps]
  let m1 : K → Option Int := fun x => if x = k1 then some (b1 - delta) else m x
  have hm1_k2 : m1 k2 = some b2 := by
    simp [m1, Ne.symm hne, hb2]
  have hStep1 := dbIntSumOver_update m ks k1 b1 (b1 - delta) hnd hk1 hb1
  change dbIntSumOver m1 ks + b1 = dbIntSumOver m ks + (b1 - delta) at hStep1
  have hStep2 := dbIntSumOver_update m1 ks k2 b2 (b2 + delta) hnd hk2 hm1_k2
  change dbIntSumOver (fun x => if x = k2 then some (b2 + delta) else m1 x) ks = dbIntSumOver m ks
  omega

end Anicut.Core
