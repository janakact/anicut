# Roadmap, Naming Candidates & Showcase Projects

Internal planning notes for publishing this library on Lean's **Reservoir** package index and building a flagship real-world open-source showcase with it.

---

## 1. License & Reservoir Publication Checklist

- **License:** `Apache-2.0` (matches Lean 4, Mathlib, and Batteries; includes an explicit patent grant; OSI-approved for Reservoir). If `runtime/` is later published to `crates.io`, consider dual-licensing `Apache-2.0 OR MIT` for standard Rust compatibility.
- **Already complete:**
  - Zero-dependency library root (`Integration.lean`), isolated from `Examples/`
  - `lakefile.toml` with `defaultTargets = ["Integration"]`, `description`, `keywords`, `license`, `homepage`, `reservoir = true`
  - Root `lake-manifest.json` and `lean-toolchain`
  - CI verifying `verify_specs.sh`, static builds, Rust tests, and `integration-site`
- **Remaining before public launch:**
  1. Finalize package/repository name and sync `lakefile.toml`, `lake-manifest.json`, and `docs/index.html`.
  2. Flip GitHub repository to **Public** (non-fork) and enable GitHub Pages (`main` / `/docs`).
  3. Create semver Git tag + GitHub Release (`v0.1.0`).
  4. Reach Reservoir's minimum inclusion bar (public non-fork GitHub repo, root `lake-manifest.json`, OSI license, ≥ 2 stars).
  5. *(Optional)* Add `verifiedGridArena` to `Examples/CheckSpecs.lean` (requires explicit human approval per `AGENTS.md`).

---

## 2. Package Name Candidates

Criteria: short, memorable, works as both a Lake package (`import <Name>`) and a Rust crate/CLI, avoids generic `Veri*` / `*AI` / `*Flow` naming.

### Routing, Conduits & Flow Control (EIP + guards)
- **`weir`** — low dam/channel structure that controls and conserves flow. Short, concrete, fits routing & conservation laws.
- **`sluice`** — gated channel for directing flow; evokes filters, routers, and guards.
- **`plumb`** — combines *plumbing* (integration pipelines) with *plumb-true* (mathematically verified alignment).
- **`conduit`** — classic systems term for typed message channels (check `crates.io` availability if publishing `runtime/`).

### Seals, Conservation & Contracts (`Spec.lean` + `Conserves`)
- **`tally`** — notched accounting stick split in two to verify zero-loss conservation and prevent double-spending. Strong fit for `Conserves` and double-entry proofs.
- **`insho`** *(印章)* — traditional ink seal stamped on verified scrolls; pairs with the visual `證` seal motif.
- **`mortise`** — precision joinery where components only fit when their geometry matches (analogous to `Spec.lean` contracts).
- **`latch`** — stateful hardware/concurrency term; evokes locked specs and state machines.

### Literal Ecosystem Names
- **`lean-eip`** — direct and searchable for Enterprise Integration Patterns in Lean 4.
- **`lean-machines`** — broader positioning covering protocols, games (Bend 2 parity), and stateful backends.

**Shortlist:** `tally`, `weir`, `plumb`.

---

## 3. Practical Open-Source Projects to Re-Implement With Proofs

Criteria for a first flagship showcase:
1. Widely recognized real-world software with painful, well-known bugs.
2. Maps naturally onto `Machine I O`, `Invariant`, `OutputPred`, `Conserves`, and our generic Rust TCP runtime.
3. Scoped tightly enough to finish cleanly, benchmark honestly, and run interactively in the browser.

### Option 1 (Top Pick): Verified Double-Entry Financial Ledger Core
- **Famous reference:** **TigerBeetle** / **Formance Ledger** / **Stripe Ledger**.
- **Why it fits:** Our `Conserves` abstraction *is* double-entry accounting conservation. TigerBeetle's core state machine (accounts, posted transfers, two-phase pending/post/void holds) is pure deterministic state-machine logic that runs at ~10–20 µs per step through our Rust FFI.
- **Core `Spec.lean` theorems:**
  - `global_conservation`: total money across all accounts is strictly invariant across every sequence of transfers, holds, posts, and voids.
  - `no_overdraft`: accounts marked `noOverdraft` never drop below zero, even under interleaved pending holds.
  - `idempotent_transfers`: replaying a `transferId` never double-debits or double-credits.
  - `pending_at_most_once`: every two-phase pending transfer is posted or voided at most once, and voiding restores the exact reserved balance.

### Option 2 (Best EIP / SaaS Infrastructure Pick): Verified Webhook Delivery & Outbox Engine
- **Famous reference:** **Svix** / **Convoy** / **Hookdeck**.
- **Why it fits:** Direct showcase of `Filter`, `Router`, `KeyedStore`, retry scheduling, and dead-letter channels — a real backend component every SaaS team needs.
- **Core `Spec.lean` theorems:**
  - `tenant_isolation`: Tenant A's event payload can never route to Tenant B's webhook endpoint.
  - `no_silent_drop`: every ingested event is accounted for across `{inFlight, delivered, deadLetter}` (`Conserves`).
  - `at_most_once_after_ack`: once an endpoint acknowledges an event, retries never re-deliver it.
  - `bounded_retries`: no event triggers more than `maxRetries + 1` delivery attempts.

### Option 3 (Fastest High-Impact Weekend Build): Verified Rate Limiter & Circuit Breaker Engine
- **Famous reference:** **Envoy Rate Limit Service** / **redis-cell** (GCRA / Token Bucket) + **Resilience4j** Circuit Breaker.
- **Why it fits:** Pure deterministic `Machine (Request ⊕ Tick) Decision` with clear mathematical bounds and instant appeal to backend engineers.
- **Core `Spec.lean` theorems:**
  - `strict_rate_bound`: over any `T` ticks, admitted requests never exceed `burst + rate * T`.
  - `circuit_open_blocks_upstream`: once failure threshold is crossed, zero requests reach upstream until cooldown elapses.
  - `tenant_bucket_isolation`: a traffic flood from Tenant A never reduces Tenant B's token budget.

### Option 4 (Phase 2 Systems Flagship): Verified Raft Consensus Core
- **Famous reference:** **etcd/raft** / **raft-rs** (pure state-machine consensus core with external I/O).
- **Why it fits:** High technical credibility in distributed systems, and naturally expressed as `Machine RaftEvent RaftAction`.
- **Core `Spec.lean` theorems:** `election_safety` (at most one leader per term), `log_matching`, `leader_append_only`.
- **Trade-off:** Significantly larger proof effort (multi-week project); better tackled after shipping Option 1 or Option 2.

---

## Recommended Starting Order

1. **Build Option 1 (Mini TigerBeetle Double-Entry Ledger)** *or* **Option 2 (Mini Svix Webhook Router)** as the flagship verified project — both showcase `Conserves`, stateful invariants, and real TCP execution at tens of thousands of ops/sec.
2. Add **Option 3 (Token-Bucket Rate Limiter + Circuit Breaker)** as a compact, easily digestible companion example.
3. Tackle **Option 4 (Raft core)** once `CrashMachine` (durable vs. volatile state across restarts) is formalized per `docs/architecture.md` §6.
