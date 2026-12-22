# Implementation Plan: Distributed Offline-First Client-Server Support (`v0.2.0`)

**Source RFC:** `/mnt/data1/projects/shop-pos/anicut-feature-request.md`  
**Target Repository:** `anicut` (`v0.1.0` -> `v0.2.0`)  
**Status:** Implemented (Phases 1-4 verified)  

---

## 1. Architectural Goal

Extend `anicut` from **single-node** verified stateful backends to **distributed, offline-first client-server systems** (such as multi-terminal retail POS + digital ledger apps across Web, iOS, Android, and Cloud) without breaking any existing `v0.1.0` frozen specs or examples.

```mermaid
flowchart LR
  subgraph Clients["Offline-First Clients (Web / Mobile)"]
    UI["Local UI + IndexedDB / SQLite Outbox"]
    Kernel["Generated Pure Kernel (TsEmit / KernelIR)"]
    UI --> Kernel
  end

  subgraph Network["Unreliable Network (SyncMachine Formal Model)"]
    Net["Partition / Drop / Duplicate / Reorder"]
  end

  subgraph Server["Authoritative Anicut Server (Lean 4 + Rust)"]
    Pool["TenantActorPool (HTTP/SSE + TCP/Kafka)"]
    Recv["IdempotentCausalReceiver"]
    Core["Verified Server Machine + Reconcile"]
    DB["DbPort v2 (CAS, Batch, Cursors)"]
    Pool --> Recv --> Core --> DB
  end

  Clients <--> Network <--> Server
  DB <--> PG[("PostgreSQL")]
```

### Core Design Principles
1. **Zero breaking changes to `v0.1.0`:** All six existing frozen `Examples/*/Spec.lean` contracts, `Anicut/Core/DbPort.lean` (`TrustedDb`), and the 8-symbol C ABI continue to compile and pass `./scripts/verify_specs.sh` unchanged.
2. **Everything stays a `Machine`:** Distributed client-server topologies (`SyncMachine`), idempotent causal receivers (`IdempotentReceiver`), and versioned database contracts (`DbPortV2`) all reduce to standard `Anicut.Core.Machine I O`, so `Invariant`, `OutputPred`, `Conserves`, and `Bisim` apply directly.
3. **Single source of truth for client + server math:** Pure business rules (cart totals, tax, discounts, rounding, rebase, role checks) are authored once in Lean 4, proved in Lean, compiled into the Rust server via C FFI, and emitted to clients via a typed `KernelIR` backend with automated differential conformance tests.

---

## 2. Phase-by-Phase Implementation Plan

### Phase 1: Extended Storage Contracts & Nested Wire Schemas (FR-5 + FR-6)

**Goal:** Enable multi-item batch reads, optimistic concurrency (CAS), incremental pull-sync cursors, signed `Int` accounting, and nested JSON payloads while keeping `Examples/DbBackedLedger` 100% unchanged.

#### 1A. `DbPort` v2 (`Anicut/Core/DbPort.lean` + `Anicut/Core/DbPortV2.lean`)
- **Additive helpers in `Anicut/Core/DbPort.lean`:**
  - Add signed finite-sum accounting over `K -> Option Int`:
    - `dbIntSumOver : (K -> Option Int) -> List K -> Int`
    - `dbIntSumOver_congr`, `dbIntSumOver_update`, `dbIntSumOver_transfer`
    - `dbIntSumOver_delta_batch` (conservation across multi-item signed stock/ledger batches, supporting negative-stock oversell variance).
- **New versioned storage module `Anicut/Core/DbPortV2.lean`:**
  - Leave `DbQuery`, `DbResult`, and `TrustedDb` in `DbPort.lean` untouched so `Examples/DbBackedLedger/Spec.lean` requires zero edits.
  - Define versioned operations and queries:
    - `SyncDbOp K V`: `put (k : K) (v : V)` | `putIfVersion (k : K) (expectedVer : Nat) (v : V)`
    - `SyncDbQuery K V Q`: `get`, `getMany (keys : List K)`, `tx (ops : List (SyncDbOp K V))`, `query (q : Q)`, `querySince (cursor : Nat)`
    - `SyncDbResult K V`: `found (Option (V × Nat))`, `foundMany (List (K × Option (V × Nat)))`, `committed (ok : Bool) (nextCursor : Nat)`, `rows (List (K × V))`, `deltas (nextCursor : Nat) (entries : List (K × V × Nat))`
  - Define `TrustedSyncDb K V Q evalQuery` with:
    - `model : db.State -> (K -> Option (V × Nat))` (value + monotonic row version)
    - `cursor : db.State -> Nat` (monotonic change-log sequence)
    - `getMany_spec`: exact read-your-writes across an arbitrary key list in one hop
    - `tx_cas_spec`: all-or-nothing atomic commit succeeding iff every `putIfVersion` matches current version, incrementing versions and advancing `cursor`; failing leaves `model` and `cursor` unchanged
    - `querySince_spec`: returns every key mutated after `sinceCursor` without modifying state
  - Define `connectSyncDb (maxHops : Nat)` composing any application machine with `pg : TrustedSyncDb`.

#### 1B. Nested Schemas & Dual Sync Metadata (`Anicut/Compile/Manifest.lean`)
- **Extend `FieldType` cleanly for Lean 4 structural termination:**
  - Use a mutually recursive definition (`mutual inductive FieldType / structure FieldSpec` or a dedicated nested `FieldSchema` inductive with explicit list-traversal serializer `fieldsToJson`) supporting:
    - `FieldType.nat`
    - `FieldType.int`
    - `FieldType.string`
    - `FieldType.bool`
    - `FieldType.enum (options : List String)`
    - `FieldType.list (elem : FieldType)`
    - `FieldType.object (fields : List FieldSpec)`
- **Add optional `SyncManifest` (default `none` on `PipelineManifest`):**
  - `clientCommands : List FieldSpec`
  - `syncPushSchema : List FieldSpec`
  - `syncPullSchema : List FieldSpec`
  - `sharedKernelExports : List String`
  - Serialize `sync` conditionally in `PipelineManifest.toJson` so existing manifests stay backward compatible.
- **Update `Anicut.lean` exports** to re-export `Anicut.Core.DbPortV2`.

#### Phase 1 Acceptance Criteria
- `Examples/DbBackedLedger` builds and passes `./scripts/verify_specs.sh` with zero edits.
- Unit proofs in `Anicut/Core/DbPortV2.lean` compile with zero `sorry` and standard axioms only.
- Nested JSON schema serialization (`list`, `object`, `int`) verified via `#eval` tests.

---

### Phase 2: Distributed Offline-First Formalisms (FR-1 + FR-2 + FR-3)

**Goal:** Provide reusable formal models and proved combinators for partitioned client-server execution, idempotent causal sync, speculative client rebase, and delta-CRDT state convergence.

#### 2A. Partitioned Client-Server Composition (`Anicut/Core/SyncMachine.lean`)
- Define network fault events:
  ```lean
  inductive NetEvent (ClientId LocalCmd : Type) where
    | localCmd     (cid : ClientId) (cmd : LocalCmd)
    | deliverC2S   (idx : Nat)
    | deliverS2C   (idx : Nat)
    | duplicateC2S (idx : Nat)
    | dropC2S      (idx : Nat)
    | dropS2C      (idx : Nat)
    | clientCrash  (cid : ClientId)
  ```
- Define `ClientServerSystem` and combinator `composeClientServer`:
  - `NetState`:
    - `clients : ClientId -> client.State`
    - `server : server.State`
    - `c2sQueue : List (ClientId × SyncUp)`
    - `s2cQueue : List (ClientId × SyncDown)`
  - Uses existing `Anicut.Core.removeAt` for non-deterministic message delivery and drop; keeps message in `c2sQueue` on `duplicateC2S` to model mobile retry storms.
  - Optional `clientCrash` hook integrating with `Anicut.Core.CrashMachine` (`VerifiedCodec`) per client terminal.
- **Reusable Theorems:**
  - `offline_availability`: `.localCmd cid cmd` updates only `clients cid` and appends to `c2sQueue`, succeeding identically regardless of partition state or prior drops.
  - `cross_partition_conservation`: lifts signed `Int` accounting across `server`, tracked `clients`, and `c2sQueue`/`s2cQueue` buffers.
  - `eventual_convergence`: generic convergence theorem stating that when queues drain and all client outboxes are acknowledged, every client's projected view equals the server's authoritative projection.

#### 2B. Idempotent Receiver & Per-Device Causal Ordering (`Anicut/Patterns/IdempotentReceiver.lean`)
- Define `EventEnvelope (DeviceId EventId I : Type)` with `deviceId`, `seq`, `eventId`, and `payload`.
- Implement two composable `Machine` wrappers (plus their combined `idempotentCausalReceiver`):
  1. **`idempotentReceiver`:** Tracks processed `EventId -> List O` (using an executable association list / map) and returns cached outputs on duplicate delivery without re-stepping the inner machine `m`.
  2. **`causalSequencer`:** Tracks per-device `nextSeq : DeviceId -> Nat` and a holdback buffer for out-of-order packets (`seq > nextSeq`), releasing contiguous runs in strictly increasing `seq` order and dropping/ACKing stale `seq < nextSeq`.
- **Reusable Theorems:**
  - `duplicate_noop`: re-delivering any previously processed `EventEnvelope` leaves inner `m.State` unchanged and emits zero duplicate domain outputs.
  - `causal_order`: inner `m` observes strictly monotonic `seq` per `deviceId`.
  - `invariant_lift` & `conserves_lift`: any inductive `Invariant m P` or `Conserves` law lifts automatically through the wrapper.

#### 2C. Speculative Client Execution & Conflict Reconciliation (`Anicut/Core/Reconcile.lean` + `Anicut/Core/Crdt/`)
- Define `Reconcilable (ServerState ClientState PendingOp : Type)` in `Anicut/Core/Reconcile.lean`:
  - `project : ServerState -> ClientState`
  - `applySpec : ClientState -> PendingOp -> ClientState`
  - `rebase s ops := ops.foldl applySpec (project s)`
  - Reusable laws: `rebase_nil`, `rebase_append`, `conflict_free_agreement` (speculative offline result matches authoritative server result when no concurrent conflicting op occurred), and `non_loss_reconciliation` (offline committed operations produce deterministic audit/variance records rather than silent drops).
- Add lightweight, verified CRDT primitives (each proved commutative, associative, and idempotent):
  - `Anicut/Core/Crdt/PNCounter.lean` (signed stock/quantity deltas)
  - `Anicut/Core/Crdt/LWWRegister.lean` (catalog metadata with `(timestamp, deviceId)` deterministic tie-break)
  - `Anicut/Core/Crdt/GSet.lean` (immutable receipt / audit ID sets)

#### Phase 2 Acceptance Criteria
- All new modules compile with zero `sorry` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- End-to-end algebraic composition tests prove `IdempotentReceiver` + `SyncMachine` + `Reconcile` compose cleanly without manual state-space explosion.

---

### Phase 3: Shared Client Core Export / Code Generation (FR-4)

**Goal:** Eliminate client/server business-logic drift by generating strongly-typed client code directly from the verified Lean 4 pure domain kernel.

#### Strategy: Decoupled `KernelIR` + TypeScript Emitter First (Pure-Rust/WASM Ready Later)
1. **Shared First-Order IR (`Anicut/Compile/KernelIR.lean`):**
   - Define a clean, minimal AST for the pure client-shared subset of Lean 4:
     - Types: `Nat`, `Int`, `Bool`, `String`, `Option`, `List`, `structure`, `inductive`
     - Expressions: constructors, field projections, pattern matching (`match`), `let`, arithmetic/comparisons, `List.foldl`/`map`/`filter`, and pure function calls (including `ClientMachine.step` and `rebase`).
   - Provide a Lean 4 metaprogramming extractor (`Anicut/Compile/KernelExtract.lean` using `Lean.Meta` / `ConstantInfo`, mirroring `Anicut/Compile/Reflect.lean`) that lifts designated pure Lean definitions into `KernelIR` at compile time, rejecting unsupported higher-order or `IO` constructs with clear diagnostics.
2. **TypeScript Emitter (`Anicut/Compile/TsEmit.lean`):**
   - Emits self-contained, zero-dependency TypeScript (`types.ts`, `codecs.ts`, `kernel.ts`, `clientMachine.ts`) usable directly in Web/PWA, React Native, Capacitor, and Electron.
   - **Exact Lean Semantics Runtime Helpers:**
     - `natSub(a, b)` saturating at `0` (matching Lean `Nat.sub`)
     - Exact integer math (`bigint` or checked safe-integer `intDiv`/`intMod` matching Lean's `Int.ediv`/`Int.tdiv`) so pricing, tax, and rounding match the Lean kernel bit-for-bit.
     - Tagged-union JSON codecs matching `Manifest.lean` wire schemas.
3. **Differential Conformance Test Harness (`scripts/test_ts_conformance.sh`):**
   - Evaluates a shared golden + randomized vector suite (pricing, discounts, tax rounding, role guards, offline rebase, oversell variance) in **both** Lean (`#eval`) and the emitted TypeScript (`node`/`tsx`), asserting byte-for-byte identical JSON outputs.
4. **Future Path to Option B (Pure Rust / WASM / UniFFI):**
   - Because `KernelIR` is target-independent, a future `Anicut/Compile/RustEmit.lean` can emit `no_std` Rust (`wasm32-unknown-unknown` + `UniFFI`) without touching the extractor or domain definitions.

#### Phase 3 Acceptance Criteria
- `lake exe anicut-emit-ts <module> <outDir>` generates valid TypeScript passing `tsc --noEmit --strict`.
- Differential conformance suite passes 100% agreement between Lean 4 kernel evaluation and generated TypeScript across all edge cases.

---

### Phase 4: Multi-Tenant Runtime, HTTP/SSE Sync & Reference POS Example (FR-7 + Showcase)

**Goal:** Run isolated multi-tenant verified pipelines in production over both lightweight HTTP/SSE and Kafka/Zilla, validated end-to-end by `Examples/OfflinePosSync`.

#### 4A. Multi-Tenant Keyed Actor Pool & Sync Server (`runtime/`)
- **Add `runtime/src/tenant_pool.rs`:**
  - `TenantActorPool` mapping `tenant_id: String` -> isolated `TenantActorHandle` (each owning its own `GenericVerifiedPipeline` instance and `mpsc::Sender`).
  - Configurable `--max-actors` and `--idle-ttl-secs` with LRU idle eviction (flushing/rehydrating state cleanly through `DbPort`).
  - Guarantees Tenant A's DB hop or large sync batch never blocks Tenant B.
- **Add Direct HTTP/SSE Sync Endpoints (`runtime/src/bin/pipeline_server.rs` or `runtime/src/bin/sync_server.rs`):**
  - `POST /sync/push`: accepts `{ "tenantId": "...", "deviceId": "...", "events": [...] }`, routes to tenant actor, returns per-event ACKs, authoritative state delta, and any reconciliation conflicts.
  - `GET /sync/pull?tenant=<id>&cursor=<n>`: returns incremental deltas since `cursor`.
  - `GET /sync/stream?tenant=<id>`: native Server-Sent Events (`text/event-stream`) with CORS headers for browser and mobile clients.
  - Preserve the existing multi-port TCP egress hub and Kafka + Zilla external-client workflow unchanged.
- **Rust Integration Tests (`runtime/tests/`):**
  - Parallel multi-tenant isolation test (concurrent Tenant A and Tenant B pushes verify zero state leakage and non-blocking execution).
  - Duplicate push storm & out-of-order `seq` delivery test over HTTP.
  - Tenant eviction + cold reload test.

#### 4B. Reference Verified Example (`Examples/OfflinePosSync/`)
- **`Examples/OfflinePosSync/Spec.lean`** *(human-locked contract, registered in `Examples/CheckSpecs.lean` & `scripts/verify_specs.sh`)*:
  - `VerifiedOfflinePos` discharging 6 theorems with zero `sorry`:
    1. `pricing_exact_agreement`: pure integer cart/tax/discount calculation runs identically on client and server.
    2. `signed_inventory_conservation`: global signed `Int` stock (`serverStock + Σ unackedOfflineDeltas`) is conserved across arbitrary network partitions, including negative-stock oversells.
    3. `ledger_conservation`: cash, card, and store-credit totals balance strictly on every committed sale and refund.
    4. `idempotent_sync_and_single_refund`: duplicate offline batch retries never double-charge or double-refund an order.
    5. `role_pin_guard`: voids and above-threshold discounts are rejected without valid manager authorization.
    6. `eventual_convergence`: once queued sync messages drain, every terminal's rebased view matches authoritative server state.
- **`Examples/OfflinePosSync/Pipeline.lean`:** Pure shared `PosKernel` + `PosClientMachine` + `PosServerMachine` wrapped in `IdempotentCausalReceiver` and `DbPortV2`.
- **`Examples/OfflinePosSync/Proofs.lean`:** Zero-`sorry` proofs discharging all 6 fields of `VerifiedOfflinePos`.
- **`Examples/OfflinePosSync/Manifest.lean`:** Nested `FieldType` schemas (`LineItem`, `EventEnvelope`), `SyncManifest`, topology IR, and `kernelTheorem%` kernel reflection.
- **Register in `Examples/Registry.lean` and `Examples/CheckSpecs.lean`.**

#### 4C. Separated Reference Offline-First Client (`clients/offline-pos-app/`)
- Lightweight Vite + React + TypeScript PWA consuming the generated `TsEmit` core (`src/generated/`).
- Uses IndexedDB for local catalog cache + append-only command outbox.
- Includes an explicit **Offline / Online** network toggle + simulated duplicate-retry button to demonstrate live speculative billing, oversell variance reconciliation, and SSE convergence against `anicut-runtime`.

---

## 3. Dependency Graph & Delivery Order

```mermaid
flowchart TD
  P1A["Phase 1A: DbPort v2 (FR-5)"]
  P1B["Phase 1B: Nested Manifest (FR-6)"]
  P2A["Phase 2A: SyncMachine (FR-1)"]
  P2B["Phase 2B: IdempotentReceiver (FR-2)"]
  P2C["Phase 2C: Reconcile & CRDTs (FR-3)"]
  P3["Phase 3: KernelIR + TsEmit (FR-4)"]
  P4A["Phase 4A: TenantActorPool & HTTP/SSE (FR-7)"]
  P4B["Phase 4B: Examples/OfflinePosSync"]
  P4C["Phase 4C: clients/offline-pos-app"]

  P1A --> P2A
  P1B --> P3
  P1B --> P4A
  P2A --> P4B
  P2B --> P4B
  P2C --> P4B
  P1A --> P4B
  P3 --> P4C
  P4A --> P4C
  P4B --> P4C
```

---

## 4. Verification Gate (Required at Every Phase)

Every phase PR must pass all existing repository verification gates plus new conformance checks with **zero `sorry` and zero custom axioms**:

```bash
./scripts/verify_specs.sh
lake build Anicut:static Examples:static
cargo test --manifest-path runtime/Cargo.toml -- --test-threads=1
```

Additional gates added progressively:
- **From Phase 3:** `./scripts/test_ts_conformance.sh` (`tsc --noEmit --strict` + Lean `#eval` vs. Node differential golden suite).
- **From Phase 4:** Multi-tenant concurrency, offline partition-heal, duplicate-retry storm, and cold-restart integration tests in `runtime/`.

---

## 5. Key Risks & Mitigations

| Risk | Mitigation |
|---|---|
| Breaking frozen `Examples/DbBackedLedger/Spec.lean` when extending `DbPort` | Keep `DbQuery`/`DbResult`/`TrustedDb` untouched; put CAS/batch/cursor extensions in additive `DbPortV2.lean`. |
| Lean 4 mutual recursion termination issues in nested `FieldType.object` | Use explicit mutual list helper functions (`fieldsToJson`) rather than `.map` inside nested inductive definitions. |
| Subtle arithmetic drift between Lean (`Nat` saturating sub, `Int.ediv`) and JS `number` | Emit dedicated `natSub`, `intDiv`, and `bigint`-safe helpers in `TsEmit.lean` and enforce via differential testing in CI. |
| Unbounded memory growth in `IdempotentReceiver` seen-event tables | Track compact per-device monotonic high-water marks `(deviceId -> lastSeq)` for contiguous prefixes plus a bounded recent-ACK cache for duplicate retries. |
| Single-tenant blocking or memory exhaustion in `runtime/` | Enforce per-tenant isolated actor threads with configurable `--max-actors` and LRU idle eviction backed by `DbPort`. |
