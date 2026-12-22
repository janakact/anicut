# Roadmap

Planned engineering milestones for `anicut`.

## Completed in `v0.1.0`

- **Core Library (`Anicut/`):** `Machine`, `Laws` (`Bisim`), `Properties` (`Invariant`, `OutputPred`, `Conserves`), EIP patterns (`Translator`, `Filter`, `Router`, `Splitter`, `Aggregator`, `ScatterGather`), `CrashMachine` (`VerifiedCodec`), and `DbPort` (`TrustedDb` assume-guarantee SQL port).
- **Single-Source Compilation:** `PipelineManifest`, `kernelTheorem%` compile-time axiom checking, and generic 8-symbol C ABI linked into a pipeline-agnostic Rust multi-port TCP runtime (`runtime/`).
- **Six Verified Examples:** Clinical Privacy, Widget & Gadget Processor, Order & Payment Scatter-Gather, Bend 2 `#lab` Wrap-Around Grid Arena, Crash-Resilient Double-Entry Ledger, and PostgreSQL-Backed Ledger (`DbPort`).
- **External Client Stack (`clients/`):** PostgreSQL 16 + Redpanda (Kafka) storage/query workers, automated OS `SIGKILL` recovery & SQL pushdown tests, Aklivity Zilla HTTP/SSE gateway, and standalone React client.

## Completed in `v0.2.0` (Distributed Offline-First Support)

- **Extended Storage & Nested Wire Contracts:** Signed `Int` conservation helpers (`dbIntSumOver`) in `Anicut/Core/DbPort.lean`, versioned assume-guarantee `TrustedVersionedDb` (`getMany`, optimistic CAS `putIfVersion`, incremental `querySince` cursors) in `Anicut/Distributed/VersionedDb.lean`, zero-dependency recursive JSON codec (`Anicut/Compile/Json.lean`), and nested `FieldType` (`int`, `list`, `object`) + `SyncManifest` in `Anicut/Compile/Manifest.lean`.
- **Distributed Offline-First Formalisms:** Partitioned N-client + 1-server model (`Anicut/Distributed/SyncMachine.lean`), `IdempotentReceiver` + per-device `CausalSequencer` (`Anicut/Patterns/IdempotentReceiver.lean`), speculative client `Reconcilable` (`Anicut/Distributed/Reconcile.lean`), and verified CRDTs (`PNCounter`, `LWWRegister`, `GSet`).
- **Shared Client Code Generation:** Target-independent `KernelIR` (`Anicut/Compile/KernelIR.lean`), strict TypeScript emitter (`Anicut/Compile/TsEmit.lean`), `anicut-emit` CLI, and automated Lean-vs-TS differential conformance tests (`scripts/test_ts_conformance.sh`).
- **Multi-Tenant HTTP/SSE Runtime & Showcase:** Thread-safe Lean FFI + `TenantActorPool` with LRU eviction and `POST /sync/push`, `GET /sync/pull`, `GET /sync/stream` (SSE) in `runtime/`, validated by `Examples/OfflinePosSync/` (7 zero-`sorry` invariants) and `clients/offline-pos-app/`.

## Next Milestones

1. **Double-Entry Ledger Extensions**
   - Multi-leg atomic splits (merchant payout + platform fee + tax) preserving `global_conservation`
   - Multi-currency accounts with per-currency conservation
   - Hold TTL expiration, account freezes, and idempotent reversals
2. **Optimistic Concurrency & Partitioned `DbPort`**
   - Versioned compare-and-swap (`putIfVersion`) in `Anicut/Core/DbPort.lean` to replace the single-command busy lock with concurrent per-account execution
   - Verified Kafka shard routing preserving cross-partition invariants
3. **Native Kafka Connector in `runtime/`**
   - Optional `rdkafka` feature flag in the generic Rust runtime so pipelines can bind directly to Kafka topics alongside TCP
4. **Additional Verified Showcase Systems**
   - Background job queue / workflow scheduler (leases, retries, DLQ, lease-timeout exclusivity)
   - Token-bucket rate limiter & circuit breaker (`strict_rate_bound`, tenant isolation)
   - Minimal Raft consensus core (`election_safety`, `log_matching`)
