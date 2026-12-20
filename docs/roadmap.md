# Roadmap

Planned engineering milestones for `lean-integration`.

## Completed in `v0.1.0`

- **Core Library (`Integration/`):** `Machine`, `Laws` (`Bisim`), `Properties` (`Invariant`, `OutputPred`, `Conserves`), EIP patterns (`Translator`, `Filter`, `Router`, `Splitter`, `Aggregator`, `ScatterGather`), `CrashMachine` (`VerifiedCodec`), and `DbPort` (`TrustedDb` assume-guarantee SQL port).
- **Single-Source Compilation:** `PipelineManifest`, `kernelTheorem%` compile-time axiom checking, and generic 8-symbol C ABI linked into a pipeline-agnostic Rust multi-port TCP runtime (`runtime/`).
- **Six Verified Examples:** Clinical Privacy, Widget & Gadget Processor, Order & Payment Scatter-Gather, Bend 2 `#lab` Wrap-Around Grid Arena, Crash-Resilient Double-Entry Ledger, and PostgreSQL-Backed Ledger (`DbPort`).
- **External Client Stack (`clients/`):** PostgreSQL 16 + Redpanda (Kafka) storage/query workers, automated OS `SIGKILL` recovery & SQL pushdown tests, Aklivity Zilla HTTP/SSE gateway, and standalone React client.

## Next Milestones

1. **Double-Entry Ledger Extensions**
   - Multi-leg atomic splits (merchant payout + platform fee + tax) preserving `global_conservation`
   - Multi-currency accounts with per-currency conservation
   - Hold TTL expiration, account freezes, and idempotent reversals
2. **Optimistic Concurrency & Partitioned `DbPort`**
   - Versioned compare-and-swap (`putIfVersion`) in `Integration/Core/DbPort.lean` to replace the single-command busy lock with concurrent per-account execution
   - Verified Kafka shard routing preserving cross-partition invariants
3. **Native Kafka Connector in `runtime/`**
   - Optional `rdkafka` feature flag in the generic Rust runtime so pipelines can bind directly to Kafka topics alongside TCP
4. **Additional Verified Showcase Systems**
   - Background job queue / workflow scheduler (leases, retries, DLQ, lease-timeout exclusivity)
   - Token-bucket rate limiter & circuit breaker (`strict_rate_bound`, tenant isolation)
   - Minimal Raft consensus core (`election_safety`, `log_matching`)
