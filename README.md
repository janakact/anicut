# lean-integration

[![Verify Lean Specs & Rust Runtime](https://github.com/janakact/lean-integration/actions/workflows/ci.yml/badge.svg)](https://github.com/janakact/lean-integration/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

A Lean 4 library for modeling and verifying stateful message-processing pipelines (Enterprise Integration Patterns and general state machines), paired with a generic Rust FFI runtime that runs compiled Lean pipelines over TCP without per-pipeline Rust code.

- **Interactive Playground & Docs:** https://janakact.github.io/lean-integration/
- **Zero external Lean dependencies.** Zero `sorry`, zero custom axioms.

## Layout

```text
lean-integration/
├── Integration.lean               # Library entry point (depends only on Lean core)
├── Integration/
│   ├── Core/                      # Machine, Laws, Properties, CrashMachine, DbPort (TrustedDb)
│   ├── Components/                # Envelope, Channel, KeyedStore
│   ├── Patterns/                  # Translator, Filter, Router, Splitter, Aggregator, ScatterGather
│   ├── Compile/                   # Manifest IR, Reflect (`kernelTheorem%`), GenericFFI
│   └── Tools/                     # HtmlTemplate
├── Examples/                      # Reference pipelines following the Spec/Pipeline/Proofs split
│   ├── DoubleEntryLedger/{Spec,Pipeline,Proofs,Manifest}.lean
│   ├── DbBackedLedger/{Spec,Pipeline,Proofs,Manifest}.lean
│   ├── MedicalPipeline/{Spec,Pipeline,Proofs,Manifest}.lean
│   ├── WidgetGadgetOrder/{Spec,Pipeline,Proofs,Manifest}.lean
│   ├── OrderGateway/{Spec,Pipeline,Proofs,Manifest}.lean
│   ├── GridArena/{Spec,Pipeline,Proofs,Manifest}.lean
│   ├── Registry.lean              # Universal 8-symbol C ABI export
│   ├── CheckSpecs.lean            # Axiom and contract check gate
│   ├── Main.lean                  # `integration-demo`
│   ├── Visualizer.lean            # `integration-viz`
│   └── SiteGenerator.lean         # `integration-site`
├── clients/
│   ├── postgres-kafka-storage/    # External PostgreSQL 16 + Kafka storage/query workers & tests
│   ├── zilla-gateway/             # Declarative Zilla HTTP + SSE <-> Kafka gateway (`zilla.yaml`)
│   └── react-ledger-app/          # Standalone React + TypeScript ledger UI connected via Zilla
├── runtime/                       # Pipeline-agnostic Rust FFI runtime and web simulator
│   ├── build.rs                   # Configurable via LEAN_LAKE_LIB_DIR / LEAN_REGISTRY_LIB / LEAN_INIT_FN
│   ├── csrc/lean_shim.c
│   ├── src/bin/{pipeline_server,pipeline_sim,pipeline_web}.rs
│   └── web/simulator.html
└── scripts/verify_specs.sh
```

See [AGENTS.md](AGENTS.md) for the spec-locked workflow (`Spec.lean` frozen by humans; `Pipeline.lean` and `Proofs.lean` editable by coding agents).

## Included Examples

All six examples compile into the same generic Rust binaries and browser simulator:

| Pipeline ID | Composition | Verified Properties |
| :--- | :--- | :--- |
| `double-entry-ledger` | `crashLift ledgerMachine` + external Postgres/Kafka storage port | Crash-safe global money conservation, lossless `VerifiedCodec` round-trip, no overdraft, idempotent debits, at-most-once two-phase hold settlement, recovery isolation |
| `db-backed-ledger` | `connectDb 2 dbLedgerApp pg` (`DbQuery → DbResult`, 0 balances in RAM) | External PostgreSQL balance conservation, no overdraft, pushed-down SQL read-query soundness & faithfulness, TOCTOU concurrency guard |
| `medical-pipeline` | `Filter >>> Router >>> Anonymizer` | Consent and privacy non-leakage, record conservation, single-pass `Bisim` fusion |
| `widget-gadget` | `Splitter >>> Router >>> (WidgetInv ⊕ₘ GadgetInv) >>> Aggregator` | Inventory exclusivity, line-item conservation, correlation isolation, at-most-once confirmation |
| `order-gateway` | `Filter >>> Router >>> Async Scatter-Gather >>> Aggregator >>> Redactor` | Client non-leakage, compliance routing, at-most-once client receipt, weight conservation |
| `grid-arena` | Stateful `Machine Move GameOutput` (Bend 2 `#lab`) | `you_cant_win` over all `List Move` with wrap-around edges, `never_emits_victory`, bounds safety, move conservation |

## Build & Verify

```bash
# 1. Verify frozen Spec contracts and Lean axioms
./scripts/verify_specs.sh

# 2. Build Lean static archives and Rust runtime
lake build Integration Examples Integration:static Examples:static
cargo build --manifest-path runtime/Cargo.toml --release
cargo test --manifest-path runtime/Cargo.toml -- --test-threads=1
```

## Run the Multi-Port Runtime Locally

Browser simulator (real TCP ingress + per-port TCP egress):

```bash
./runtime/target/release/pipeline_web --pipeline medical-pipeline --base-port 7200 --ui-port 7082
./runtime/target/release/pipeline_web --pipeline widget-gadget    --base-port 7250 --ui-port 7084
./runtime/target/release/pipeline_web --pipeline order-gateway       --base-port 7300 --ui-port 7083
./runtime/target/release/pipeline_web --pipeline grid-arena          --base-port 7350 --ui-port 7085
./runtime/target/release/pipeline_web --pipeline double-entry-ledger --base-port 7460 --ui-port 7086
```

External PostgreSQL + Kafka crash-restart recovery test (hard `SIGKILL` against compiled `pipeline_server`):

```bash
python3 clients/postgres-kafka-storage/test_crash_recovery.py
```

CLI simulator with per-step FFI and TCP round-trip timing:

```bash
./runtime/target/release/pipeline_sim --spawn-server --pipeline medical-pipeline --base-port 7400
./runtime/target/release/pipeline_sim --spawn-server --pipeline widget-gadget    --base-port 7410
./runtime/target/release/pipeline_sim --spawn-server --pipeline order-gateway    --base-port 7420
./runtime/target/release/pipeline_sim --spawn-server --pipeline grid-arena       --base-port 7430
```

Regenerate static docs (`docs/index.html` data and `docs/integration-report.html`):

```bash
lake build integration-site && lake exe integration-site
lake build integration-viz  && lake exe integration-viz
```

## Using as a Lake Dependency

Add to your `lakefile.toml`:

```toml
[[require]]
name = "integration"
git = "https://github.com/janakact/lean-integration.git"
rev = "main"
```

Then `import Integration` in your project. `defaultTargets` builds only `Integration`, skipping `Examples`.

To run your own Lean pipelines through the generic Rust runtime, export your `List PipelineRegistration` with `Integration.Compile.GenericFFI` and point `runtime/build.rs` at your build output via `LEAN_LAKE_LIB_DIR`, `LEAN_REGISTRY_LIB`, and `LEAN_INIT_FN`.

## Scope & Crash-Restart Semantics

- Stateless pipelines (`medical-pipeline`) and stateless guards (`restricted_never_to_client`) hold across process restarts.
- Stateful invariants (`no_double_receipt`, `conserves_order`) assume continuous or faithfully restored state; wiping memory back to `m.init` on restart is not modeled yet.
- See [docs/architecture.md](docs/architecture.md#6-crash-restart-semantics--resilient-production-plan) for the planned `CrashMachine` model, verified checkpoint codec, and Kafka EOS deployment notes.

## License

Apache-2.0. See [LICENSE](LICENSE).
