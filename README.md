# <img src="docs/assets/anicut-logo.svg" width="32" height="32" align="absmiddle" alt="anicut logo" /> anicut

[![Verify Lean Specs & Rust Runtime](https://github.com/janakact/anicut/actions/workflows/ci.yml/badge.svg)](https://github.com/janakact/anicut/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

**anicut — Formally verified stateful backends in Lean 4, compiled to Rust.**

Write domain invariants as human-locked Lean 4 specs (`Spec.lean`), let engineers or AI agents implement stateful machines and discharge proofs (`0 sorry`), and compile the verified core directly into a generic multi-port Rust TCP runtime — with PostgreSQL, Kafka/Redpanda, Aklivity Zilla, and React plugged in externally as clients.

- **Interactive Playground & Docs:** https://janakact.github.io/anicut/
- **Agent Quick-Start (`llms.txt`):** https://janakact.github.io/anicut/llms.txt
- **Zero external Lean dependencies.** Zero `sorry`, zero custom axioms.

*(Named after the anicut — a weir built across a stream to control, guard, and conserve flow.)*

## Prompt Quick Start (AI Coding Agents)

Paste this into your AI coding agent (Claude Code, Cursor, Antigravity, Codex, etc.):

```text
Using anicut (https://janakact.github.io/anicut/llms.txt), build a formally verified backend for: <your spec prompt here>
```

Your agent will draft `Spec.lean` for you to review and freeze, implement the stateful machine and Lean 4 proofs (`0 sorry`), and compile it straight into the generic Rust TCP runtime.

## Layout

```text
anicut/
├── Anicut.lean                    # Library entry point (depends only on Lean core)
├── Anicut/
│   ├── Core/                      # Machine, Laws, Properties, CrashMachine, DbPort (TrustedDb)
│   ├── Components/                # Envelope, Channel, KeyedStore
│   ├── Patterns/                  # Translator, Filter, Router, Splitter, Aggregator, ScatterGather
│   ├── Compile/                   # Manifest IR, Reflect (`kernelTheorem%`), GenericFFI
│   └── Tools/                     # HtmlTemplate
├── Examples/                      # Reference backends following the Spec/Pipeline/Proofs split
│   ├── DoubleEntryLedger/{Spec,Pipeline,Proofs,Manifest}.lean
│   ├── DbBackedLedger/{Spec,Pipeline,Proofs,Manifest}.lean
│   ├── MedicalPipeline/{Spec,Pipeline,Proofs,Manifest}.lean
│   ├── WidgetGadgetOrder/{Spec,Pipeline,Proofs,Manifest}.lean
│   ├── OrderGateway/{Spec,Pipeline,Proofs,Manifest}.lean
│   ├── GridArena/{Spec,Pipeline,Proofs,Manifest}.lean
│   ├── Registry.lean              # Universal 8-symbol C ABI export
│   ├── CheckSpecs.lean            # CI axiom and contract verification gate (all 6 examples)
│   ├── Main.lean                  # `anicut-demo`
│   ├── Visualizer.lean            # `anicut-viz`
│   └── SiteGenerator.lean         # `anicut-site`
├── clients/
│   ├── postgres-kafka-storage/    # External PostgreSQL 16 + Kafka storage/query workers & tests
│   ├── zilla-gateway/             # Declarative Zilla HTTP + SSE <-> Kafka gateway (`zilla.yaml`)
│   └── react-ledger-app/          # Standalone React + TypeScript ledger UI connected via Zilla
├── runtime/                       # Pipeline-agnostic Rust FFI runtime (`anicut-runtime`) & web simulator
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
# 1. Verify all 6 frozen Spec contracts and Lean axioms
./scripts/verify_specs.sh

# 2. Build Lean static archives and Rust runtime
lake build Anicut Examples Anicut:static Examples:static
cargo build --manifest-path runtime/Cargo.toml --release
cargo test --manifest-path runtime/Cargo.toml -- --test-threads=1

# 3. End-to-end OS SIGKILL crash-recovery & SQL query pushdown tests
python3 clients/postgres-kafka-storage/test_crash_recovery.py
python3 clients/postgres-kafka-storage/test_db_port.py
```

## Run the Multi-Port Runtime Locally

Browser simulator (real TCP ingress + per-port TCP egress):

```bash
./runtime/target/release/pipeline_web --pipeline double-entry-ledger --base-port 7460 --ui-port 7086
./runtime/target/release/pipeline_web --pipeline db-backed-ledger    --base-port 7470 --ui-port 7087
./runtime/target/release/pipeline_web --pipeline order-gateway       --base-port 7300 --ui-port 7083
./runtime/target/release/pipeline_web --pipeline grid-arena          --base-port 7350 --ui-port 7085
./runtime/target/release/pipeline_web --pipeline medical-pipeline    --base-port 7200 --ui-port 7082
./runtime/target/release/pipeline_web --pipeline widget-gadget       --base-port 7250 --ui-port 7084
```

Full external client stack (React + Aklivity Zilla + Redpanda/Kafka + PostgreSQL 16 + compiled Lean/Rust): see [clients/react-ledger-app/README.md](clients/react-ledger-app/README.md).

Regenerate static docs (`docs/index.html` data and `docs/integration-report.html`):

```bash
lake build anicut-site && lake exe anicut-site
lake build anicut-viz  && lake exe anicut-viz
```

## Using as a Lake Dependency

Add to your `lakefile.toml`:

```toml
[[require]]
name = "anicut"
git = "https://github.com/janakact/anicut.git"
rev = "v0.1.0"
```

Then `import Anicut` in your project. `defaultTargets` builds only `Anicut`, skipping `Examples`.

To run your own Lean backends through the generic Rust runtime, export your `List PipelineRegistration` with `Anicut.Compile.GenericFFI` and point `runtime/build.rs` at your build output via `LEAN_LAKE_LIB_DIR`, `LEAN_REGISTRY_LIB`, `LEAN_CORE_LIB`, and `LEAN_INIT_FN`.

## Scope & Crash-Restart Semantics

- Stateless pipelines (`medical-pipeline`) and stateless guards (`restricted_never_to_client`) hold across process restarts.
- `double-entry-ledger` uses `Anicut.Core.CrashMachine` + a proved-lossless `VerifiedCodec` + sound runtime checkpoint validator (`checkLedgerState`) so money conservation holds across OS `SIGKILL` crashes and restarts backed by external PostgreSQL + Kafka.
- `db-backed-ledger` uses `Anicut.Core.DbPort` (`TrustedDb`) to push storage and indexed SQL read queries directly to external PostgreSQL under an explicit assume-guarantee contract.
- See [docs/architecture.md](docs/architecture.md) and [docs/roadmap.md](docs/roadmap.md) for architecture details and upcoming milestones.

## License

Apache-2.0. See [LICENSE](LICENSE).
