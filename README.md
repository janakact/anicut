# lean-integration

Formally verified **Enterprise Integration Patterns (EIP)** in **Lean 4** compiled directly into a native **Rust** multi-port runtime and a **single-source *Guóhuà* browser simulator** — zero `sorry`, zero custom axioms, zero external Lean dependencies.

## Core Idea: Frozen Theorems (`Spec.lean`) + Agent Proofs (`Pipeline.lean` / `Proofs.lean`)

Every integration separates **human-locked specifications** from **agent-editable implementations and proofs**:

```text
Integration/Examples/<Example>/
  Spec.lean       ← Human-owned contract (`CODEOWNERS`): domain types + `Verified*` theorem structure
  Pipeline.lean   ← EIP pipeline composition (`Filter`, `Router`, `Splitter`, `Aggregator`, `ScatterGather`)
  Proofs.lean     ← Lean 4 proofs discharging every field of `Spec.lean`
  Manifest.lean   ← Single-source compiled manifest (schema, ports, topology IR, `kernelTheorem%` reflection)
```

One universal C FFI boundary (`Integration/FFI/GenericPipelineFFI.lean`) exports the compiled Lean state machine and its kernel-reflected manifest straight to a pipeline-agnostic Rust runtime (`runtime/src/bin/pipeline_server.rs`, `pipeline_web.rs`) and generic browser UI (`runtime/web/generic_simulator.html`).

---

## Verified Examples Included

| Pipeline | Patterns Composed | Kernel-Verified Properties (`0 sorry`) |
| :--- | :--- | :--- |
| **Clinical Data Anonymization** (`medical-pipeline`) | `Filter >>> Router >>> Anonymizer` | Privacy & consent non-leakage, total non-leakage corollary, zero record loss (`Conserves`), single-pass `Bisim` fusion |
| **Widget & Gadget Order** (Hohpe & Woolf Ch. 8) | `Splitter >>> Router >>> (InvA ⊕ₘ InvB) >>> Aggregator` | Exclusive inventory routing, zero line-item loss, correlation isolation, at-most-once confirmation |
| **Order & Payment Gateway** (`order-gateway`) | `Filter >>> Router >>> Async Scatter-Gather >>> Aggregator >>> Redactor` | Client non-leakage, mandatory compliance escalation, at-most-once client receipt, strict weight conservation |

---

## Quick Start

### 1. Verify All Frozen Specs & Lean Axioms
```bash
./scripts/verify_specs.sh
```

### 2. Build the Verified Lean 4 Static Library & Rust Runtime
```bash
lake build Integration:static
cargo build --manifest-path runtime/Cargo.toml --release
cargo test --manifest-path runtime/Cargo.toml -- --test-threads=1
```

### 3. Run the Single-Source Multi-Port Server & Browser Simulator
```bash
# Clinical Data Anonymization Pipeline (3 real TCP egress ports)
./runtime/target/release/pipeline_web --pipeline medical-pipeline --base-port 7200 --ui-port 7082

# Order & Payment Integration Gateway (4 real TCP egress ports + Async Scatter-Gather)
./runtime/target/release/pipeline_web --pipeline order-gateway --base-port 7300 --ui-port 7083
```

### 4. Generate the Interactive *Guóhuà* Proof Visualizer
```bash
lake build integration-viz && lake exe integration-viz
# Opens docs/integration-report.html
```

---

## Project Layout
- `Integration/Core/` — `Machine I O`, category/fusion `Laws`, compositional `Properties` (`Invariant`, `OutputPred`, `Conserves`), `Manifest` IR, and compile-time `Reflect` (`kernelTheorem%`).
- `Integration/Patterns/` — Verified EIP blocks (`Translator`, `Filter`, `Router`, `Splitter`, `Aggregator`, `ScatterGather`).
- `Integration/Examples/` — Spec-locked verified examples (`MedicalPipeline`, `WidgetGadgetOrder`, `OrderGateway`, `CheckSpecs`).
- `Integration/FFI/` — Universal C FFI boundary (`GenericPipelineFFI.lean`) + `OrderGatewayFFI.lean`.
- `runtime/` — Zero-dependency Rust FFI bridge, multi-port TCP/HTTP servers (`pipeline_server`, `gateway_server`), CLI simulator (`gateway_sim`), and generic browser UI (`pipeline_web` + `generic_simulator.html`).
- `docs/architecture.md` — Detailed mathematical model, FFI architecture, and TCB notes.
