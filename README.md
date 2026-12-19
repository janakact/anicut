# lean-integration

Formally verified **Enterprise Integration Patterns (EIP)** in **Lean 4**, compiled directly into a **single-source Rust multi-port runtime** and a **manifest-driven *Guóhuà* browser simulator** — zero `sorry`, zero custom axioms, zero external Lean dependencies.

## Architecture: Pure Library + Spec-Locked Agent Workflow

The repository cleanly separates the **reusable Lean library** (`Integration`) from **verified examples** (`Examples`) and the **pipeline-agnostic Rust runtime** (`runtime/`):

```text
lean-integration/
├── Integration.lean               # Pure library exports ONLY (no examples)
├── Integration/
│   ├── Core/                      # Pure zero-dep math: Machine, Laws, Properties
│   ├── Components/                # Envelope, Channel, KeyedStore
│   ├── Patterns/                  # Translator, Filter, Router, Splitter, Aggregator, ScatterGather
│   ├── Compile/                   # Manifest IR, Reflect (`kernelTheorem%`), GenericFFI
│   └── Tools/                     # HtmlTemplate
├── Examples/                      # Spec-locked verified examples
│   ├── MedicalPipeline/{Spec,Pipeline,Proofs,Manifest}.lean
│   ├── WidgetGadgetOrder/{Spec,Pipeline,Proofs,Manifest}.lean
│   ├── OrderGateway/{Spec,Pipeline,Proofs,Manifest}.lean
│   ├── GridArena/{Spec,Pipeline,Proofs,Manifest}.lean
│   ├── Registry.lean              # Exports all 4 examples via the universal 8-symbol C ABI
│   ├── CheckSpecs.lean            # CI axiom & contract verification gate
│   ├── Main.lean                  # `integration-demo`
│   └── Visualizer.lean            # `integration-viz`
├── runtime/                       # Single generic Rust FFI runtime & browser simulator
│   ├── build.rs                   # Configurable via LEAN_LAKE_LIB_DIR / LEAN_REGISTRY_LIB / LEAN_INIT_FN
│   ├── csrc/lean_shim.c           # Universal generic C ABI shim
│   ├── src/bin/{pipeline_server,pipeline_sim,pipeline_web}.rs
│   └── web/simulator.html         # 100% manifest-driven Guóhuà browser simulator
└── scripts/verify_specs.sh
```

See [AGENTS.md](AGENTS.md) for the **human-locked `Spec.lean` vs. agent-editable `Pipeline.lean` / `Proofs.lean`** protocol.

---

## Verified Examples Included

All four examples compile through the **exact same generic Rust binary and browser UI**:

| Pipeline ID | Patterns Composed | Kernel-Verified Properties (`0 sorry`) |
| :--- | :--- | :--- |
| `medical-pipeline` | `Filter >>> Router >>> Anonymizer` | Privacy & consent non-leakage, total non-leakage corollary, zero record loss (`Conserves`), single-pass `Bisim` fusion |
| `widget-gadget` | `Splitter >>> Router >>> (WidgetInv ⊕ₘ GadgetInv) >>> Aggregator` | Exclusive inventory routing, zero line-item loss, strict correlation isolation, at-most-once confirmation |
| `order-gateway` | `Filter >>> Router >>> Async Scatter-Gather >>> Aggregator >>> Redactor` | Client non-leakage, mandatory compliance escalation, at-most-once client receipt, strict weight conservation |
| `grid-arena` | Stateful `Machine Move GameOutput` (Bend 2 `#lab` parity) | `you_cant_win` over all `List Move` even with wrap-around edges, `never_emits_victory`, `always_in_bounds`, move conservation |

---

## Quick Start

### 1. Verify All Frozen Specs & Lean Axioms
```bash
./scripts/verify_specs.sh
```

### 2. Build the Lean Static Archives & Generic Rust Runtime
```bash
lake build Integration Examples Integration:static Examples:static
cargo build --manifest-path runtime/Cargo.toml --release
cargo test --manifest-path runtime/Cargo.toml -- --test-threads=1
```

### 3. Run the Live Single-Source Multi-Port Browser Simulator
```bash
# Clinical Data Anonymization Pipeline (3 real TCP egress ports)
./runtime/target/release/pipeline_web --pipeline medical-pipeline --base-port 7200 --ui-port 7082

# Widget & Gadget Composed Message Processor (2 real TCP egress ports)
./runtime/target/release/pipeline_web --pipeline widget-gadget --base-port 7250 --ui-port 7084

# Order & Payment Integration Gateway (4 real TCP egress ports + Async Scatter-Gather)
./runtime/target/release/pipeline_web --pipeline order-gateway --base-port 7300 --ui-port 7083

# Bend 2 #lab Parity: Unwinnable Wrap-Around Grid Arena (3 real TCP egress ports)
./runtime/target/release/pipeline_web --pipeline grid-arena --base-port 7350 --ui-port 7085
```

### 4. Run the Multi-Port CLI Simulator (With Microsecond Timing)
```bash
./runtime/target/release/pipeline_sim --spawn-server --pipeline medical-pipeline --base-port 7400
./runtime/target/release/pipeline_sim --spawn-server --pipeline widget-gadget --base-port 7410
./runtime/target/release/pipeline_sim --spawn-server --pipeline order-gateway --base-port 7420
./runtime/target/release/pipeline_sim --spawn-server --pipeline grid-arena --base-port 7430
```

### 5. Generate the Interactive *Guóhuà* Proof Visualizer
```bash
lake build integration-viz && lake exe integration-viz
# Generates docs/integration-report.html
```

---

## Using `lean-integration` in Your Own Project
1. Add this repository as a Lake dependency in your `lakefile.toml` and import `Integration` (zero example bloat).
2. Lock your domain contract in `Spec.lean`, compose your pipeline in `Pipeline.lean`, prove the contract in `Proofs.lean`, and declare a single-source `Manifest.lean` using `kernelTheorem%`.
3. Export your registry using `Integration.Compile.GenericFFI` and point `runtime/build.rs` at your archive via `LEAN_LAKE_LIB_DIR`, `LEAN_REGISTRY_LIB`, and `LEAN_INIT_FN`.

## Crash-Restart Guarantees & Resilience Roadmap
- **Stateless pipelines (`medical-pipeline`)** and stateless guards (`restricted_never_to_client`) are **already restart-safe** across arbitrary crashes.
- **Stateful invariants** (`no_double_receipt`, `conserves_order`) currently assume a continuous or faithfully recovered state trajectory — a naive RAM-wiping restart back to `m.init` can violate them.
- See [docs/architecture.md#6-crash-restart-semantics--resilient-production-plan](docs/architecture.md#6-crash-restart-semantics--resilient-production-plan) for the explicit `CrashMachine` (`Durable` vs. `Volatile`) Lean formalization plan, verified state-checkpoint codec (`deserialize (serialize d) = some d`), and Kafka EOS / Debezium architecture.

## License
Apache-2.0 — see [LICENSE](LICENSE).
