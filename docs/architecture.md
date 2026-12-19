# Formal Enterprise Integration Architecture

## 1. Goal & Approach

This project formalizes Enterprise Integration Patterns (EIP) in Lean 4 inside a small, compositional algebraic framework designed for:

1. **Formal classification** of integration patterns by their algebraic structure rather than ad-hoc implementations.
2. **Compositional verification** of system-wide properties—especially **information conservation** (no message/information is silently lost), **correlation isolation**, **no duplicate completion**, and **inductive safety invariants**.
3. **Executable semantics** that run directly in Lean and expose a narrow, pure transition boundary suitable for integration into a Rust runtime via Lean C FFI.

## 2. Core Mathematical Model

### Stateful Multi-Output Transducers (`Machine I O`)

An integration component is a deterministic stateful multi-output transducer (a Mealy coalgebra for the polynomial/list functor $S \to (I \to S \times \operatorname{List} O)$):

```lean
structure Machine (I O : Type) where
  State : Type
  init  : State
  step  : State → I → State × List O
```

#### Why Mealy over `List O` instead of pure synchronous Moore coalgebras?
- **Stateless patterns stay stateless:** Message Translator, Filter, Content-Based Router, and Splitter lift directly with `State = Unit` and zero artificial 1-tick buffering delay.
- **Explicit asynchronous buffering when wanted:** Channels and queues are ordinary `Machine` components composed explicitly, rather than being forced into every stateless stage.
- **Natural multi-output semantics:** Zero outputs (buffering/waiting), single outputs (translation/routing), and multi-outputs (splitting/multicast/scatter) share one uniform interface.
- **FFI-ready boundary:** Any composed integration reduces to a pure transition function `State → I → State × List O` over algebraic data types.

### Compositional Operators

| Operator | Signature | Meaning |
|---|---|---|
| `Machine.id` | `Machine I I` | Identity pass-through |
| `Machine.lift` | `(I → O) → Machine I O` | Pure single-output morphism |
| `Machine.liftMany` | `(I → List O) → Machine I O` | Pure `List`-Kleisli multi-output morphism |
| `a >>> b` (`Machine.seq`) | `Machine I J → Machine J K → Machine I K` | Sequential pipeline composition |
| `a ⊕ₘ b` (`Machine.sum`) | `Machine I₁ O₁ → Machine I₂ O₂ → Machine (I₁ ⊕ I₂) (O₁ ⊕ O₂)` | Independent parallel/coproduct composition |
| `Machine.dimap` | `(I' → I) → (O → O') → Machine I O → Machine I' O'` | Interface adaptation |
| `Machine.loopScheduled` | `Machine (I ⊕ F) (O ⊕ F) → Machine (I ⊕ Nat) O` | Explicitly scheduled feedback over an in-flight buffer (supports both FIFO and arbitrary network reordering) |

## 3. Formal Classification of EIP Patterns

| Formal Class | Algebraic Structure | Representative EIP Patterns |
|---|---|---|
| **1. Data / Envelope Algebra** | Typed records (`Envelope`, `Fragment`, `Correlated`) | Message, Correlation ID, Message Sequence, Envelope Wrapper |
| **2. Pure Morphisms** | `Machine.lift (I → O)` | **Message Translator**, Content Filter |
| **3. Exclusive Choice Morphisms** | `Machine.lift (I → A ⊕ B)` | **Message Filter** (explicit discard), **Content-Based Router** |
| **4. Multi-Output Kleisli Morphisms** | `Machine.liftMany (I → List O)` | **Splitter**, Multicast, Recipient List, Wire Tap |
| **5. Buffering / Channel Coalgebras** | Stateful queue / bag `Machine` | Message Channel, Point-to-Point Channel, Dead Letter Channel |
| **6. Stateful Correlation Coalgebras** | Keyed accumulator `Machine` | **Aggregator**, Resequencer, Idempotent Receiver |
| **7. Orchestrated Networks** | `>>>`, `⊕ₘ`, `loopScheduled` | **Scatter-Gather**, Composed Message Processor, Request-Reply, Process Manager |

Bold patterns are implemented and verified in Milestone 1.

## 4. Verification Strategy

1. **Behavioral Equivalence (`Bisim`):** Relation-based bisimulation proving category laws (`id >>> m ≈ m`, `m >>> id ≈ m`, associativity) and fusion optimizations (`lift f >>> lift g ≈ lift (g ∘ f)`).
2. **Inductive Invariants (`Invariant`):** Generic reachability induction plus compositional preservation across `>>>`, `⊕ₘ`, `dimap`, and `loopScheduled`.
3. **Output Safety (`OutputPred`):** Every emitted output in any trace satisfies a predicate (used for Filter acceptance, Router branch exclusivity, Aggregator correlation purity).
4. **Information Conservation (`Conserves`):**
   $$\mu_S(s) + \mu_I(i) = \mu_S(s') + \sum_{o \in os} \mu_O(o)$$
   Proved to compose automatically across `>>>`, `⊕ₘ`, `dimap`, `Queue`, and `loopScheduled`, and lifted to arbitrary traces:
   $$\mu_S(m.\text{init}) + \sum_{i \in \text{inputs}} \mu_I(i) = \mu_S(s_{\text{final}}) + \sum_{o \in \text{outputs}} \mu_O(o)$$
   Instantiating $\mu$ with indicator functions proves that no specific message, correlation group, or payload item can ever vanish unaccounted for.

## 5. Single-Source Rust Runtime & Universal C FFI Bridge

Every verified Lean 4 pipeline exports ONE uniform 8-symbol C ABI (`Integration/Compile/GenericFFI.lean` + `Examples/Registry.lean`) linked into a pipeline-agnostic Rust runtime (`runtime/`):

```text
Lean 4 Pure Library (`Integration`) + Verified Examples (`Examples/Registry.lean`)
        │  Universal C ABI (`pipeline_manifest_json`, `pipeline_new`, `pipeline_step_json`, ...)
        ▼
libintegration_Examples.a + libintegration_Integration.a
        │  Thin generic C refcount shim (`runtime/csrc/lean_shim.c`)
        ▼
Pipeline-Agnostic Rust Runtime (`pipeline_server`, `pipeline_sim`, `pipeline_web`)
        │  100% manifest-driven Guóhuà UI (`runtime/web/simulator.html`)
        ▼
Dynamic N real TCP egress ports + live SSE browser console + kernel-verified theorem cards
```

### Build & Run
```bash
# 1. Verify all human-locked Spec contracts (0 sorry, standard axioms only)
./scripts/verify_specs.sh

# 2. Build the Lean static libraries for C FFI
lake build Integration:static Examples:static

# 3. Compile and test the generic Rust runtime across all 3 compiled pipelines
cargo build --manifest-path runtime/Cargo.toml --release
cargo test --manifest-path runtime/Cargo.toml -- --test-threads=1

# 4. Run the single-source multi-port browser simulator for any compiled pipeline
./runtime/target/release/pipeline_web --pipeline medical-pipeline --base-port 7200 --ui-port 7082

# 5. Generate the interactive Guóhuà Lean 4 Proof Visualizer (`docs/integration-report.html`)
lake build integration-viz && lake exe integration-viz
```

### Spec-Locked Agent Architecture (`Spec.lean` vs. `Pipeline.lean` + `Proofs.lean`)

Every verified integration separates **frozen theorem contracts** from **agent-editable implementations and proofs**:

```text
Examples/<Example>/
  Spec.lean       ← Human-locked contract (`CODEOWNERS`): domain types + `Verified*` theorem structure
  Pipeline.lean   ← Agent-editable EIP pipeline composition
  Proofs.lean     ← Agent-editable Lean 4 proofs constructing the `Verified*` witness
  Manifest.lean   ← Single-source schema, topology IR & `kernelTheorem%` compile-time reflection
Examples/CheckSpecs.lean  ← CI gate asserting all witnesses & printing axioms
```

- **Clinical Data Anonymization Pipeline (`medical-pipeline`):** `Examples/MedicalPipeline/{Spec,Pipeline,Proofs,Manifest}.lean`
- **Widget & Gadget Composed Message Processor (`widget-gadget`):** `Examples/WidgetGadgetOrder/{Spec,Pipeline,Proofs,Manifest}.lean`
- **Order & Payment Integration Gateway (`order-gateway`):** `Examples/OrderGateway/{Spec,Pipeline,Proofs,Manifest}.lean`

### Trusted Computing Base (TCB) & Current Limitations

- **Verified in Lean (zero `sorry`):** core `Machine` combinators, category/fusion laws, compositional invariants & `Conserves` theorems, all 6 EIP patterns, and all frozen `Spec.lean` contracts (`MedicalPipeline`, `WidgetGadgetOrder`, `OrderGateway`).
- **Unverified TCB boundary:** Lean 4 compiler/runtime (`libleanshared`), Lean JSON decoders/encoders (`Integration/Compile/GenericFFI.lean`, `Examples/*/Manifest.lean`), the ~135-line generic C refcount shim (`runtime/csrc/lean_shim.c`), and the Rust FFI/network shell (`runtime/src/ffi.rs`, `pipeline_server.rs`, `pipeline_web.rs`).
- **Execution assumptions:** Deterministic logical steps with explicit scheduler indices; single-threaded Lean actor access (each Rust server/partition runs one dedicated actor thread); in-memory state unless paired with durable replay/checkpointing (see Section 6). Safety and conservation properties hold for all finite schedules; liveness requires fair delivery scheduling.

---

## 6. Crash-Restart Semantics & Resilient Production Plan

### Current Guarantees Across Node Restarts

| Pipeline Class | Restart-Safe Today? | Exact Reason |
| :--- | :--- | :--- |
| **Stateless pipelines** (`State = Unit`, e.g. `MedicalPipeline`) | **Yes** | `m.init = ()` always; no volatile state exists to lose. Privacy non-leakage and conservation hold across arbitrary restarts. |
| **Stateless guards in stateful pipelines** (e.g. `orderGateway_restricted_never_to_client`) | **Yes** | Filter and Router checks depend only on the incoming message, never on prior memory. |
| **Stateful invariants** (`no_double_receipt`, `conserves_order` in `OrderGateway` / `WidgetGadgetOrder`) | **Only with state recovery** | Current proofs quantify over a single continuous trace `m.trace inputs` from `m.init` and do **not** model a crash that wipes RAM. A naive restart back to `m.init` clears `Aggregator.completed` (allowing duplicate receipts on replay) and clears `Aggregator.pending` / `AsyncBuffer` (losing in-flight orders). |

### Two-Layer Plan for Provably Crash-Resilient Production Deployments

#### Layer 1: Explicit Crash-Restart Formal Model in Lean (`CrashMachine`)
To let Lean's kernel verify crash resilience directly — rejecting any implementation that puts safety-critical state in volatile RAM — we introduce a **durable vs. volatile state split**:

```lean
inductive CrashEvent where
  | crash

/-- Integration machine with explicitly partitioned Durable vs. Volatile state. -/
structure CrashMachine (I O : Type) where
  Durable  : Type
  Volatile : Type
  initD    : Durable
  initV    : Volatile
  step     : Durable → Volatile → I → (Durable × Volatile) × List O

/-- Lift `CrashMachine` to a standard `Machine (I ⊕ CrashEvent) O`:
    every `.inr .crash` wipes `Volatile` back to `initV` while preserving `Durable`. -/
def CrashMachine.toMachine {I O : Type} (cm : CrashMachine I O) :
    Machine (I ⊕ CrashEvent) O where
  State := cm.Durable × cm.Volatile
  init  := (cm.initD, cm.initV)
  step  := fun (d, v) inp =>
    match inp with
    | .inl i      => cm.step d v i
    | .inr .crash => ((d, cm.initV), [])
```

With `CrashMachine.toMachine`, every existing compositional tool (`Invariant`, `OutputPred`, `Conserves`, `Bisim`) applies immediately over traces containing **arbitrary `.inr .crash` events at any step**:
- Putting `Aggregator.completed` in `Volatile` makes `no_double_receipt` **unprovable** (Lean rejects the build).
- Moving `Aggregator.completed` (and pending buffer / WAL) into `Durable` — and proving a verified state codec `deserialize (serialize d) = some d` — guarantees `no_double_receipt` and `conserves_order` across arbitrary crashes and restarts.

#### Layer 2: Resilient Production Runtime (Kafka + Connect + Deterministic Recovery)
Because every `Machine I O` is pure and deterministic (`Machine.runList_append`), pairing the compiled Lean binary with **Kafka** provides crash recovery with zero DB-specific drivers in Rust:

```text
Oracle / Postgres  ──► Kafka Connect (Debezium CDC / JDBC Source)
                                   │  Kafka Ingress Partition (ordered `List I`)
                                   ▼
                 Generic Rust + Lean Core (`pipeline_kafka`)
                 • 1 dedicated Lean actor per partition (scales horizontally)
                 • Durable state checkpointed to compacted changelog / RocksDB
                 • Kafka EOS transaction: consume + step + produce + offset commit
                                   │  Kafka Egress Topics (1 per Manifest port)
                                   ▼
Postgres / APIs    ◄── Kafka Connect (JDBC Sink / HTTP Sink)
```

### Concrete Implementation Roadmap

1. **Verified State Codec (`Integration/Compile/StateCodec.lean`):** Define `serialize : Durable → ByteArray`, `deserialize : ByteArray → Option Durable`, and prove `∀ d, deserialize (serialize d) = some d`; export `lean_pipeline_snapshot` / `lean_pipeline_restore` over the generic C ABI.
2. **Scalable Durable Store (`Std.HashMap` / Bounded Ledger):** Replace $O(n)$ `KVMap` in `Pipeline.lean` with `Std.HashMap` / `Std.TreeMap` (proved bisimilar via `Bisim` to the simple list spec) and add bounded/TTL retention policies for long-running partitions.
3. **`CrashMachine` & Crash-Tolerant Patterns (`Integration/Core/Crash.lean`):** Add `CrashMachine`, compositional `CrashConserves` lemmas, and crash-resilient proofs for `Aggregator` and `ScatterGather` under arbitrary `.crash` injections.
4. **Generic Kafka Runtime (`runtime/src/bin/pipeline_kafka.rs`):** One pipeline-agnostic `rdkafka` binary using Kafka Exactly-Once Semantics (EOS) + compacted state snapshots, keeping zero database drivers or per-pipeline logic in Rust.
