# Categorical Software Integration

## 1. Objective

Build a small, executable, formally verified framework for software integration based on **open dynamical systems over lenses and polynomial functors**.

Use Enterprise Integration Patterns (EIP) and Apache Camel as a benchmark corpus, not as the architecture. Rather than implementing a separate primitive for every named integration pattern, discover a small mathematical core from which these patterns can be derived compositionally.

The long-term goal is to specify integrations in Lean, prove properties of the composed systems, and execute them through a practical Rust runtime. The immediate goal is a minimal working Lean prototype that demonstrates the approach on representative integration patterns.

## 2. Design principles

- Pure functional semantics: component behavior, composition, and state transitions must be mathematical functions or explicitly defined relations. No hidden mutable state or I/O in the core.
- Closure under composition: a composed integration must itself be a component of the same kind.
- Typed interfaces: components expose interaction capabilities rather than prescribe global workflows.
- Explicit state and effects: queues, retries, failures, scheduling, time, and external services must be modeled explicitly when introduced.
- Compositional verification: prove reusable properties of composition operators and component families. Prove additional compatibility conditions and cross-component invariants where necessary.
- Separate semantics from infrastructure: networking, persistence, serialization, and execution belong to adapters or the runtime.
- Prefer derived constructions over additional primitives. Do not introduce a pattern-specific primitive just because it has a name in Camel.
- Start with the simplest useful model, and extend it only in response to concrete counterexamples or missing expressivity.

## 3. Mathematical foundation

### 3.1 Polynomial interfaces

A polynomial interface is a family of input types indexed by observable outputs:

$$
P(X)=\sum_{o\in O} X^{I(o)}.
$$

Here, $O$ is the type of positions (observations), and $I(o)$ is the type of directions (possible responses or inputs) at position $o$.

A starting Lean representation is:

```lean
structure Polynomial where
  Position : Type
  Direction : Position → Type

def Polynomial.eval (p : Polynomial) (X : Type) : Type :=
  Sigma (fun o : p.Position => p.Direction o → X)
```

The snippets in this document are design sketches. Make the actual definitions universe-correct, compile them, and adjust the API where necessary.

### 3.2 Open dynamical systems

A deterministic discrete-time system with interface $P$ is a coalgebra:

$$
c:S\longrightarrow P(S).
$$

Equivalently:

```lean
structure System (p : Polynomial) where
  State : Type
  observe : State → p.Position
  update : (s : State) → p.Direction (observe s) → State
```

Include initialization explicitly (for example, as a separate pointed system or an initial-state predicate). Distinguish the internal state, which may not be externally visible, from the observations exposed by the interface.

The observation/update separation is important: it gives an explicit causal interpretation to each logical step. A component receiving a message and producing a response may need separate steps or an explicit buffered state. Do not silently assume instantaneous feedback.

### 3.3 Lenses

A lens $P\to Q$ maps positions forward and directions backward:

```lean
structure Lens (p q : Polynomial) where
  forward : p.Position → q.Position
  backward : (o : p.Position) →
    q.Direction (forward o) → p.Direction o
```

A lens adapts a system's exposed interface. Given a system over $P$ and a lens $P\to Q$, construct a system over $Q$ with the same internal state.

Implement lens identity and composition, and prove the corresponding category laws using an appropriate extensional equality for dependent functions.

Do not confuse these lenses with conventional record get/put lenses; do not impose unrelated get-put laws on polynomial morphisms.

### 3.4 Parallel composition and wiring

Define the parallel tensor of interfaces:

$$
(P\otimes Q)(X)=\sum_{(o,p)\in O_P\times O_Q}
X^{I_P(o)\times I_Q(p)}.
$$

The tensor of two systems has product state, product observations, and componentwise updates.

A network of systems is assembled using tensor and a wiring lens:

$$
\operatorname{wire}(A\otimes B,\ell),\qquad
\ell:P_A\otimes P_B\to R.
$$

The wiring lens can inspect the exposed observations and choose coordinated component inputs in response to an external input. The result exposes interface $R$ and is itself a system.

Implement and prove the fundamental laws for tensor, reinterface/wiring, and their compatibility. State the associativity and unit laws up to the appropriate isomorphisms rather than assuming product types are definitionally equal.

Investigate sum/choice, idle inputs, serial message pipelines, and guarded feedback as derived constructions. Do not assume arbitrary feedback is well-defined or that lens composition alone is equivalent to connecting a producer to a consumer. Specify the timing and causality of each construction.

## 4. Initial execution model

Begin with a deterministic, synchronous logical-step model. Model asynchronous communication by introducing explicit queue components and scheduler inputs, not by introducing hidden concurrency into the mathematical core.

A recommended initial convention is to expose readiness and pending outputs as observations, and accept typed message-delivery, acknowledgement, or idle inputs as appropriate. Evaluate whether this convention makes wiring and proofs convenient before committing to it across the library.

Define finite executions (traces) from initial states under admissible input sequences. Make it possible to inspect observable messages and internal states in a pure simulator.

Be precise about:

- the distinction between an admissible input type and untrusted external input that must be validated;
- what counts as message creation, delivery, consumption, acknowledgement, and deliberate filtering;
- when logical steps are atomic and what happens when a component cannot progress;
- what properties hold for all schedules versus only fair or otherwise restricted schedules.

For the first milestone, assume finite messages, a reliable in-memory execution model, and no real external I/O. Do not claim production delivery guarantees under these assumptions.

## 5. Benchmark corpus: Enterprise Integration Patterns

Use the following public resources:

- Enterprise Integration Patterns, Gregor Hohpe and Bobby Woolf (2003): <https://www.enterpriseintegrationpatterns.com/patterns/messaging/>
- Apache Camel EIP catalogue: <https://camel.apache.org/components/4.18.x/eips/enterprise-integration-patterns.html> (use an available version and pin it in the corpus manifest).
- Apache Camel source and tests: <https://github.com/apache/camel>
- Nelson Niu and David Spivak, *Polynomial Functors: A Mathematical Theory of Interaction*: <https://arxiv.org/abs/2312.00990>
- David Spivak, *Poly: An Abundant Categorical Setting for Mode-Dependent Dynamics*: <https://arxiv.org/abs/2005.01894>

Extract semantics, not Camel's Java API or implementation architecture. Record source URLs, versions, configuration assumptions, and licenses. Avoid wholesale copying of book or documentation text; write independent normalized specifications.

### First six patterns

| Pattern | Candidate interpretation | Initial property to verify |
|---|---|---|
| Message Translator | Pure mapping between message types, lifted into a system | Output corresponds to the accepted input under the supplied mapping |
| Message Filter | Predicate-driven choice, including an explicit discarded outcome | Accepted messages satisfy the predicate; discarded messages are accounted for |
| Content-Based Router | Typed choice/coproduct and wiring | Exactly the selected branch receives the message in the exclusive-routing variant |
| Splitter | A decomposition function plus explicit handling of multiple outputs | Emitted fragments correspond to the decomposition, preserving required multiplicities |
| Aggregator | Stateful, correlation-keyed accumulation with a completion condition | Completed groups contain only their own correlated fragments; completion occurs at most once per group under the stated policy |
| Scatter-Gather | Parallel dispatch, correlated accumulation, and synchronization | A completed result contains the required responses belonging to the originating request |

These are initial hypotheses, not established categorical equivalences. Check the actual pattern definitions and select explicit variants (for example, exclusive routing, known fragment counts, all-responses aggregation). Record any semantics omitted by the prototype.

Use a shared message envelope or correlation-key abstraction only where needed. Do not require every pure message transformation to manipulate a heavyweight universal message type.

### Subsequent patterns

After the first six work, evaluate multicast, recipient list, message channels, resequencer, idempotent consumer, request-reply, retry, dead-letter channel, competing consumers, and dynamic router. Extend the corpus incrementally. Do not attempt to implement all of Camel at once.

## 6. Formal verification

Start with a generic inductive invariant theorem. For a system with initial-state predicate $Init$ and invariant $V$:

$$
\begin{aligned}
Init(s)&\Rightarrow V(s),\\
V(s)&\Rightarrow \forall i:I(\operatorname{observe}(s)),\;V(\operatorname{update}(s,i)).
\end{aligned}
$$

Prove that every reachable state satisfies $V$.

Then investigate reusable composition theorems:

- Interface adaptation preserves internal invariants already established for every admissible original input.
- The tensor of independently invariant-preserving systems preserves the conjunction of their invariants.
- For assumptions that restrict admissible environment behavior, wiring must discharge those assumptions.
- A relational invariant $R(s_A,s_B)$ over multiple components needs its own initialization and preservation argument; it does not follow automatically from local invariants.

Add trace-level properties where state invariants are insufficient. For example, message loss, duplicate delivery, ordering, and unauthorized disclosure are properties of observations or histories. Separate safety from liveness. A liveness theorem about eventual delivery requires progress assumptions such as scheduler fairness, service responsiveness, or bounded failures.

For the initial end-to-end example, prove correlation isolation and no duplicate completion, together with an appropriate accounting property for messages. Avoid claiming exactly-once effects at external services without an explicit failure and transactional model.

No `sorry`, `admit`, or new project-specific axioms in completed proofs. Keep unfinished obligations explicitly documented and out of the completed verification surface. Inspect theorem dependencies where appropriate.

## 7. Automated abstraction discovery

The agent should iteratively discover and refine the abstraction library instead of translating every Camel pattern directly into unrelated Lean code.

For each selected pattern:

1. Retrieve and pin the source specification and relevant tests.
2. Normalize its semantics into a small structured specification: interface, state, inputs, outputs, transition relation, assumptions, observable trace behavior, required properties, and examples.
3. Decompose the specification into candidate pure functions, stateful components, and wiring operations.
4. Attempt an implementation using the existing abstraction library.
5. If the implementation is repetitive or impossible, identify the missing reusable construction. Compare alternatives before extending the core.
6. Implement the pattern as a composition, prove its obligations, and run executable examples.
7. Record coverage, remaining gaps, and any abstractions that could be generalized or removed.

Use structural similarity, typed anti-unification, and LLM-assisted synthesis to propose reusable constructions as the corpus grows. Do not treat syntactic similarity as proof of semantic equivalence.

A possible research objective is minimum description length:

$$
\min_{\mathcal L}\left[C(\mathcal L)+\lambda\sum_{p\in\mathcal P}C(p\mid\mathcal L)\right]
$$

subject to the reconstructed patterns satisfying their independently stated specifications. Here $\mathcal L$ is the abstraction library and $\mathcal P$ the corpus. For now, use this as a design heuristic rather than implementing a sophisticated optimizer. Report primitive counts, reusable constructions, pattern-specific definitions, proof reuse, and unresolved semantics. Avoid optimizing line counts at the expense of clarity or correctness.

Eventually hold out a subset of patterns and measure whether the discovered library can express them without new primitives. This tests generalization rather than merely fitting the initial examples.

## 8. First end-to-end demonstration

Construct a small request-processing integration:

```text
                         ┌─ Service A ─┐
Request → Split / Dispatch             → Correlated Gather → Response
                         └─ Service B ─┘
```

Use pure deterministic service models initially. Support at least two concurrent logical requests with distinct correlation identifiers and an explicit scheduler that can interleave replies in different orders. A correlation key must uniquely identify an active request (or include an appropriate generation identifier).

The integration must be assembled from reusable components. Its exposed interface should be usable as a component in a larger integration without changing the core abstractions.

Demonstrate:

- a normal execution and an execution with replies arriving in a different order;
- that responses from distinct requests cannot be mixed;
- that repeated replies cannot produce a second completed response under the chosen duplicate-handling policy;
- that the composed integration can be simulated by the same generic interpreter as its constituent systems.

Keep negative examples: incorrect wiring, mismatched correlation identifiers, and incomplete groups. Use them to ensure that the specifications are meaningful rather than vacuous.

## 9. Runtime direction (later milestone)

Keep the Lean semantics executable from the start. Initially use a compiled Lean executable and a pure simulation harness. Do not build a custom Lean-to-Rust compiler as part of the first milestone.

Once the mathematical core is stable, explore:

- a narrow serialization boundary or Lean C FFI exposed to Rust;
- Rust adapters for HTTP, message brokers, clocks, and persistent queues;
- an explicit command/effect and response interface for external I/O;
- atomic persistence of state transitions and outgoing commands, with clearly modeled crash recovery;
- eventually, verified or validated Rust code generation if warranted.

The runtime should not contain integration-specific routing or business rules that bypass the verified core. The production guarantee is conditional on the runtime implementing the specified semantics; document the trusted computing base and any unverified adapter assumptions.

## 10. Suggested repository organization

```text
categorical-integration/
├── README.md
├── lean-toolchain
├── lakefile.toml
├── Integration/
│   ├── Core/             # Polynomial interfaces, lenses, coalgebras, laws
│   ├── Semantics/        # Initialization, traces, simulation, invariants
│   ├── Components/       # Reusable derived components
│   ├── Patterns/         # EIP instances and pattern-specific proofs
│   └── Examples/         # Composed executable integrations
├── Tests/                # Executable examples and regression tests
├── corpus/               # Source manifest and normalized specifications
├── docs/                 # Design, assumptions, decisions, coverage
├── candidates/           # Experimental alternatives; not production core
└── runtime/              # Rust integration, only when the core is ready
```

Adjust the layout if Lean tooling makes a different arrangement cleaner. Pin the toolchain and dependencies. Prefer a small dependency footprint, using Mathlib when its established abstractions or lemmas are genuinely useful. Investigate existing Lean implementations before duplicating substantial categorical infrastructure.

## 11. Instructions for the coding agent

Start by inspecting the repository and existing tools. If starting from an empty repository, initialize a minimal Lean 4 project. Write a concise design plan in `docs/` before implementation, including the chosen step semantics and why.

Implement in small, testable increments:

1. Polynomial interfaces, lens identity/composition, and their laws.
2. Open systems, initialization, parallel composition, interface adaptation, and a finite-trace simulator.
3. Generic invariant and composition lemmas.
4. An initial stateless pattern (Translator), then Filter and Router.
5. Explicit buffering and the Splitter/Aggregator components.
6. The composed Scatter-Gather demonstration and its proofs.
7. A coverage report and proposed next patterns based on actual limitations encountered.

Run `lake build` and the executable tests at each completed increment. Keep `docs/` synchronized with the implemented definitions, proof status, and known limitations. Place alternative semantics and unsuccessful designs in `candidates/`, documenting why they were not selected. Keep the core clean; do not accumulate speculative primitives or premature infrastructure.

### First milestone acceptance criteria

- Lean builds from a clean checkout with a pinned toolchain.
- The mathematical core and completed safety theorems contain no proof placeholders.
- All six initial patterns have explicit specifications, executable Lean implementations, and proofs of their scoped initial properties (or remaining gaps are clearly reported as incomplete).
- The Scatter-Gather example demonstrates actual composition, including interleaved requests and duplicate handling.
- The documentation distinguishes primitives from derived constructions and explains what is shared across patterns.
- The limitations of synchronous logical steps, in-memory execution, and external effects are explicit.

## 12. Research question

> Can a small algebra of typed open dynamical systems and their wiring express a broad range of enterprise integration patterns while enabling executable semantics, reusable correctness proofs, and correctness-preserving composition and optimization?

Treat Apache Camel as a corpus and benchmark. Treat the mathematical core as the hypothesis to test, not a conclusion to defend. If polynomial interfaces or lenses prove insufficient for a particular class of patterns, characterize the obstruction and investigate a principled extension before adding ad hoc constructs.
