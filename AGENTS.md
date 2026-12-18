# Spec-Locked Agent Workflow (`AGENTS.md`)

This repository uses a **human-locked specification / agent-editable implementation & proof** architecture.

## Hard Rules for AI Coding Agents

1. **NEVER modify frozen specification files without explicit human approval:**
   - `Examples/*/Spec.lean` (or any downstream `*/Spec.lean`)
   - `Examples/CheckSpecs.lean`
   - `scripts/verify_specs.sh`
   - `.github/CODEOWNERS`
2. **NEVER weaken theorems or introduce `sorry`, `admit`, or custom `axiom` declarations.**
3. **You MAY freely create, optimize, and refactor:**
   - `Pipeline.lean` (EIP composition and pure business logic)
   - `Proofs.lean` (lemmas and theorem proofs discharging every field of the `Verified*` contract in `Spec.lean`)
   - `Manifest.lean` (single-source schema, topology IR, and `kernelTheorem%` metadata)

## Required Verification Gate Before Submitting Changes

```bash
./scripts/verify_specs.sh
lake build Integration:static Examples:static
cargo test --manifest-path runtime/Cargo.toml -- --test-threads=1
```

All three commands must exit with code `0` and zero `sorry` / non-standard axiom warnings.
