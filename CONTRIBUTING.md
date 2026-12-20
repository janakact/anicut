# Contributing

Contributions are welcome — new EIP patterns, core lemmas, verified examples, or external client connectors.

## Rules

1. **No `sorry`, `admit`, or custom `axiom` declarations.**
2. **Respect frozen specifications:** do not modify existing `Examples/*/Spec.lean`, `Examples/CheckSpecs.lean`, `scripts/verify_specs.sh`, or `.github/CODEOWNERS` without explicit maintainer review (see [AGENTS.md](AGENTS.md)).
3. **Keep `Integration/` dependency-free** and keep `runtime/` pipeline-agnostic (no domain-specific Rust or HTML code).

## Verification Gate

Run these checks locally before opening a pull request:

```bash
./scripts/verify_specs.sh
lake build Integration:static Examples:static
cargo test --manifest-path runtime/Cargo.toml -- --test-threads=1
python3 clients/postgres-kafka-storage/test_crash_recovery.py
python3 clients/postgres-kafka-storage/test_db_port.py
```

By contributing, you agree that your contributions will be licensed under [Apache-2.0](LICENSE).
