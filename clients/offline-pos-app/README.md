# Anicut Offline-First POS Reference Client

Standalone React + TypeScript PWA demonstrating separated client/server verified execution:

- **Generated Pure Kernel (`src/generated/posKernel.ts`):** Emitted directly from Lean 4 (`lake exe anicut-emit ts clients/offline-pos-app/src/generated/posKernel.ts`) with exact Lean integer pricing, role guards, and stock rebase math.
- **Offline Outbox (`src/outbox.ts`):** Persists unacknowledged causal `EventEnvelope` commands in IndexedDB while offline.
- **Multi-Tenant HTTP/SSE Sync:** Connects to `pipeline_server --pipeline offline-pos-sync --base-port 7200` via `POST /sync/push` and `GET /sync/stream?tenant=<id>`.

## Run Locally

```bash
# 1. Start the verified multi-tenant Rust server
cargo run --manifest-path runtime/Cargo.toml --bin pipeline_server -- --pipeline offline-pos-sync --base-port 7200

# 2. Start the offline-first POS PWA
cd clients/offline-pos-app
npm install
npm run dev
```
