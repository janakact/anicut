# React Ledger Client (Connected via Aklivity Zilla)

Standalone React + TypeScript frontend talking directly to **Aklivity Zilla** (`clients/zilla-gateway/zilla.yaml`) — zero custom BFF code:

- `POST http://127.0.0.1:7114/api/commands` → Kafka `ledger.commands` (`http-kafka`)
- `GET  http://127.0.0.1:7114/api/events`   ← Kafka `ledger.events` (`sse-kafka` live stream)

## Run the Full Stack

```bash
# 1. Start PostgreSQL 16 + Redpanda (Kafka) + Zilla (:7114)
docker compose -f clients/postgres-kafka-storage/docker-compose.yml up -d

# 2. Start compiled Lean 4 + Rust `db-backed-ledger` (zero DB code inside Lean)
./runtime/target/release/pipeline_server --pipeline db-backed-ledger --base-port 7470

# 3. Start the Kafka <-> Lean <-> PostgreSQL bridge
python3 clients/postgres-kafka-storage/kafka_ledger_bridge.py \
  --base-port 7470 \
  --kafka-brokers 127.0.0.1:19092 \
  --pg-dsn postgresql://ledger:ledger_dev_password@127.0.0.1:5432/ledger

# 4. Run the React frontend (Vite on http://localhost:5173)
cd clients/react-ledger-app
npm install
npm run dev
```

Override the Zilla endpoint with `VITE_ZILLA_URL=http://your-zilla-host:7114`.
