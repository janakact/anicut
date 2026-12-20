# External PostgreSQL + Kafka Storage Client

Storage is treated strictly as an **external client** connected to the compiled Lean 4 + Rust `pipeline_server` — there is no database driver or SQL model inside Lean or `runtime/`.

## How It Works

1. The compiled `double-entry-ledger` pipeline emits a verified lossless wire checkpoint (`List Nat`, proved via `ledgerWire_roundtrip`) on TCP egress port `storageJournal`.
2. `storage_client.py` subscribes to `storageJournal`, produces each checkpoint to Kafka topic `ledger.storage.journal`, and atomically commits `(ledger_journal INSERT + ledger_checkpoints UPSERT + kafka_consumer_offsets UPSERT)` in a single PostgreSQL transaction.
3. On unexpected shutdown (`SIGKILL`) and restart, the client reads the latest checkpoint from PostgreSQL, publishes a recovery record to `ledger.storage.restore`, and posts `{"cmd":"restore","checkpoint":[...]}` back to the new Lean process, where Lean's sound `checkLedgerState` validator verifies invariants before resuming.

## Run With Docker PostgreSQL 16 + Redpanda (Kafka)

```bash
# 1. Start PostgreSQL 16 (with schema.sql auto-loaded) + Redpanda (Kafka on :19092)
docker compose -f clients/postgres-kafka-storage/docker-compose.yml up -d

# 2. Start the compiled Lean 4 + Rust ledger server (ingress :7460, storageJournal :7464)
./runtime/target/release/pipeline_server --pipeline double-entry-ledger --base-port 7460

# 3. Start the external PostgreSQL + Kafka storage client
python3 clients/postgres-kafka-storage/storage_client.py \
  --ingress-port 7460 --storage-port 7464 \
  --kafka-brokers 127.0.0.1:19092 \
  --pg-dsn postgresql://ledger:ledger_dev_password@127.0.0.1:5432/ledger \
  --restore-on-start
```

## Run the Automated OS `SIGKILL` Crash-Recovery Test (Zero-Dependency)

```bash
python3 clients/postgres-kafka-storage/test_crash_recovery.py
```
