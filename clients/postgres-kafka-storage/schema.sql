-- PostgreSQL 16 schema for the external Double-Entry Ledger storage client.
-- Consumes verified wire checkpoints from Kafka topic `ledger.storage.journal`
-- and persists journal entries, latest snapshot, and consumer offsets atomically.

CREATE TABLE IF NOT EXISTS ledger_journal (
    id              BIGSERIAL PRIMARY KEY,
    pipeline_id     TEXT NOT NULL,
    kafka_topic     TEXT NOT NULL,
    kafka_partition INTEGER NOT NULL DEFAULT 0,
    kafka_offset    BIGINT NOT NULL,
    kind            TEXT NOT NULL,
    total_money     BIGINT NOT NULL,
    pending_count   INTEGER NOT NULL,
    seen_count      INTEGER NOT NULL,
    checkpoint_wire JSONB NOT NULL,
    created_at      TIMESTAMPTZ NOT NULL DEFAULT NOW(),
    UNIQUE (kafka_topic, kafka_partition, kafka_offset)
);

CREATE TABLE IF NOT EXISTS ledger_checkpoints (
    pipeline_id     TEXT PRIMARY KEY,
    last_offset     BIGINT NOT NULL,
    total_money     BIGINT NOT NULL,
    pending_count   INTEGER NOT NULL,
    seen_count      INTEGER NOT NULL,
    checkpoint_wire JSONB NOT NULL,
    updated_at      TIMESTAMPTZ NOT NULL DEFAULT NOW()
);

CREATE TABLE IF NOT EXISTS kafka_consumer_offsets (
    topic            TEXT NOT NULL,
    partition_id     INTEGER NOT NULL,
    committed_offset BIGINT NOT NULL,
    updated_at       TIMESTAMPTZ NOT NULL DEFAULT NOW(),
    PRIMARY KEY (topic, partition_id)
);

-- Indexed account table for Tier-2 (`DbQuery -> DbResult`) SQL query pushdown.
CREATE TABLE IF NOT EXISTS ledger_accounts (
    account_id  BIGINT PRIMARY KEY,
    balance     BIGINT NOT NULL CHECK (balance >= 0),
    updated_at  TIMESTAMPTZ NOT NULL DEFAULT NOW()
);

CREATE INDEX IF NOT EXISTS idx_ledger_accounts_balance
    ON ledger_accounts (balance);

-- Initial pre-funded chart of accounts (175,000 cents = $1,750.00 total)
INSERT INTO ledger_accounts (account_id, balance) VALUES
    (0, 100000),  -- Treasury ($1,000.00)
    (1,  50000),  -- Alice    ($500.00)
    (2,  25000),  -- Bob      ($250.00)
    (3,      0)   -- Merchant ($0.00)
ON CONFLICT (account_id) DO NOTHING;

