#!/usr/bin/env python3
"""
External PostgreSQL + Kafka Storage Client for `double-entry-ledger`.

Architectural Principle:
  Storage is treated as an EXTERNAL CLIENT connected to the compiled Lean 4
  Rust server's TCP ports — zero database drivers or SQL code exist inside Lean.

Data Flow:
  1. Subscribes to Lean egress port `storageJournal` (e.g. :7464).
  2. Publishes every emitted wire checkpoint (`List Nat`) to Kafka topic
     `ledger.storage.journal`.
  3. Consumes `ledger.storage.journal` and commits:
       - INSERT INTO ledger_journal
       - UPSERT INTO ledger_checkpoints
       - UPSERT INTO kafka_consumer_offsets
     in ONE atomic SQL transaction (PostgreSQL via `psql`/psycopg, or SQLite).
  4. On process restart / recovery (`restore` action), loads the latest verified
     checkpoint from SQL, records recovery on Kafka topic `ledger.storage.restore`,
     and sends `{"cmd":"restore","checkpoint":[...]}` to Lean's ingress port.
"""

from __future__ import annotations

import argparse
import json
import os
import socket
import sqlite3
import subprocess
import sys
import threading
import time
import urllib.request
from pathlib import Path
from typing import Any, Callable, Optional


# ---------------------------------------------------------------------------
# Kafka Interface (Real Kafka/Redpanda OR Embedded File-Backed Topic Log)
# ---------------------------------------------------------------------------

class KafkaBus:
    """Minimal Kafka producer/consumer interface."""

    def produce(self, topic: str, key: str, value: dict[str, Any]) -> int:
        raise NotImplementedError

    def consume_from(self, topic: str, start_offset: int) -> list[tuple[int, str, dict[str, Any]]]:
        raise NotImplementedError


class FileKafkaBus(KafkaBus):
    """Append-only file-backed Kafka topic log (identical topic/offset semantics)."""

    def __init__(self, log_dir: Path) -> None:
        self.log_dir = log_dir
        self.log_dir.mkdir(parents=True, exist_ok=True)
        self._lock = threading.Lock()

    def _topic_path(self, topic: str) -> Path:
        safe = topic.replace("/", "_")
        return self.log_dir / f"{safe}.partition0.log"

    def produce(self, topic: str, key: str, value: dict[str, Any]) -> int:
        with self._lock:
            p = self._topic_path(topic)
            offset = 0
            if p.exists():
                with p.open("r", encoding="utf-8") as f:
                    offset = sum(1 for _ in f)
            rec = {"offset": offset, "key": key, "value": value, "ts": time.time()}
            with p.open("a", encoding="utf-8") as f:
                f.write(json.dumps(rec, separators=(",", ":")) + "\n")
                f.flush()
                os.fsync(f.fileno())
            return offset

    def consume_from(self, topic: str, start_offset: int) -> list[tuple[int, str, dict[str, Any]]]:
        with self._lock:
            p = self._topic_path(topic)
            if not p.exists():
                return []
            out: list[tuple[int, str, dict[str, Any]]] = []
            with p.open("r", encoding="utf-8") as f:
                for line in f:
                    if not line.strip():
                        continue
                    rec = json.loads(line)
                    if rec["offset"] >= start_offset:
                        out.append((rec["offset"], rec["key"], rec["value"]))
            return out


class RealKafkaBus(KafkaBus):
    """Real Kafka / Redpanda client (uses `kafka-python` if installed)."""

    def __init__(self, brokers: str) -> None:
        try:
            from kafka import KafkaConsumer, KafkaProducer, TopicPartition  # type: ignore
        except ImportError as exc:
            raise RuntimeError(
                "Install `kafka-python` (`pip install kafka-python`) to connect to real Kafka/Redpanda brokers."
            ) from exc
        self._TopicPartition = TopicPartition
        self._Consumer = KafkaConsumer
        self._brokers = brokers.split(",")
        self._producer = KafkaProducer(
            bootstrap_servers=self._brokers,
            key_serializer=lambda k: k.encode("utf-8"),
            value_serializer=lambda v: json.dumps(v).encode("utf-8"),
            acks="all",
        )

    def produce(self, topic: str, key: str, value: dict[str, Any]) -> int:
        fut = self._producer.send(topic, key=key, value=value)
        meta = fut.get(timeout=10)
        return int(meta.offset)

    def consume_from(self, topic: str, start_offset: int) -> list[tuple[int, str, dict[str, Any]]]:
        consumer = self._Consumer(
            bootstrap_servers=self._brokers,
            consumer_timeout_ms=500,
            value_deserializer=lambda b: json.loads(b.decode("utf-8")),
            key_deserializer=lambda b: b.decode("utf-8") if b else "",
        )
        tp = self._TopicPartition(topic, 0)
        consumer.assign([tp])
        consumer.seek(tp, start_offset)
        out: list[tuple[int, str, dict[str, Any]]] = []
        for msg in consumer:
            out.append((int(msg.offset), msg.key, msg.value))
        consumer.close()
        return out


# ---------------------------------------------------------------------------
# SQL Persistence Store (PostgreSQL via psql/psycopg OR SQLite)
# ---------------------------------------------------------------------------

class SqlStore:
    """Transactional SQL store for verified ledger checkpoints and Kafka offsets."""

    def commit_checkpoint(
        self,
        pipeline_id: str,
        topic: str,
        offset: int,
        payload: dict[str, Any],
    ) -> None:
        raise NotImplementedError

    def load_latest_checkpoint(self, pipeline_id: str) -> Optional[list[int]]:
        raise NotImplementedError

    def committed_offset(self, topic: str) -> int:
        raise NotImplementedError


class SqliteStore(SqlStore):
    """Zero-dependency SQLite store using the same transactional schema as PostgreSQL."""

    def __init__(self, db_path: Path) -> None:
        db_path.parent.mkdir(parents=True, exist_ok=True)
        self.conn = sqlite3.connect(str(db_path), check_same_thread=False)
        self._lock = threading.Lock()
        self._init_schema()

    def _init_schema(self) -> None:
        with self._lock, self.conn:
            self.conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS ledger_journal (
                    id              INTEGER PRIMARY KEY AUTOINCREMENT,
                    pipeline_id     TEXT NOT NULL,
                    kafka_topic     TEXT NOT NULL,
                    kafka_partition INTEGER NOT NULL DEFAULT 0,
                    kafka_offset    INTEGER NOT NULL,
                    kind            TEXT NOT NULL,
                    total_money     INTEGER NOT NULL,
                    pending_count   INTEGER NOT NULL,
                    seen_count      INTEGER NOT NULL,
                    checkpoint_wire TEXT NOT NULL,
                    UNIQUE (kafka_topic, kafka_partition, kafka_offset)
                );
                CREATE TABLE IF NOT EXISTS ledger_checkpoints (
                    pipeline_id     TEXT PRIMARY KEY,
                    last_offset     INTEGER NOT NULL,
                    total_money     INTEGER NOT NULL,
                    pending_count   INTEGER NOT NULL,
                    seen_count      INTEGER NOT NULL,
                    checkpoint_wire TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS kafka_consumer_offsets (
                    topic            TEXT NOT NULL,
                    partition_id     INTEGER NOT NULL,
                    committed_offset INTEGER NOT NULL,
                    PRIMARY KEY (topic, partition_id)
                );
                """
            )

    def commit_checkpoint(
        self,
        pipeline_id: str,
        topic: str,
        offset: int,
        payload: dict[str, Any],
    ) -> None:
        wire_json = json.dumps(payload["checkpoint"], separators=(",", ":"))
        with self._lock:
            cur = self.conn.cursor()
            cur.execute("BEGIN IMMEDIATE")
            try:
                cur.execute(
                    """
                    INSERT OR IGNORE INTO ledger_journal
                      (pipeline_id, kafka_topic, kafka_partition, kafka_offset, kind,
                       total_money, pending_count, seen_count, checkpoint_wire)
                    VALUES (?, ?, 0, ?, ?, ?, ?, ?, ?)
                    """,
                    (
                        pipeline_id,
                        topic,
                        offset,
                        payload.get("kind", "checkpoint"),
                        int(payload.get("totalMoney", 0)),
                        int(payload.get("pendingCount", 0)),
                        int(payload.get("seenCount", 0)),
                        wire_json,
                    ),
                )
                cur.execute(
                    """
                    INSERT INTO ledger_checkpoints
                      (pipeline_id, last_offset, total_money, pending_count, seen_count, checkpoint_wire)
                    VALUES (?, ?, ?, ?, ?, ?)
                    ON CONFLICT(pipeline_id) DO UPDATE SET
                      last_offset     = excluded.last_offset,
                      total_money     = excluded.total_money,
                      pending_count   = excluded.pending_count,
                      seen_count      = excluded.seen_count,
                      checkpoint_wire = excluded.checkpoint_wire
                    """,
                    (
                        pipeline_id,
                        offset,
                        int(payload.get("totalMoney", 0)),
                        int(payload.get("pendingCount", 0)),
                        int(payload.get("seenCount", 0)),
                        wire_json,
                    ),
                )
                cur.execute(
                    """
                    INSERT INTO kafka_consumer_offsets (topic, partition_id, committed_offset)
                    VALUES (?, 0, ?)
                    ON CONFLICT(topic, partition_id) DO UPDATE SET
                      committed_offset = excluded.committed_offset
                    """,
                    (topic, offset + 1),
                )
                cur.execute("COMMIT")
            except Exception:
                cur.execute("ROLLBACK")
                raise

    def load_latest_checkpoint(self, pipeline_id: str) -> Optional[list[int]]:
        with self._lock:
            row = self.conn.execute(
                "SELECT checkpoint_wire FROM ledger_checkpoints WHERE pipeline_id = ?",
                (pipeline_id,),
            ).fetchone()
            return json.loads(row[0]) if row else None

    def committed_offset(self, topic: str) -> int:
        with self._lock:
            row = self.conn.execute(
                "SELECT committed_offset FROM kafka_consumer_offsets WHERE topic = ? AND partition_id = 0",
                (topic,),
            ).fetchone()
            return int(row[0]) if row else 0


class PostgresStore(SqlStore):
    """PostgreSQL store using `psql` (zero extra Python driver dependencies)."""

    def __init__(self, dsn: str) -> None:
        self.dsn = dsn

    def _run_sql(self, sql: str) -> str:
        proc = subprocess.run(
            ["psql", self.dsn, "-v", "ON_ERROR_STOP=1", "-t", "-A", "-c", sql],
            capture_output=True,
            text=True,
            check=True,
        )
        return proc.stdout.strip()

    def commit_checkpoint(
        self,
        pipeline_id: str,
        topic: str,
        offset: int,
        payload: dict[str, Any],
    ) -> None:
        wire_json = json.dumps(payload["checkpoint"], separators=(",", ":"))
        pid = pipeline_id.replace("'", "''")
        tp = topic.replace("'", "''")
        kind = str(payload.get("kind", "checkpoint")).replace("'", "''")
        tm = int(payload.get("totalMoney", 0))
        pc = int(payload.get("pendingCount", 0))
        sc = int(payload.get("seenCount", 0))
        sql = f"""
        BEGIN;
        INSERT INTO ledger_journal
          (pipeline_id, kafka_topic, kafka_partition, kafka_offset, kind,
           total_money, pending_count, seen_count, checkpoint_wire)
        VALUES ('{pid}', '{tp}', 0, {offset}, '{kind}', {tm}, {pc}, {sc}, '{wire_json}'::jsonb)
        ON CONFLICT (kafka_topic, kafka_partition, kafka_offset) DO NOTHING;

        INSERT INTO ledger_checkpoints
          (pipeline_id, last_offset, total_money, pending_count, seen_count, checkpoint_wire, updated_at)
        VALUES ('{pid}', {offset}, {tm}, {pc}, {sc}, '{wire_json}'::jsonb, NOW())
        ON CONFLICT (pipeline_id) DO UPDATE SET
          last_offset     = EXCLUDED.last_offset,
          total_money     = EXCLUDED.total_money,
          pending_count   = EXCLUDED.pending_count,
          seen_count      = EXCLUDED.seen_count,
          checkpoint_wire = EXCLUDED.checkpoint_wire,
          updated_at      = NOW();

        INSERT INTO kafka_consumer_offsets (topic, partition_id, committed_offset, updated_at)
        VALUES ('{tp}', 0, {offset + 1}, NOW())
        ON CONFLICT (topic, partition_id) DO UPDATE SET
          committed_offset = EXCLUDED.committed_offset,
          updated_at       = NOW();
        COMMIT;
        """
        self._run_sql(sql)

    def load_latest_checkpoint(self, pipeline_id: str) -> Optional[list[int]]:
        pid = pipeline_id.replace("'", "''")
        out = self._run_sql(
            f"SELECT checkpoint_wire::text FROM ledger_checkpoints WHERE pipeline_id = '{pid}';"
        )
        return json.loads(out) if out else None

    def committed_offset(self, topic: str) -> int:
        tp = topic.replace("'", "''")
        out = self._run_sql(
            f"SELECT committed_offset FROM kafka_consumer_offsets WHERE topic = '{tp}' AND partition_id = 0;"
        )
        return int(out) if out else 0


# ---------------------------------------------------------------------------
# External Storage Client Bridging Lean TCP Ports <-> Kafka <-> SQL
# ---------------------------------------------------------------------------

JOURNAL_TOPIC = "ledger.storage.journal"
RESTORE_TOPIC = "ledger.storage.restore"


def send_ingress_cmd(ingress_port: int, payload: dict[str, Any]) -> dict[str, Any]:
    req = urllib.request.Request(
        f"http://127.0.0.1:{ingress_port}/step",
        data=json.dumps(payload).encode("utf-8"),
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=5) as resp:
        return json.loads(resp.read().decode("utf-8"))


class StorageBridgeClient:
    """Connects as a normal external client to Lean's `storageJournal` TCP port."""

    def __init__(
        self,
        pipeline_id: str,
        ingress_port: int,
        storage_egress_port: int,
        kafka: KafkaBus,
        store: SqlStore,
        on_persisted: Optional[Callable[[int, dict[str, Any]], None]] = None,
    ) -> None:
        self.pipeline_id = pipeline_id
        self.ingress_port = ingress_port
        self.storage_egress_port = storage_egress_port
        self.kafka = kafka
        self.store = store
        self.on_persisted = on_persisted
        self._stop = threading.Event()
        self._thread: Optional[threading.Thread] = None
        self.persisted_count = 0

    def restore_if_available(self) -> Optional[dict[str, Any]]:
        """On boot/restart, replay the latest SQL-persisted checkpoint back into Lean."""
        wire = self.store.load_latest_checkpoint(self.pipeline_id)
        if wire is None:
            return None
        self.kafka.produce(
            RESTORE_TOPIC,
            key=self.pipeline_id,
            value={"pipelineId": self.pipeline_id, "checkpoint": wire},
        )
        return send_ingress_cmd(
            self.ingress_port,
            {"cmd": "restore", "checkpoint": wire},
        )

    def start(self) -> None:
        self._stop.clear()
        self._thread = threading.Thread(target=self._run_loop, daemon=True)
        self._thread.start()

    def stop(self) -> None:
        self._stop.set()
        if self._thread:
            self._thread.join(timeout=3)

    def _run_loop(self) -> None:
        while not self._stop.is_set():
            try:
                sock = socket.create_connection(("127.0.0.1", self.storage_egress_port), timeout=2.0)
                sock.settimeout(0.5)
                buf = ""
                try:
                    while not self._stop.is_set():
                        try:
                            chunk = sock.recv(65536)
                            if not chunk:
                                break
                            buf += chunk.decode("utf-8")
                            while "\n" in buf:
                                line, buf = buf.split("\n", 1)
                                line = line.strip()
                                if not line:
                                    continue
                                self._handle_egress_frame(json.loads(line))
                        except socket.timeout:
                            continue
                finally:
                    sock.close()
            except OSError:
                time.sleep(0.15)

    def _handle_egress_frame(self, frame: dict[str, Any]) -> None:
        payload = frame.get("payload", {})
        if payload.get("kind") != "checkpoint":
            return
        # 1. Produce wire checkpoint to Kafka topic
        offset = self.kafka.produce(JOURNAL_TOPIC, key=self.pipeline_id, value=payload)
        # 2. Consume & atomically persist to SQL alongside Kafka offset
        start_off = self.store.committed_offset(JOURNAL_TOPIC)
        for off, _k, val in self.kafka.consume_from(JOURNAL_TOPIC, start_off):
            self.store.commit_checkpoint(self.pipeline_id, JOURNAL_TOPIC, off, val)
            self.persisted_count += 1
            if self.on_persisted:
                self.on_persisted(off, val)


def main() -> None:
    ap = argparse.ArgumentParser(description="External Postgres + Kafka storage client for Lean Double-Entry Ledger")
    ap.add_argument("--pipeline", default="double-entry-ledger")
    ap.add_argument("--ingress-port", type=int, default=7460)
    ap.add_argument("--storage-port", type=int, default=7464, help="Lean `storageJournal` egress TCP port")
    ap.add_argument("--pg-dsn", default="", help="PostgreSQL DSN (e.g. postgresql://ledger:ledger_dev_password@127.0.0.1:5432/ledger)")
    ap.add_argument("--sqlite-path", default="/tmp/lean-ledger/ledger.db")
    ap.add_argument("--kafka-brokers", default="", help="Real Kafka/Redpanda brokers (e.g. 127.0.0.1:19092)")
    ap.add_argument("--kafka-log-dir", default="/tmp/lean-ledger/kafka-topics")
    ap.add_argument("--restore-on-start", action="store_true")
    args = ap.parse_args()

    kafka: KafkaBus = RealKafkaBus(args.kafka_brokers) if args.kafka_brokers else FileKafkaBus(Path(args.kafka_log_dir))
    store: SqlStore = PostgresStore(args.pg_dsn) if args.pg_dsn else SqliteStore(Path(args.sqlite_path))

    def on_saved(off: int, val: dict[str, Any]) -> None:
        print(
            f"[storage-client] committed kafka offset={off} -> SQL "
            f"(totalMoney={val.get('totalMoney')}, pending={val.get('pendingCount')}, seen={val.get('seenCount')})",
            flush=True,
        )

    client = StorageBridgeClient(
        pipeline_id=args.pipeline,
        ingress_port=args.ingress_port,
        storage_egress_port=args.storage_port,
        kafka=kafka,
        store=store,
        on_persisted=on_saved,
    )

    if args.restore_on_start:
        resp = client.restore_if_available()
        print(f"[storage-client] restore-on-start response: {resp}", flush=True)

    client.start()
    print(
        f"[storage-client] listening on Lean storageJournal :127.0.0.1:{args.storage_port} "
        f"(Kafka={'Redpanda/Kafka' if args.kafka_brokers else args.kafka_log_dir}, "
        f"SQL={'PostgreSQL' if args.pg_dsn else args.sqlite_path})",
        flush=True,
    )
    try:
        while True:
            time.sleep(1.0)
    except KeyboardInterrupt:
        client.stop()


if __name__ == "__main__":
    main()
