#!/usr/bin/env python3
"""
Kafka <-> Compiled Lean 4 + Rust `db-backed-ledger` <-> PostgreSQL Bridge.

Wires Zilla's Kafka topics (`ledger.commands` / `ledger.events`) to the compiled
Lean 4 + Rust `pipeline_server --pipeline db-backed-ledger` AND runs the external
`DbPortBridgeClient` (`dbQuery` -> PostgreSQL SQL -> `DbResult` -> Lean):

  React -> Zilla (:7114)
    POST /api/commands -> Kafka `ledger.commands` -> Lean Ingress (:7470)
    Lean `dbQuery` (:7471) -> PostgreSQL `ledger_accounts` -> Lean Ingress (:7470)
    Lean `clientOut` (:7472) & `rejected` (:7473) -> Kafka `ledger.events`
    -> Zilla SSE `GET /api/events` -> React!
"""

from __future__ import annotations

import argparse
import json
import socket
import threading
import time
from pathlib import Path
from typing import Any

from db_query_client import (
    AccountSqlExecutor,
    DbPortBridgeClient,
    PostgresAccountExecutor,
    SqliteAccountExecutor,
)
from storage_client import FileKafkaBus, KafkaBus, RealKafkaBus, send_ingress_cmd

COMMANDS_TOPIC = "ledger.commands"
EVENTS_TOPIC = "ledger.events"


def start_egress_to_kafka(
    egress_port: int,
    port_name: str,
    kafka: KafkaBus,
    stop_evt: threading.Event,
) -> threading.Thread:
    def _run() -> None:
        while not stop_evt.is_set():
            try:
                sock = socket.create_connection(("127.0.0.1", egress_port), timeout=2.0)
                sock.settimeout(0.5)
                buf = ""
                try:
                    while not stop_evt.is_set():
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
                                frame = json.loads(line)
                                event = {
                                    "port": port_name,
                                    "seq": frame.get("seq"),
                                    "leanUs": frame.get("leanUs"),
                                    "ts": int(time.time() * 1000),
                                    "payload": frame.get("payload", {}),
                                }
                                kafka.produce(EVENTS_TOPIC, port_name, event)
                        except socket.timeout:
                            continue
                finally:
                    sock.close()
            except OSError:
                time.sleep(0.2)

    t = threading.Thread(target=_run, daemon=True)
    t.start()
    return t


def start_commands_consumer(
    brokers: str,
    ingress_port: int,
    stop_evt: threading.Event,
) -> threading.Thread:
    def _run() -> None:
        from kafka import KafkaConsumer  # type: ignore

        consumer = KafkaConsumer(
            COMMANDS_TOPIC,
            bootstrap_servers=brokers.split(","),
            group_id="lean-db-ledger-bridge",
            auto_offset_reset="latest",
            value_deserializer=lambda b: json.loads(b.decode("utf-8")),
        )
        try:
            while not stop_evt.is_set():
                batches = consumer.poll(timeout_ms=300)
                for _tp, msgs in batches.items():
                    for msg in msgs:
                        try:
                            send_ingress_cmd(ingress_port, msg.value)
                        except Exception as exc:
                            print(f"[kafka-bridge] command error: {exc}", flush=True)
        finally:
            consumer.close()

    t = threading.Thread(target=_run, daemon=True)
    t.start()
    return t


def main() -> None:
    ap = argparse.ArgumentParser(description="Kafka + PostgreSQL bridge for Zilla <-> Lean db-backed-ledger")
    ap.add_argument("--base-port", type=int, default=7470, help="Lean pipeline_server base port (ingress=base, dbQuery=base+1, clientOut=base+2, rejected=base+3)")
    ap.add_argument("--kafka-brokers", default="127.0.0.1:19092", help="Kafka/Redpanda bootstrap servers")
    ap.add_argument("--pg-dsn", default="postgresql://ledger:ledger_dev_password@127.0.0.1:5432/ledger", help="PostgreSQL DSN (leave empty to use SQLite)")
    ap.add_argument("--sqlite-path", default="/tmp/lean-ledger/accounts.db")
    args = ap.parse_args()

    ingress_port = args.base_port
    db_query_port = args.base_port + 1
    client_out_port = args.base_port + 2
    rejected_port = args.base_port + 3

    kafka: KafkaBus = RealKafkaBus(args.kafka_brokers) if args.kafka_brokers else FileKafkaBus(Path("/tmp/lean-ledger/kafka"))
    executor: AccountSqlExecutor = (
        PostgresAccountExecutor(args.pg_dsn)
        if args.pg_dsn
        else SqliteAccountExecutor(Path(args.sqlite_path), {0: 100000, 1: 50000, 2: 25000, 3: 0})
    )

    stop_evt = threading.Event()
    db_worker = DbPortBridgeClient(ingress_port, db_query_port, kafka, executor)
    db_worker.start()

    start_egress_to_kafka(client_out_port, "clientOut", kafka, stop_evt)
    start_egress_to_kafka(rejected_port, "rejected", kafka, stop_evt)
    if args.kafka_brokers:
        start_commands_consumer(args.kafka_brokers, ingress_port, stop_evt)

    print(
        f"[kafka-bridge] READY: Zilla Kafka ({args.kafka_brokers}) <-> Lean db-backed-ledger (:{ingress_port}) <-> SQL",
        flush=True,
    )
    try:
        while True:
            time.sleep(1.0)
    except KeyboardInterrupt:
        stop_evt.set()
        db_worker.stop()


if __name__ == "__main__":
    main()
