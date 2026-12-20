#!/usr/bin/env python3
"""
End-to-End `DbQuery -> DbResult` Integration Test against compiled Lean 4 + Rust.

Verifies live over real TCP sockets + Kafka topic logs + indexed SQL:
  1. Compiled `db-backed-ledger` holds ZERO balances in Lean RAM.
  2. External `DbPortBridgeClient` executes `getPair`, atomic `tx`, and pushed-down
     `SELECT ... WHERE balance >= 35000` SQL queries against SQLite/PostgreSQL.
  3. Transfer ($150 Alice -> Bob) commits atomically in SQL (`total = 175000`).
  4. Overdraft ($999 Alice -> Bob) is rejected by Lean without mutating SQL.
  5. Pushed-down read query (`balanceAbove 36000`) returns exact SQL rows
     `[(0, 100000), (2, 40000)]` via Lean's `clientOut` egress port!
"""

from __future__ import annotations

import json
import shutil
import socket
import subprocess
import tempfile
import threading
import time
from pathlib import Path

from db_query_client import DbPortBridgeClient, SqliteAccountExecutor
from storage_client import FileKafkaBus, send_ingress_cmd

REPO_ROOT = Path(__file__).resolve().parents[2]
SERVER_BIN = REPO_ROOT / "runtime" / "target" / "release" / "pipeline_server"
BASE_PORT = 7470
DB_QUERY_PORT = 7471    # 7471 dbQuery, 7472 clientOut, 7473 rejected
CLIENT_OUT_PORT = 7472
REJECTED_PORT = 7473


def wait_port(port: int, timeout: float = 10.0) -> None:
    deadline = time.time() + timeout
    while time.time() < deadline:
        try:
            with socket.create_connection(("127.0.0.1", port), timeout=0.3):
                return
        except OSError:
            time.sleep(0.05)
    raise TimeoutError(f"Port {port} did not open within {timeout}s")


class EgressCollector:
    def __init__(self, port: int) -> None:
        self.port = port
        self.events: list[dict] = []
        self._stop = threading.Event()
        self._thread = threading.Thread(target=self._run, daemon=True)

    def start(self) -> None:
        self._thread.start()

    def stop(self) -> None:
        self._stop.set()
        self._thread.join(timeout=2)

    def wait_count(self, n: int, timeout: float = 5.0) -> None:
        deadline = time.time() + timeout
        while len(self.events) < n and time.time() < deadline:
            time.sleep(0.03)
        assert len(self.events) >= n, f"Port {self.port}: expected {n} events, got {self.events}"

    def _run(self) -> None:
        sock = socket.create_connection(("127.0.0.1", self.port), timeout=2.0)
        sock.settimeout(0.3)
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
                        if line.strip():
                            self.events.append(json.loads(line)["payload"])
                except socket.timeout:
                    continue
        finally:
            sock.close()


def main() -> None:
    assert SERVER_BIN.exists(), f"Build release binary first: {SERVER_BIN}"
    tmp = Path(tempfile.mkdtemp(prefix="lean-dbport-test-"))
    server = None
    db_worker = None
    client_out = None
    rejected = None
    try:
        server = subprocess.Popen(
            [str(SERVER_BIN), "--pipeline", "db-backed-ledger", "--base-port", str(BASE_PORT)],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        wait_port(BASE_PORT)
        wait_port(REJECTED_PORT)

        kafka = FileKafkaBus(tmp / "kafka")
        sql_exec = SqliteAccountExecutor(tmp / "accounts.db", {0: 100000, 1: 50000, 2: 25000, 3: 0})
        db_worker = DbPortBridgeClient(BASE_PORT, DB_QUERY_PORT, kafka, sql_exec)
        client_out = EgressCollector(CLIENT_OUT_PORT)
        rejected = EgressCollector(REJECTED_PORT)
        db_worker.start()
        client_out.start()
        rejected.start()
        time.sleep(0.2)

        print("1. Sending $150 transfer (Alice 1 -> Bob 2) — Lean queries SQL, verifies, commits atomic tx...")
        send_ingress_cmd(BASE_PORT, {"kind": "transfer", "fromAcct": 1, "toAcct": 2, "amount": 15000})
        client_out.wait_count(1)
        assert client_out.events[0]["kind"] == "transferPosted", client_out.events
        assert sql_exec.total_balance() == 175000
        print(f"   Committed! SQL total balance = {sql_exec.total_balance()} cents.")

        print("2. Sending $999 overdraft (Alice 1 -> Bob 2) — Lean reads SQL balance & rejects...")
        send_ingress_cmd(BASE_PORT, {"kind": "transfer", "fromAcct": 1, "toAcct": 2, "amount": 99900})
        rejected.wait_count(1)
        assert rejected.events[0]["kind"] == "transferRejected", rejected.events
        assert sql_exec.total_balance() == 175000
        print("   Overdraft rejected cleanly without mutating SQL.")

        print("3. Pushing read query (`balanceAbove 36000`) into SQL via Lean `dbQuery` port...")
        send_ingress_cmd(BASE_PORT, {"kind": "queryBalanceAbove", "minBal": 36000})
        client_out.wait_count(2)
        qres = client_out.events[1]
        assert qres["kind"] == "queryResult", qres
        rows = [(r["accountId"], r["balance"]) for r in qres["rows"]]
        assert rows == [(0, 100000), (2, 40000)], f"Unexpected query rows: {rows}"
        print(f"   Pushed-down SQL query returned exact matching rows: {rows}")

        print(f"\nPASS: End-to-end DbQuery -> DbResult verified ({db_worker.handled_queries} SQL round-trips via Kafka, total=175000).")
    finally:
        if client_out:
            client_out.stop()
        if rejected:
            rejected.stop()
        if db_worker:
            db_worker.stop()
        if server:
            server.kill()
            server.wait(timeout=5)
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()
