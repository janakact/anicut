#!/usr/bin/env python3
"""
External PostgreSQL + Kafka `DbQuery -> DbResult` Worker for `db-backed-ledger`.

Implements the external side of `Integration.Core.DbPort` (`TrustedDb`):
  1. Subscribes to Lean egress port `dbQuery` (e.g. :7471).
  2. Logs each typed query on Kafka topic `ledger.db.queries`.
  3. Executes indexed SQL in PostgreSQL (or SQLite for zero-dep local tests):
       - `get`     -> SELECT balance FROM ledger_accounts WHERE account_id = ?
       - `getPair` -> SELECT account_id, balance FROM ledger_accounts WHERE account_id IN (?, ?)
       - `tx`      -> BEGIN; INSERT/UPDATE ...; COMMIT; (atomic!)
       - `query`   -> SELECT account_id, balance FROM ledger_accounts WHERE balance >= ?
  4. Publishes the reply on Kafka topic `ledger.db.results` and posts the typed
     `DbResult` JSON back to Lean's ingress port (`POST /step`).
"""

from __future__ import annotations

import json
import socket
import sqlite3
import subprocess
import threading
import time
from pathlib import Path
from typing import Any, Optional

from storage_client import FileKafkaBus, KafkaBus, send_ingress_cmd

DB_QUERY_TOPIC = "ledger.db.queries"
DB_RESULT_TOPIC = "ledger.db.results"


class AccountSqlExecutor:
    """Executes `DbQuery` operations faithfully against SQL (satisfies `TrustedDb`)."""

    def exec_query(self, payload: dict[str, Any]) -> dict[str, Any]:
        raise NotImplementedError


class SqliteAccountExecutor(AccountSqlExecutor):
    """Transactional SQLite executor matching PostgreSQL's `ledger_accounts` schema."""

    def __init__(self, db_path: Path, seed: dict[int, int]) -> None:
        db_path.parent.mkdir(parents=True, exist_ok=True)
        self.conn = sqlite3.connect(str(db_path), check_same_thread=False)
        self._lock = threading.Lock()
        with self._lock, self.conn:
            self.conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS ledger_accounts (
                    account_id INTEGER PRIMARY KEY,
                    balance    INTEGER NOT NULL CHECK (balance >= 0)
                );
                CREATE INDEX IF NOT EXISTS idx_ledger_accounts_balance
                    ON ledger_accounts (balance);
                """
            )
            for k, v in seed.items():
                self.conn.execute(
                    "INSERT OR REPLACE INTO ledger_accounts (account_id, balance) VALUES (?, ?)",
                    (k, v),
                )

    def exec_query(self, payload: dict[str, Any]) -> dict[str, Any]:
        op = payload.get("op")
        with self._lock:
            if op == "get":
                aid = int(payload["accountId"])
                row = self.conn.execute(
                    "SELECT balance FROM ledger_accounts WHERE account_id = ?", (aid,)
                ).fetchone()
                return {"kind": "dbFound", "val": int(row[0])} if row else {"kind": "dbFound"}

            if op == "getPair":
                k1, k2 = int(payload["k1"]), int(payload["k2"])
                rows = dict(
                    self.conn.execute(
                        "SELECT account_id, balance FROM ledger_accounts WHERE account_id IN (?, ?)",
                        (k1, k2),
                    ).fetchall()
                )
                resp: dict[str, Any] = {"kind": "dbFoundPair"}
                if k1 in rows:
                    resp["b1"] = int(rows[k1])
                if k2 in rows:
                    resp["b2"] = int(rows[k2])
                return resp

            if op == "tx":
                cur = self.conn.cursor()
                cur.execute("BEGIN IMMEDIATE")
                try:
                    for item in payload.get("ops", []):
                        if item.get("op") == "put":
                            cur.execute(
                                """
                                INSERT INTO ledger_accounts (account_id, balance) VALUES (?, ?)
                                ON CONFLICT(account_id) DO UPDATE SET balance = excluded.balance
                                """,
                                (int(item["accountId"]), int(item["balance"])),
                            )
                    cur.execute("COMMIT")
                    return {"kind": "dbCommitted", "ok": True}
                except Exception:
                    cur.execute("ROLLBACK")
                    return {"kind": "dbCommitted", "ok": False}

            if op == "query":
                q = payload.get("query", {})
                qtype = q.get("type")
                if qtype == "balanceAbove":
                    min_bal = int(q["minBal"])
                    rows = self.conn.execute(
                        "SELECT account_id, balance FROM ledger_accounts WHERE balance >= ? ORDER BY account_id",
                        (min_bal,),
                    ).fetchall()
                else:
                    rows = self.conn.execute(
                        "SELECT account_id, balance FROM ledger_accounts ORDER BY account_id"
                    ).fetchall()
                return {"kind": "dbRows", "rows": [[int(k), int(v)] for k, v in rows]}

            raise ValueError(f"Unsupported DbQuery op: {op}")

    def total_balance(self) -> int:
        with self._lock:
            row = self.conn.execute("SELECT COALESCE(SUM(balance), 0) FROM ledger_accounts").fetchone()
            return int(row[0])


class PostgresAccountExecutor(AccountSqlExecutor):
    """PostgreSQL executor using `psql` for indexed SQL query pushdown and atomic tx."""

    def __init__(self, dsn: str) -> None:
        self.dsn = dsn

    def _run_sql(self, sql: str) -> str:
        proc = subprocess.run(
            ["psql", self.dsn, "-v", "ON_ERROR_STOP=1", "-t", "-A", "-F", ",", "-c", sql],
            capture_output=True,
            text=True,
            check=True,
        )
        return proc.stdout.strip()

    def exec_query(self, payload: dict[str, Any]) -> dict[str, Any]:
        op = payload.get("op")
        if op == "get":
            aid = int(payload["accountId"])
            out = self._run_sql(f"SELECT balance FROM ledger_accounts WHERE account_id = {aid};")
            return {"kind": "dbFound", "val": int(out)} if out else {"kind": "dbFound"}
        if op == "getPair":
            k1, k2 = int(payload["k1"]), int(payload["k2"])
            out = self._run_sql(
                f"SELECT account_id, balance FROM ledger_accounts WHERE account_id IN ({k1}, {k2});"
            )
            found: dict[int, int] = {}
            for line in out.splitlines():
                if "," in line:
                    a, b = line.split(",", 1)
                    found[int(a)] = int(b)
            resp: dict[str, Any] = {"kind": "dbFoundPair"}
            if k1 in found:
                resp["b1"] = found[k1]
            if k2 in found:
                resp["b2"] = found[k2]
            return resp
        if op == "tx":
            stmts = ["BEGIN;"]
            for item in payload.get("ops", []):
                if item.get("op") == "put":
                    aid, bal = int(item["accountId"]), int(item["balance"])
                    stmts.append(
                        f"INSERT INTO ledger_accounts (account_id, balance) VALUES ({aid}, {bal}) "
                        f"ON CONFLICT(account_id) DO UPDATE SET balance = EXCLUDED.balance, updated_at = NOW();"
                    )
            stmts.append("COMMIT;")
            try:
                self._run_sql("\n".join(stmts))
                return {"kind": "dbCommitted", "ok": True}
            except subprocess.CalledProcessError:
                return {"kind": "dbCommitted", "ok": False}
        if op == "query":
            q = payload.get("query", {})
            if q.get("type") == "balanceAbove":
                min_bal = int(q["minBal"])
                out = self._run_sql(
                    f"SELECT account_id, balance FROM ledger_accounts WHERE balance >= {min_bal} ORDER BY account_id;"
                )
            else:
                out = self._run_sql(
                    "SELECT account_id, balance FROM ledger_accounts ORDER BY account_id;"
                )
            rows = []
            for line in out.splitlines():
                if "," in line:
                    a, b = line.split(",", 1)
                    rows.append([int(a), int(b)])
            return {"kind": "dbRows", "rows": rows}
        raise ValueError(f"Unsupported DbQuery op: {op}")


class DbPortBridgeClient:
    """External client bridging Lean's `dbQuery` egress port <-> Kafka <-> SQL <-> Lean ingress."""

    def __init__(
        self,
        ingress_port: int,
        db_query_egress_port: int,
        kafka: KafkaBus,
        executor: AccountSqlExecutor,
    ) -> None:
        self.ingress_port = ingress_port
        self.db_query_egress_port = db_query_egress_port
        self.kafka = kafka
        self.executor = executor
        self._stop = threading.Event()
        self._thread: Optional[threading.Thread] = None
        self.handled_queries = 0

    def start(self) -> None:
        self._stop.clear()
        self._thread = threading.Thread(target=self._loop, daemon=True)
        self._thread.start()

    def stop(self) -> None:
        self._stop.set()
        if self._thread:
            self._thread.join(timeout=3)

    def _loop(self) -> None:
        while not self._stop.is_set():
            try:
                sock = socket.create_connection(("127.0.0.1", self.db_query_egress_port), timeout=2.0)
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
                                frame = json.loads(line)
                                payload = frame.get("payload", {})
                                self.kafka.produce(DB_QUERY_TOPIC, "db-backed-ledger", payload)
                                result_cmd = self.executor.exec_query(payload)
                                self.kafka.produce(DB_RESULT_TOPIC, "db-backed-ledger", result_cmd)
                                send_ingress_cmd(self.ingress_port, result_cmd)
                                self.handled_queries += 1
                        except socket.timeout:
                            continue
                finally:
                    sock.close()
            except OSError:
                time.sleep(0.1)
