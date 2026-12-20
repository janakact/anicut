#!/usr/bin/env python3
"""
End-to-End OS Crash (`SIGKILL`) & External Storage Recovery Test.

Proves live against the compiled Lean 4 + Rust `pipeline_server` binary:
  1. Lean core emits verified wire checkpoints on `storageJournal` egress.
  2. External Kafka + SQL storage client commits every checkpoint atomically.
  3. Hard-killing (`SIGKILL`) the Rust process wipes all in-memory state.
  4. Restarting a brand-new `pipeline_server` process and replaying the SQL
     checkpoint over Kafka restores exact state:
       - Corrupted/forged checkpoint is rejected by Lean's `checkLedgerState`
       - Replaying pre-crash `txId=1001` is rejected (`duplicateTx`, no double-spend)
       - Settling pre-crash pending hold `#2001` succeeds and credits Merchant
       - `weight 9999` (`totalMoney`) remains exactly 175,000 cents!
"""

from __future__ import annotations

import json
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import urllib.request
from pathlib import Path

from storage_client import FileKafkaBus, SqliteStore, StorageBridgeClient, send_ingress_cmd

REPO_ROOT = Path(__file__).resolve().parents[2]
SERVER_BIN = REPO_ROOT / "runtime" / "target" / "release" / "pipeline_server"
BASE_PORT = 7460
STORAGE_PORT = 7464  # ports: 7461 committed, 7462 pendingHold, 7463 rejected, 7464 storageJournal


def wait_port(port: int, timeout: float = 10.0) -> None:
    deadline = time.time() + timeout
    while time.time() < deadline:
        try:
            with socket.create_connection(("127.0.0.1", port), timeout=0.3):
                return
        except OSError:
            time.sleep(0.05)
    raise TimeoutError(f"Port {port} did not open within {timeout}s")


def query_weight(ingress_port: int, target_id: int) -> int:
    req = urllib.request.Request(
        f"http://127.0.0.1:{ingress_port}/weight",
        data=json.dumps({"targetId": target_id}).encode("utf-8"),
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=5) as r:
        return int(json.loads(r.read().decode("utf-8"))["stateWeight"])


def spawn_ledger_server() -> subprocess.Popen[str]:
    proc = subprocess.Popen(
        [str(SERVER_BIN), "--pipeline", "double-entry-ledger", "--base-port", str(BASE_PORT)],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    wait_port(BASE_PORT)
    wait_port(STORAGE_PORT)
    return proc


def main() -> None:
    assert SERVER_BIN.exists(), f"Build release binary first: {SERVER_BIN}"
    tmp = Path(tempfile.mkdtemp(prefix="lean-ledger-crash-test-"))
    server: subprocess.Popen[str] | None = None
    bridge: StorageBridgeClient | None = None
    try:
        kafka = FileKafkaBus(tmp / "kafka")
        store = SqliteStore(tmp / "ledger.db")

        print("1. Booting compiled Lean 4 + Rust `pipeline_server` (Process #1)...")
        server = spawn_ledger_server()
        bridge = StorageBridgeClient("double-entry-ledger", BASE_PORT, STORAGE_PORT, kafka, store)
        bridge.start()
        time.sleep(0.25)

        print("2. Executing pre-crash Transfer ($150 Alice->Bob) & Two-Phase Hold ($100 Alice->Merchant)...")
        r1 = send_ingress_cmd(BASE_PORT, {"cmd": "transfer", "txId": 1001, "fromAcct": 1, "toAcct": 2, "amount": 15000})
        assert any(o["port"] == "committed" and o["payload"]["kind"] == "posted" for o in r1["outputs"]), r1

        r2 = send_ingress_cmd(BASE_PORT, {"cmd": "hold", "txId": 2001, "fromAcct": 1, "toAcct": 3, "amount": 10000})
        assert any(o["port"] == "pendingHold" and o["payload"]["kind"] == "holdPlaced" for o in r2["outputs"]), r2

        # Wait for external Kafka + SQL storage client to commit both checkpoints
        deadline = time.time() + 5.0
        while bridge.persisted_count < 2 and time.time() < deadline:
            time.sleep(0.05)
        assert bridge.persisted_count >= 2, f"Expected >=2 persisted checkpoints, got {bridge.persisted_count}"
        assert query_weight(BASE_PORT, 9999) == 175000
        assert query_weight(BASE_PORT, 1) == 25000  # Alice: 50000 - 15000 - 10000
        assert query_weight(BASE_PORT, 2) == 40000  # Bob: 25000 + 15000
        print(f"   SQL + Kafka persisted {bridge.persisted_count} checkpoints. Alice=$250, Bob=$400, Total=$1750.")

        print("3. HARD-KILLING (`SIGKILL`) Process #1 mid-operation (unexpected shutdown)...")
        bridge.stop()
        server.kill()
        server.wait(timeout=5)
        server = None

        print("4. Booting brand-new `pipeline_server` (Process #2 — empty RAM)...")
        server = spawn_ledger_server()
        assert query_weight(BASE_PORT, 1) == 50000  # Cold empty RAM before restore!

        print("5. Testing tampered checkpoint rejection (forged totalMoney = 999999)...")
        forged_wire = [1, 1, 999999, 0, 0]
        r_bad = send_ingress_cmd(BASE_PORT, {"cmd": "restore", "checkpoint": forged_wire})
        assert any(o["port"] == "storageJournal" and o["payload"].get("ok") is False for o in r_bad["outputs"]), r_bad
        print("   Tampered checkpoint REJECTED by Lean `checkLedgerState`!")

        print("6. External Kafka + SQL storage client replaying persisted checkpoint into Process #2...")
        bridge = StorageBridgeClient("double-entry-ledger", BASE_PORT, STORAGE_PORT, kafka, store)
        r_res = bridge.restore_if_available()
        assert r_res is not None
        assert any(o["port"] == "storageJournal" and o["payload"].get("ok") is True for o in r_res["outputs"]), r_res
        bridge.start()
        time.sleep(0.15)

        assert query_weight(BASE_PORT, 9999) == 175000
        assert query_weight(BASE_PORT, 1) == 25000
        assert query_weight(BASE_PORT, 2) == 40000
        print("   State restored identically across SIGKILL! Alice=$250, Bob=$400, Total=$1750.")

        print("7. Replaying pre-crash `txId=1001` after crash (must NOT double-debit)...")
        r_dup = send_ingress_cmd(BASE_PORT, {"cmd": "transfer", "txId": 1001, "fromAcct": 1, "toAcct": 2, "amount": 15000})
        assert any(o["port"] == "rejected" and o["payload"]["reason"] == "duplicateTx" for o in r_dup["outputs"]), r_dup

        print("8. Settling pre-crash pending hold `#2001` after crash...")
        r_post = send_ingress_cmd(BASE_PORT, {"cmd": "postHold", "txId": 2001})
        assert any(o["port"] == "committed" and o["payload"]["kind"] == "holdPosted" for o in r_post["outputs"]), r_post
        assert query_weight(BASE_PORT, 3) == 10000  # Merchant credited $100!
        assert query_weight(BASE_PORT, 9999) == 175000

        print("9. Re-posting hold `#2001` (must be rejected — at-most-once settlement)...")
        r_post2 = send_ingress_cmd(BASE_PORT, {"cmd": "postHold", "txId": 2001})
        assert any(o["port"] == "rejected" for o in r_post2["outputs"]), r_post2
        assert query_weight(BASE_PORT, 9999) == 175000

        print("\nPASS: End-to-end SIGKILL crash-restart recovery verified with zero double-spend and exact conservation (175000 cents).")
    finally:
        if bridge:
            bridge.stop()
        if server:
            server.kill()
            server.wait(timeout=5)
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()
