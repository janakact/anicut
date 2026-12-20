import Lean.Data.Json
import Integration.Compile.Manifest
import Integration.Compile.Reflect
import Examples.DbBackedLedger

/-!
# PostgreSQL-Backed Ledger (`DbQuery → DbResult`) — Single-Source Manifest (`Manifest.lean`)

Compiles `dbLedgerApp` (with zero account balances in Lean RAM!) into the generic
multi-port Rust runtime.

Egress ports:
- `dbQuery` (`azurite`): typed SQL requests (`getPair`, `tx`, `query`) consumed by
  the external PostgreSQL + Kafka worker (`clients/postgres-kafka-storage/db_query_client.py`)
- `clientOut` (`jade`): finalized `transferPosted` and pushed-down `queryResult` responses
- `rejected` (`ochre`): overdrafts, invalid transfers, and TOCTOU `busy` rejections
-/

namespace Examples.DbBackedLedger

open Integration.Core
open Integration.Compile
open Integration.Compile.Reflect
open Lean (Json)

def dbLedgerTopology : TopologyIR := {
  width := 1080
  height := 450
  nodes := [
    { id := "dbl-in", kind := "source", x := 85, y := 240,
      title := "App / DB Ingress", subtitle := "cmd ⊕ DbResult",
      description := "Accepts client commands (transfer, queryBalanceAbove, queryAllAccounts) and replies (`DbResult`) from the external PostgreSQL client." },
    { id := "dbl-lock", kind := "filter", x := 295, y := 240,
      title := "TOCTOU Lock", subtitle := "idle vs awaitingDb",
      description := "Rejects concurrent client commands as `busy` while a PostgreSQL round-trip is in flight, preventing stale-balance races." },
    { id := "dbl-core", kind := "stateful", x := 545, y := 240,
      title := "DB Protocol Core", subtitle := "0 balances in RAM",
      description := "Stateless balance logic plus 1-slot pending state. Emits typed `DbQuery` requests to PostgreSQL and verifies `amount ≤ b1` before committing atomic `tx`." },
    { id := "dbl-rej", kind := "sink", x := 545, y := 88, labelPos := "above", portId := "rejected",
      title := "Rejected / Busy", subtitle := "rejected",
      description := "Overdraft rejections, missing accounts, and concurrent TOCTOU `busy` rejections." },
    { id := "dbl-db", kind := "sink", x := 940, y := 135, labelPos := "above", portId := "dbQuery",
      title := "PostgreSQL Query Port", subtitle := "dbQuery (getPair / tx / query)",
      description := "External database port: sends `getPair`, atomic `tx`, and pushed-down SQL `WHERE` read queries to PostgreSQL over Kafka." },
    { id := "dbl-out", kind := "sink", x := 940, y := 340, portId := "clientOut",
      title := "Client Response", subtitle := "clientOut",
      description := "Emits finalized `transferPosted` confirmations and exact PostgreSQL `queryResult` rows." }
  ]
  edges := [
    { id := "dbe-1", src := "dbl-in",   dst := "dbl-lock", curveOffset := -10 },
    { id := "dbe-2", src := "dbl-lock", dst := "dbl-rej",  curveOffset := -26, label := "busy (TOCTOU)", portId := "rejected" },
    { id := "dbe-3", src := "dbl-lock", dst := "dbl-core", curveOffset := 10,  label := "idle / dbResult" },
    { id := "dbe-4", src := "dbl-core", dst := "dbl-rej",  curveOffset := 12,  label := "overdraft / invalid", portId := "rejected" },
    { id := "dbe-5", src := "dbl-core", dst := "dbl-db",   curveOffset := -18, label := "DbQuery → PG", portId := "dbQuery" },
    { id := "dbe-6", src := "dbl-core", dst := "dbl-out",  curveOffset := 18,  label := "posted / rows", portId := "clientOut" }
  ]
}

def dbLedgerManifest : PipelineManifest := {
  id := "db-backed-ledger"
  title := "PostgreSQL-Backed Ledger (Assume-Guarantee DbPort)"
  subtitle := "Zero Balances in Lean RAM — Writes & Read Queries Pushed to External PostgreSQL"
  description := "Minimal Tier-2 `DbQuery → DbResult` ledger. Account rows live in external PostgreSQL; Lean proves conservation, no overdraft, TOCTOU safety, and read-query soundness universally over any `TrustedDb`."
  specFile := "Examples/DbBackedLedger/Spec.lean"
  isStateful := true
  inputTypeName := "DbLedgerCmd ⊕ DbResult"
  inputSchema := [
    { name := "kind", label := "Event Kind",
      fieldType := .enum ["transfer", "queryBalanceAbove", "queryAllAccounts", "dbFoundPair", "dbCommitted", "dbRows"],
      defaultValue := "transfer",
      description := "Client command or external PostgreSQL DbResult reply" },
    { name := "fromAcct", label := "From / MinBal", fieldType := .nat, defaultValue := "1",
      description := "Source account (transfer) or minBal (queryBalanceAbove)" },
    { name := "toAcct", label := "To Account", fieldType := .nat, defaultValue := "2",
      description := "Destination account (transfer)" },
    { name := "amount", label := "Amount / Bal1", fieldType := .nat, defaultValue := "15000",
      description := "Transfer amount, or b1 when simulating dbFoundPair" },
    { name := "b2", label := "Bal2 (dbFoundPair)", fieldType := .nat, defaultValue := "25000",
      description := "Second balance when simulating dbFoundPair" }
  ]
  ports := [
    { id := "dbQuery", label := "PostgreSQL Query Port", accent := "azurite",
      description := "Typed `getPair`, atomic `tx`, and `query` requests sent to external PostgreSQL." },
    { id := "clientOut", label := "Client Output", accent := "jade",
      description := "Confirmed `transferPosted` events and pushed-down PostgreSQL `queryResult` rows." },
    { id := "rejected", label := "Rejected / Busy", accent := "ochre",
      description := "Insufficient funds, missing accounts, and TOCTOU `busy` rejections." }
  ]
  topology := dbLedgerTopology
  presets := [
    { label := "Transfer $150 (1→2)",
      description := "Client transfer → Lean emits DbQuery.getPair(1, 2) to PostgreSQL",
      inputJson := "{\"kind\":\"transfer\",\"fromAcct\":1,\"toAcct\":2,\"amount\":15000}" },
    { label := "PG Reply: Found(50k,25k)",
      description := "External PostgreSQL replies with balances → Lean emits atomic DbQuery.tx",
      inputJson := "{\"kind\":\"dbFoundPair\",\"b1\":50000,\"b2\":25000}" },
    { label := "PG Reply: Committed",
      description := "PostgreSQL commits transaction → Lean emits clientOut transferPosted",
      inputJson := "{\"kind\":\"dbCommitted\",\"ok\":true}" },
    { label := "Query Balance ≥ $300",
      description := "Pushes SELECT * WHERE balance >= 30000 to PostgreSQL",
      inputJson := "{\"kind\":\"queryBalanceAbove\",\"minBal\":30000}" }
  ]
  sampleScenario := String.intercalate "\n" [
    "# 1. Client requests $150 transfer (1→2) — Lean emits DbQuery.getPair to PostgreSQL",
    "{\"kind\":\"transfer\",\"fromAcct\":1,\"toAcct\":2,\"amount\":15000}",
    "# 2. Concurrent transfer while awaiting PostgreSQL — blocked by TOCTOU guard (busy)",
    "{\"kind\":\"transfer\",\"fromAcct\":1,\"toAcct\":3,\"amount\":5000}",
    "# 3. PostgreSQL replies with balances (50000, 25000) — Lean emits atomic DbQuery.tx",
    "{\"kind\":\"dbFoundPair\",\"b1\":50000,\"b2\":25000}",
    "# 4. PostgreSQL confirms atomic commit — Lean emits transferPosted and unlocks",
    "{\"kind\":\"dbCommitted\",\"ok\":true}",
    "# 5. Client runs read query (balance >= 30000) — pushed down to PostgreSQL",
    "{\"kind\":\"queryBalanceAbove\",\"minBal\":30000}",
    "# 6. PostgreSQL returns matching rows — Lean forwards verified queryResult",
    "{\"kind\":\"dbRows\",\"rows\":[[0,100000],[1,35000],[2,40000]]}"
  ]
  theorems := [
    kernelTheorem% Examples.DbBackedLedger.dbLedger_conservation
      "External PostgreSQL Balance Conservation (∀ pg : TrustedDb)",
    kernelTheorem% Examples.DbBackedLedger.dbLedger_no_overdraft
      "No Overdraft on External PostgreSQL",
    kernelTheorem% Examples.DbBackedLedger.dbLedger_query_above_sound
      "Read-Query Pushdown Soundness (∀ kv ∈ rows, minBal ≤ kv.2)",
    kernelTheorem% Examples.DbBackedLedger.dbLedger_query_faithful
      "Read-Query Faithfulness (Exact Match to PostgreSQL Model)",
    kernelTheorem% Examples.DbBackedLedger.dbLedger_busy_blocks_concurrent
      "TOCTOU Concurrency Guard (Zero Queries While Busy)",
    kernelTheorem% Examples.DbBackedLedger.verifiedDbLedger
      "Full Frozen Spec Witness (Spec.lean)"
  ]
}

private def getNatOr (j : Json) (key : String) (fallback : Nat) : Nat :=
  match j.getObjValAs? Nat key with
  | .ok n    => n
  | .error _ => fallback

private def getOptNat (j : Json) (key : String) : Option Nat :=
  match j.getObjValAs? Nat key with
  | .ok n    => some n
  | .error _ => none

private def decodeRowsJson (j : Json) : Except String (List (AccountId × Nat)) := do
  let arr ← j.getArr?
  arr.toList.mapM fun pair => do
    let ps ← pair.getArr?
    match ps.toList with
    | [kJ, vJ] =>
      let k ← kJ.getNat?
      let v ← vJ.getNat?
      return (k, v)
    | _ => .error "expected [accountId, balance] pair"

def decodeDbLedgerInput (raw : String) : Except String (DbLedgerCmd ⊕ LedgerDbResult) := do
  let j ← Json.parse raw
  let kind ← j.getObjValAs? String "kind"
  match kind with
  | "transfer" =>
    return .inl (.transfer (getNatOr j "fromAcct" 0) (getNatOr j "toAcct" 0) (getNatOr j "amount" 0))
  | "queryBalanceAbove" =>
    let m := getNatOr j "minBal" (getNatOr j "fromAcct" 0)
    return .inl (.queryBalanceAbove m)
  | "queryAllAccounts" =>
    return .inl .queryAllAccounts
  | "dbFoundPair" =>
    let v1 := getOptNat j "b1" |>.orElse (fun _ => getOptNat j "amount")
    let v2 := getOptNat j "b2"
    return .inr (.foundPair v1 v2)
  | "dbFound" =>
    return .inr (.found (getOptNat j "val"))
  | "dbCommitted" =>
    let ok := match j.getObjValAs? Bool "ok" with | .ok b => b | .error _ => true
    return .inr (.committed ok)
  | "dbRows" =>
    let rowsJ ← j.getObjVal? "rows"
    let rs ← decodeRowsJson rowsJ
    return .inr (.rows rs)
  | other =>
    .error s!"Unknown db-backed-ledger input kind `{other}`"

private def sqlQueryToJson : LedgerSqlQuery → String
  | .allAccounts        => jsonObj [("type", jsonStr "allAccounts")]
  | .balanceAbove minB  => jsonObj [("type", jsonStr "balanceAbove"), ("minBal", toString minB)]

private def dbOpToJson : DbOp AccountId Nat → String
  | .put k v => jsonObj [("op", jsonStr "put"), ("accountId", toString k), ("balance", toString v)]

private def rowsToJson (rs : List (AccountId × Nat)) : String :=
  jsonArr (rs.map fun (k, v) => jsonObj [("accountId", toString k), ("balance", toString v)])

def encodeDbLedgerOutput : (DbLedgerOut ⊕ LedgerDbQuery) → RoutedOutput
  | .inl (.transferPosted f t amt) =>
    { port := "clientOut"
      payload := jsonObj [
        ("kind", jsonStr "transferPosted"),
        ("fromAcct", toString f),
        ("toAcct", toString t),
        ("amount", toString amt)
      ]
      highlightNodes := ["dbl-in", "dbl-lock", "dbl-core", "dbl-out"]
      highlightEdges := ["dbe-1", "dbe-3", "dbe-6"] }
  | .inl (.transferRejected reason) =>
    { port := "rejected"
      payload := jsonObj [("kind", jsonStr "transferRejected"), ("reason", jsonStr reason)]
      highlightNodes := ["dbl-in", "dbl-lock", "dbl-core", "dbl-rej"]
      highlightEdges := ["dbe-1", "dbe-3", "dbe-4"] }
  | .inl (.queryResult q rs) =>
    { port := "clientOut"
      payload := jsonObj [
        ("kind", jsonStr "queryResult"),
        ("query", sqlQueryToJson q),
        ("rows", rowsToJson rs)
      ]
      highlightNodes := ["dbl-in", "dbl-lock", "dbl-core", "dbl-out"]
      highlightEdges := ["dbe-1", "dbe-3", "dbe-6"] }
  | .inl (.busy detail) =>
    { port := "rejected"
      payload := jsonObj [("kind", jsonStr "busy"), ("detail", jsonStr detail)]
      highlightNodes := ["dbl-in", "dbl-lock", "dbl-rej"]
      highlightEdges := ["dbe-1", "dbe-2"] }
  | .inr (.get k) =>
    { port := "dbQuery"
      payload := jsonObj [("op", jsonStr "get"), ("accountId", toString k)]
      highlightNodes := ["dbl-in", "dbl-lock", "dbl-core", "dbl-db"]
      highlightEdges := ["dbe-1", "dbe-3", "dbe-5"] }
  | .inr (.getPair k1 k2) =>
    { port := "dbQuery"
      payload := jsonObj [("op", jsonStr "getPair"), ("k1", toString k1), ("k2", toString k2)]
      highlightNodes := ["dbl-in", "dbl-lock", "dbl-core", "dbl-db"]
      highlightEdges := ["dbe-1", "dbe-3", "dbe-5"] }
  | .inr (.tx ops) =>
    { port := "dbQuery"
      payload := jsonObj [("op", jsonStr "tx"), ("ops", jsonArr (ops.map dbOpToJson))]
      highlightNodes := ["dbl-in", "dbl-lock", "dbl-core", "dbl-db"]
      highlightEdges := ["dbe-1", "dbe-3", "dbe-5"] }
  | .inr (.query q) =>
    { port := "dbQuery"
      payload := jsonObj [("op", jsonStr "query"), ("query", sqlQueryToJson q)]
      highlightNodes := ["dbl-in", "dbl-lock", "dbl-core", "dbl-db"]
      highlightEdges := ["dbe-1", "dbe-3", "dbe-5"] }

def spawnDbLedgerLive : Unit → LivePipeline := fun _ => {
  S := dbLedgerApp.State
  state := dbLedgerApp.init
  stepJson := fun s raw => do
    let ev ← decodeDbLedgerInput raw
    let (s', outs) := dbLedgerApp.step s ev
    return (s', outs.map encodeDbLedgerOutput)
  deliver := fun s _ => (s, [])
  drain := fun s => (s, [])
  inflight := fun s => if s.isSome then 1 else 0
  weightOf := fun s _ => if s.isSome then 1 else 0
}

def dbLedgerRegistration : PipelineRegistration := {
  manifest := dbLedgerManifest
  spawn := spawnDbLedgerLive
}

end Examples.DbBackedLedger
