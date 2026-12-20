import Lean.Data.Json
import Integration.Compile.Manifest
import Integration.Compile.Reflect
import Examples.DoubleEntryLedger

/-!
# Double-Entry Financial Ledger — Single-Source Manifest (`Manifest.lean`)

Compiles `crashResilientLedger` into the generic multi-port Rust server and
static GitHub Pages playground with zero per-pipeline Rust or HTML code.

Egress port `storageJournal` emits lossless verified wire checkpoints (`List Nat`)
for an external PostgreSQL + Kafka storage client (`clients/postgres-kafka-storage/`).
-/

namespace Examples.DoubleEntryLedger

open Integration.Core
open Integration.Compile
open Integration.Compile.Reflect
open Lean (Json)

def ledgerTopology : TopologyIR := {
  width := 1120
  height := 460
  nodes := [
    { id := "dl-in", kind := "source", x := 85, y := 240,
      title := "Ledger Ingress", subtitle := "cmd | crash | restore",
      description := "Accepts double-entry commands (transfer, hold, postHold, voidHold, openAccount) plus crash/restore lifecycle events from the external storage client." },
    { id := "dl-rec", kind := "filter", x := 270, y := 240,
      title := "Recovery Gate", subtitle := "ready vs recovering",
      description := "Blocks all client commands while recovering from a crash. Validates external Postgres/Kafka checkpoints via sound `checkLedgerState` before resuming." },
    { id := "dl-guard", kind := "router", x := 475, y := 240,
      title := "Idempotency & Balance", subtitle := "txId ∉ seen ∧ bal ≥ amt",
      description := "Rejects duplicate transaction IDs, overdrafts, and invalid accounts before mutating ledger balances." },
    { id := "dl-core", kind := "stateful", x := 700, y := 240,
      title := "Double-Entry Core", subtitle := "Σ bal + Σ pending = 175k",
      description := "Executes atomic debit/credit updates and two-phase pending holds while preserving global money conservation." },
    { id := "dl-rej", kind := "sink", x := 475, y := 88, labelPos := "above", portId := "rejected",
      title := "Rejected", subtitle := "rejected",
      description := "Blocked overdrafts, duplicate txIds, invalid holds, and commands received while recovering from a crash." },
    { id := "dl-commit", kind := "sink", x := 975, y := 105, labelPos := "above", portId := "committed",
      title := "Committed Journal", subtitle := "committed",
      description := "Finalized transfers, captured/voided holds, and opened accounts." },
    { id := "dl-hold", kind := "sink", x := 975, y := 240, portId := "pendingHold",
      title := "Pending Holds", subtitle := "pendingHold",
      description := "Two-phase holds reserving funds from source accounts until posted or voided." },
    { id := "dl-store", kind := "sink", x := 975, y := 375, portId := "storageJournal",
      title := "Storage Client Port", subtitle := "storageJournal (PG+Kafka)",
      description := "External persistence stream emitting lossless wire checkpoints (`List Nat`) for the PostgreSQL + Kafka storage client." }
  ]
  edges := [
    { id := "de-1", src := "dl-in",    dst := "dl-rec",    curveOffset := -10 },
    { id := "de-2", src := "dl-rec",   dst := "dl-rej",    curveOffset := -26, label := "recovering", portId := "rejected" },
    { id := "de-3", src := "dl-rec",   dst := "dl-guard",  curveOffset := 10,  label := "ready" },
    { id := "de-4", src := "dl-guard", dst := "dl-rej",    curveOffset := -12, label := "dup / overdraft", portId := "rejected" },
    { id := "de-5", src := "dl-guard", dst := "dl-core",   curveOffset := 10,  label := "valid" },
    { id := "de-6", src := "dl-core",  dst := "dl-commit", curveOffset := -22, label := "posted / settled", portId := "committed" },
    { id := "de-7", src := "dl-core",  dst := "dl-hold",   curveOffset := 0,   label := "two-phase hold", portId := "pendingHold" },
    { id := "de-8", src := "dl-core",  dst := "dl-store",  curveOffset := 24,  label := "wire checkpoint", portId := "storageJournal" }
  ]
}

def ledgerManifest : PipelineManifest := {
  id := "double-entry-ledger"
  title := "Crash-Resilient Double-Entry Financial Ledger"
  subtitle := "TigerBeetle-Style Accounting Core + External PostgreSQL/Kafka Storage Port"
  description := "Stateful double-entry ledger with atomic transfers, two-phase pending holds (hold/post/void), idempotent txIds, and crash-restart recovery backed by an external PostgreSQL + Kafka storage client."
  specFile := "Examples/DoubleEntryLedger/Spec.lean"
  isStateful := true
  inputTypeName := "LedgerCmd"
  inputSchema := [
    { name := "cmd", label := "Command",
      fieldType := .enum ["transfer", "hold", "postHold", "voidHold", "openAccount", "crash", "restoreLog"],
      defaultValue := "transfer",
      description := "Double-entry ledger command or crash/recovery lifecycle event" },
    { name := "txId", label := "Tx / Hold ID", fieldType := .nat, defaultValue := "1001",
      description := "Idempotency key (transfer/hold) or holdId (postHold/voidHold)" },
    { name := "fromAcct", label := "From Account", fieldType := .nat, defaultValue := "1",
      description := "0=Treasury ($1000), 1=Alice ($500), 2=Bob ($250), 3=Merchant ($0)" },
    { name := "toAcct", label := "To Account", fieldType := .nat, defaultValue := "2",
      description := "Destination account ID" },
    { name := "amount", label := "Amount (cents)", fieldType := .nat, defaultValue := "15000",
      description := "Transfer or hold amount in cents (e.g. 15000 = $150.00)" }
  ]
  ports := [
    { id := "committed", label := "Committed", accent := "jade",
      description := "Finalized transfers, settled holds (posted/voided), and opened accounts." },
    { id := "pendingHold", label := "Pending Hold", accent := "azurite",
      description := "Two-phase holds reserving funds until explicitly posted or voided." },
    { id := "rejected", label := "Rejected", accent := "ochre",
      description := "Blocked overdrafts, duplicate txIds, invalid commands, and commands arriving during recovery." },
    { id := "storageJournal", label := "Storage Journal (PG+Kafka)", accent := "plum",
      description := "Lossless wire checkpoints emitted to the external PostgreSQL + Kafka storage client." }
  ]
  topology := ledgerTopology
  presets := [
    { label := "Transfer $150 (1→2)",
      description := "Valid transfer from Alice (1) to Bob (2) with txId 1001",
      inputJson := "{\"cmd\":\"transfer\",\"txId\":1001,\"fromAcct\":1,\"toAcct\":2,\"amount\":15000}" },
    { label := "Replay txId 1001",
      description := "Duplicate replay of txId 1001 — blocked by idempotency",
      inputJson := "{\"cmd\":\"transfer\",\"txId\":1001,\"fromAcct\":1,\"toAcct\":2,\"amount\":15000}" },
    { label := "Overdraft $999",
      description := "Exceeds Alice's balance — rejected without modifying balances",
      inputJson := "{\"cmd\":\"transfer\",\"txId\":1002,\"fromAcct\":1,\"toAcct\":2,\"amount\":99900}" },
    { label := "Hold $100 (1→3)",
      description := "Two-phase pending hold reserving $100 from Alice for Merchant (3)",
      inputJson := "{\"cmd\":\"hold\",\"txId\":2001,\"fromAcct\":1,\"toAcct\":3,\"amount\":10000}" },
    { label := "Post Hold #2001",
      description := "Capture pending hold #2001 into Merchant (3)",
      inputJson := "{\"cmd\":\"postHold\",\"txId\":2001,\"fromAcct\":0,\"toAcct\":0,\"amount\":0}" },
    { label := "Crash (Wipe RAM)",
      description := "Simulate unexpected shutdown — wipes RAM and enters recovering state",
      inputJson := "{\"cmd\":\"crash\",\"txId\":0,\"fromAcct\":0,\"toAcct\":0,\"amount\":0}" },
    { label := "Restore Log",
      description := "Replay last persisted wire checkpoint from external storage",
      inputJson := "{\"cmd\":\"restoreLog\",\"txId\":0,\"fromAcct\":0,\"toAcct\":0,\"amount\":0}" }
  ]
  sampleScenario := String.intercalate "\n" [
    "# 1. Transfer $150 from Alice (1) to Bob (2) — emits committed + wire checkpoint",
    "{\"cmd\":\"transfer\",\"txId\":1001,\"fromAcct\":1,\"toAcct\":2,\"amount\":15000}",
    "# 2. Replay txId 1001 — blocked as duplicateTx (no double-debit)",
    "{\"cmd\":\"transfer\",\"txId\":1001,\"fromAcct\":1,\"toAcct\":2,\"amount\":15000}",
    "# 3. Attempt $999 overdraft from Alice — blocked (no_overdraft)",
    "{\"cmd\":\"transfer\",\"txId\":1002,\"fromAcct\":1,\"toAcct\":2,\"amount\":99900}",
    "# 4. Place $100 two-phase hold (txId 2001) from Alice to Merchant (3)",
    "{\"cmd\":\"hold\",\"txId\":2001,\"fromAcct\":1,\"toAcct\":3,\"amount\":10000}",
    "# 5. Unexpected crash — wipes volatile RAM and enters recovering mode",
    "{\"cmd\":\"crash\"}",
    "# 6. Client command during crash recovery — blocked until storage restores state",
    "{\"cmd\":\"transfer\",\"txId\":1003,\"fromAcct\":2,\"toAcct\":3,\"amount\":5000}",
    "# 7. Storage client replays verified wire checkpoint — resumes ready mode",
    "{\"cmd\":\"restoreLog\"}",
    "# 8. Settle pre-crash hold #2001 — credits Merchant (3) and updates storage checkpoint",
    "{\"cmd\":\"postHold\",\"txId\":2001}",
    "# 9. Replay postHold #2001 — rejected (at-most-once hold settlement)",
    "{\"cmd\":\"postHold\",\"txId\":2001}",
    "# 10. Query total money supply (9999) — still exactly 175000 cents!",
    "weight 9999"
  ]
  theorems := [
    kernelTheorem% Examples.DoubleEntryLedger.ledger_crash_safe_conservation
      "Crash-Safe Global Money Conservation",
    kernelTheorem% Examples.DoubleEntryLedger.ledgerWire_roundtrip
      "Lossless Storage Wire Codec (decode ∘ encode = some)",
    kernelTheorem% Examples.DoubleEntryLedger.ledger_no_overdraft_transfer
      "No Overdraft on Transfers",
    kernelTheorem% Examples.DoubleEntryLedger.ledger_idempotent_debits
      "Idempotent Debits (No Double-Spend)",
    kernelTheorem% Examples.DoubleEntryLedger.ledger_pending_settled_at_most_once
      "At-Most-Once Two-Phase Hold Settlement",
    kernelTheorem% Examples.DoubleEntryLedger.ledger_no_output_while_recovering
      "Crash Recovery Isolation (Blocks Domain Output)",
    kernelTheorem% Examples.DoubleEntryLedger.verifiedLedger
      "Full Frozen Spec Witness (Spec.lean)"
  ]
}

private def getNatOr (j : Json) (key : String) (fallback : Nat) : Nat :=
  match j.getObjValAs? Nat key with
  | .ok n    => n
  | .error _ => fallback

private def decodeWireArr (j : Json) : Except String WireBlob := do
  let arr ← j.getArr?
  arr.toList.mapM fun item => item.getNat?

def decodeLedgerCrashInput (raw : String) : Except String (CrashInput LedgerCmd WireBlob) := do
  let j ← Json.parse raw
  let cmd ← j.getObjValAs? String "cmd"
  match cmd with
  | "transfer" =>
    let txId     := getNatOr j "txId" 0
    let fromAcct := getNatOr j "fromAcct" 0
    let toAcct   := getNatOr j "toAcct" 0
    let amount   := getNatOr j "amount" 0
    return .domain (.transfer txId fromAcct toAcct amount)
  | "hold" =>
    let txId     := getNatOr j "txId" 0
    let fromAcct := getNatOr j "fromAcct" 0
    let toAcct   := getNatOr j "toAcct" 0
    let amount   := getNatOr j "amount" 0
    return .domain (.hold txId fromAcct toAcct amount)
  | "postHold" =>
    let holdId := getNatOr j "holdId" (getNatOr j "txId" 0)
    return .domain (.postHold holdId)
  | "voidHold" =>
    let holdId := getNatOr j "holdId" (getNatOr j "txId" 0)
    return .domain (.voidHold holdId)
  | "openAccount" =>
    let acctId := getNatOr j "acctId" (getNatOr j "fromAcct" 0)
    return .domain (.openAccount acctId)
  | "crash" =>
    return .crash
  | "restoreLog" =>
    return .restoreFromLog
  | "restore" =>
    let cpJson ← j.getObjVal? "checkpoint"
    let blob ← decodeWireArr cpJson
    return .restoreBlob blob
  | other =>
    .error s!"Unknown ledger cmd `{other}`"

private def rejectReasonStr : RejectReason → String
  | .duplicateTx       => "duplicateTx"
  | .insufficientFunds => "insufficientFunds"
  | .invalidCommand    => "invalidCommand"

private def encodeWireJson (w : WireBlob) : String :=
  jsonArr (w.map toString)

def encodeLedgerCrashOutput (cs : CrashState LedgerState WireBlob) :
    CrashOutput LedgerOutput WireBlob → RoutedOutput
  | .domainOut (.posted txId f t amt) =>
    { port := "committed"
      payload := jsonObj [
        ("kind", jsonStr "posted"),
        ("txId", toString txId),
        ("fromAcct", toString f),
        ("toAcct", toString t),
        ("amount", toString amt),
        ("totalMoney", toString (ledgerTotalMoney cs.ram))
      ]
      highlightNodes := ["dl-in", "dl-rec", "dl-guard", "dl-core", "dl-commit"]
      highlightEdges := ["de-1", "de-3", "de-5", "de-6"] }
  | .domainOut (.holdPlaced hid f t amt) =>
    { port := "pendingHold"
      payload := jsonObj [
        ("kind", jsonStr "holdPlaced"),
        ("holdId", toString hid),
        ("fromAcct", toString f),
        ("toAcct", toString t),
        ("amount", toString amt),
        ("totalMoney", toString (ledgerTotalMoney cs.ram))
      ]
      highlightNodes := ["dl-in", "dl-rec", "dl-guard", "dl-core", "dl-hold"]
      highlightEdges := ["de-1", "de-3", "de-5", "de-7"] }
  | .domainOut (.holdPosted hid f t amt) =>
    { port := "committed"
      payload := jsonObj [
        ("kind", jsonStr "holdPosted"),
        ("holdId", toString hid),
        ("fromAcct", toString f),
        ("toAcct", toString t),
        ("amount", toString amt),
        ("totalMoney", toString (ledgerTotalMoney cs.ram))
      ]
      highlightNodes := ["dl-in", "dl-rec", "dl-guard", "dl-core", "dl-commit"]
      highlightEdges := ["de-1", "de-3", "de-5", "de-6"] }
  | .domainOut (.holdVoided hid f t amt) =>
    { port := "committed"
      payload := jsonObj [
        ("kind", jsonStr "holdVoided"),
        ("holdId", toString hid),
        ("fromAcct", toString f),
        ("toAcct", toString t),
        ("amount", toString amt),
        ("totalMoney", toString (ledgerTotalMoney cs.ram))
      ]
      highlightNodes := ["dl-in", "dl-rec", "dl-guard", "dl-core", "dl-commit"]
      highlightEdges := ["de-1", "de-3", "de-5", "de-6"] }
  | .domainOut (.accountOpened acctId) =>
    { port := "committed"
      payload := jsonObj [
        ("kind", jsonStr "accountOpened"),
        ("acctId", toString acctId),
        ("totalMoney", toString (ledgerTotalMoney cs.ram))
      ]
      highlightNodes := ["dl-in", "dl-rec", "dl-guard", "dl-core", "dl-commit"]
      highlightEdges := ["de-1", "de-3", "de-5", "de-6"] }
  | .domainOut (.rejected txId r detail) =>
    { port := "rejected"
      payload := jsonObj [
        ("kind", jsonStr "rejected"),
        ("txId", toString txId),
        ("reason", jsonStr (rejectReasonStr r)),
        ("detail", jsonStr detail)
      ]
      highlightNodes := ["dl-in", "dl-rec", "dl-guard", "dl-rej"]
      highlightEdges := ["de-1", "de-3", "de-4"] }
  | .storagePersist blob =>
    { port := "storageJournal"
      payload := jsonObj [
        ("kind", jsonStr "checkpoint"),
        ("totalMoney", toString (ledgerTotalMoney cs.ram)),
        ("pendingCount", toString cs.ram.pending.length),
        ("seenCount", toString cs.ram.seenIds.length),
        ("checkpoint", encodeWireJson blob)
      ]
      highlightNodes := ["dl-core", "dl-store"]
      highlightEdges := ["de-8"] }
  | .blockedRecovering =>
    { port := "rejected"
      payload := jsonObj [
        ("kind", jsonStr "blockedRecovering"),
        ("detail", jsonStr "process recovering from crash; awaiting storage restore")
      ]
      highlightNodes := ["dl-in", "dl-rec", "dl-rej"]
      highlightEdges := ["de-1", "de-2"] }
  | .crashed =>
    { port := "storageJournal"
      payload := jsonObj [
        ("kind", jsonStr "crashed"),
        ("status", jsonStr "recovering"),
        ("detail", jsonStr "volatile RAM wiped; awaiting checkpoint replay")
      ]
      highlightNodes := ["dl-in", "dl-rec", "dl-store"]
      highlightEdges := ["de-1"] }
  | .restored ok =>
    { port := "storageJournal"
      payload := jsonObj [
        ("kind", jsonStr "restored"),
        ("ok", jsonBool ok),
        ("status", jsonStr (match cs.status with | .ready => "ready" | .recovering => "recovering")),
        ("totalMoney", toString (ledgerTotalMoney cs.ram)),
        ("pendingCount", toString cs.ram.pending.length),
        ("seenCount", toString cs.ram.seenIds.length)
      ]
      highlightNodes := ["dl-in", "dl-rec", "dl-core", "dl-store"]
      highlightEdges := ["de-1", "de-3", "de-8"] }

def spawnLedgerLive : Unit → LivePipeline := fun _ => {
  S := crashResilientLedger.State
  state := crashResilientLedger.init
  stepJson := fun s raw => do
    let ev ← decodeLedgerCrashInput raw
    let (s', outs) := crashResilientLedger.step s ev
    return (s', outs.map (encodeLedgerCrashOutput s'))
  deliver := fun s _ => (s, [])
  drain := fun s => (s, [])
  inflight := fun s => s.ram.pending.length
  weightOf := fun s targetId =>
    if targetId == 9999 then ledgerTotalMoney s.ram
    else balanceOf s.ram.accounts targetId
}

def ledgerRegistration : PipelineRegistration := {
  manifest := ledgerManifest
  spawn := spawnLedgerLive
}

end Examples.DoubleEntryLedger
