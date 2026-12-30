import Anicut
import Examples

/-!
# Single-Source Product Website Data Generator (`integration-site`)

Reads `Examples.Registry.allExamples` directly from the Lean 4 kernel/runtime and
writes `docs/data/site-data.js` and `docs/data/site-data.json` for the static
GitHub Pages product website (`docs/index.html`).

Everything shown on the site — pipeline metadata, `TopologyIR` nodes & curved edges,
`kernelTheorem%` theorem statements & axioms, preset outputs, step-by-step scenario
executions, and the exact 100-entry `gridArenaMachine.step` transition table — is
generated directly from Lean with ZERO duplication.
-/

namespace Examples.SiteGenerator

open Anicut.Compile
open Anicut.Compile.GenericFFI
open Anicut.Compile.GraphReflect
open Examples.Registry
open Examples.GridArena
open Examples.DoubleEntryLedger
open Examples.SchemaEvolutionDemo
open Examples.OfflinePosSync

private def parseNatOr (s : String) (fallback : Nat) : Nat :=
  match s.trimAscii.toString.toNat? with
  | some n => n
  | none   => fallback

private def executeScenario (reg : PipelineRegistration) : List String :=
  let lines := reg.manifest.sampleScenario.splitOn "\n"
  let go : LivePipeline × String × List String → String → LivePipeline × String × List String :=
    fun (lp, pendingNote, acc) rawLine =>
      let line := rawLine.trimAscii.toString
      if line.isEmpty then
        (lp, pendingNote, acc)
      else if line.startsWith "#" then
        let note := (line.drop 1).trimAscii.toString
        (lp, note, acc)
      else if line.startsWith "{" then
        match lp.stepJson lp.state line with
        | .ok (s', outs) =>
          let lp' := { lp with state := s' }
          let entry := jsonObj [
            ("command", jsonStr line),
            ("kind", jsonStr "input"),
            ("note", jsonStr pendingNote),
            ("outputs", routedListToJson outs),
            ("inflight", toString (lp'.inflight lp'.state))
          ]
          (lp', "", acc ++ [entry])
        | .error err =>
          let entry := jsonObj [
            ("command", jsonStr line),
            ("kind", jsonStr "error"),
            ("note", jsonStr pendingNote),
            ("error", jsonStr err),
            ("outputs", "[]"),
            ("inflight", toString (lp.inflight lp.state))
          ]
          (lp, "", acc ++ [entry])
      else if line.startsWith "deliver " then
        let idx := parseNatOr (line.drop 8).toString 0
        let (s', outs) := lp.deliver lp.state idx
        let lp' := { lp with state := s' }
        let entry := jsonObj [
          ("command", jsonStr line),
          ("kind", jsonStr "deliver"),
          ("note", jsonStr pendingNote),
          ("outputs", routedListToJson outs),
          ("inflight", toString (lp'.inflight lp'.state))
        ]
        (lp', "", acc ++ [entry])
      else if line == "drain" then
        let (s', outs) := lp.drain lp.state
        let lp' := { lp with state := s' }
        let entry := jsonObj [
          ("command", jsonStr line),
          ("kind", jsonStr "drain"),
          ("note", jsonStr pendingNote),
          ("outputs", routedListToJson outs),
          ("inflight", toString (lp'.inflight lp'.state))
        ]
        (lp', "", acc ++ [entry])
      else if line.startsWith "weight " then
        let tid := parseNatOr (line.drop 7).toString 0
        let w := lp.weightOf lp.state tid
        let entry := jsonObj [
          ("command", jsonStr line),
          ("kind", jsonStr "weight"),
          ("note", jsonStr pendingNote),
          ("weight", toString w),
          ("outputs", "[]"),
          ("inflight", toString (lp.inflight lp.state))
        ]
        (lp, "", acc ++ [entry])
      else
        (lp, pendingNote, acc)
  let (_, _, entries) := lines.foldl go (reg.spawn (), "", [])
  entries

private def executePresets (reg : PipelineRegistration) : List String :=
  reg.manifest.presets.map fun p =>
    let lp := reg.spawn ()
    match lp.stepJson lp.state p.inputJson with
    | .ok (s', outs) =>
      let lp' := { lp with state := s' }
      jsonObj [
        ("label", jsonStr p.label),
        ("inputJson", jsonStr p.inputJson),
        ("outputs", routedListToJson outs),
        ("inflight", toString (lp'.inflight lp'.state))
      ]
    | .error err =>
      jsonObj [
        ("label", jsonStr p.label),
        ("inputJson", jsonStr p.inputJson),
        ("error", jsonStr err),
        ("outputs", "[]"),
        ("inflight", toString (lp.inflight lp.state))
      ]

private def pipelineBundleJson (reg : PipelineRegistration) : String :=
  jsonObj [
    ("manifest", reg.manifest.toJson),
    ("scenarioTrace", jsonArr (executeScenario reg)),
    ("presetTraces", jsonArr (executePresets reg))
  ]

private def posObj (p : Pos) : String :=
  jsonObj [("x", toString p.x), ("y", toString p.y)]

private def allMoves : List (String × Move) :=
  [("up", .up), ("down", .down), ("left", .left), ("right", .right)]

/-- Exports the exact Lean-evaluated `gridArenaMachine.step` transition table for all
    5×5 board positions and all 4 moves so the static site executes the exact Lean
    transition function without duplicating game rules in JavaScript. -/
private def gridArenaBoardJson : String :=
  let coords := List.range boardSize
  let wallCoords : List String :=
    coords.flatMap fun y =>
      coords.filterMap fun x =>
        let p : Pos := ⟨x, y⟩
        if isWall p then some (posObj p) else none
  let transitionEntries : List (String × String) :=
    coords.flatMap fun y =>
      coords.flatMap fun x =>
        allMoves.map fun (mName, mv) =>
          let p : Pos := ⟨x, y⟩
          let (p', outs) := gridArenaMachine.step p mv
          let key := s!"{x},{y},{mName}"
          let val := jsonObj [
            ("next", posObj p'),
            ("outputs", routedListToJson (outs.map encodeGameOutput))
          ]
          (key, val)
  jsonObj [
    ("size", toString boardSize),
    ("start", posObj startPos),
    ("flag", posObj flagPos),
    ("walls", jsonArr wallCoords),
    ("transitions", jsonObj transitionEntries)
  ]

private def siteDataJson : String :=
  let totalTheorems := allExamples.foldl (fun acc r => acc + r.manifest.theorems.length) 0
  let verifiedTheorems := allExamples.foldl (fun acc r =>
    acc + (r.manifest.theorems.filter (·.verified)).length) 0
  jsonObj [
    ("project", jsonStr "anicut"),
    ("leanVersion", jsonStr Lean.versionString),
    ("pipelineCount", toString allExamples.length),
    ("theoremCount", toString totalTheorems),
    ("verifiedTheoremCount", toString verifiedTheorems),
    ("pipelines", jsonArr (allExamples.map pipelineBundleJson)),
    ("gridArenaBoard", gridArenaBoardJson)
  ]

/-- Real Lean 4 kernel dependency graph capturing higher-order structures, invariants, upgrades, and proved contracts across all four examples. -/
private def anicutProofGraph : ProofGraphSpec :=
  kernelProofGraph% [
    -- Layer 0: External Anicut Reusable Building Blocks & Theorems
    (Anicut.Core.Invariant.holds_trace, "ext-holds-trace", "One-Step Rule Holds Forever", "external", "core", 0,
      "Reusable Anicut law: if a rule holds at the start and after every single action, it is guaranteed to hold after any sequence of actions.",
      "Invariant.holds_trace : Invariant m P -> forall xs, P (m.trace xs).1"),
    (Anicut.Core.crashLift, "ext-crash-lift", "Crash-Safe Server Wrapper", "external", "core", 0,
      "Wraps any pure backend with disk saving and crash recovery so sudden restarts never corrupt state.",
      "def crashLift (m : Machine I O) (codec : VerifiedCodec) (val : State -> Bool)"),
    (Anicut.Core.crashLift_invariant, "ext-crash-inv", "Rules Survive Crashes", "external", "core", 0,
      "Reusable Anicut theorem: any business rule proved for normal operation automatically survives crashes, wipes, and restarts.",
      "crashLift_invariant : Invariant m P -> Invariant (crashLift m codec val) (CrashInv P)"),
    (Anicut.Core.crashLift_crash_then_restore_eq, "ext-crash-eq", "Crash & Restore Recovers Exact State", "external", "core", 0,
      "Reusable Anicut theorem: crashing a server and replaying its saved checkpoint brings back the exact same memory state.",
      "crashLift_crash_then_restore_eq : restore (crash s) = s"),
    (Anicut.Core.VerifiedCodec, "ext-verified-codec", "Lossless Save & Load Contract", "external", "core", 0,
      "Bundles a serializer, a parser, and a proof that loading what you saved always gives back the exact original data.",
      "structure VerifiedCodec (D W : Type) where roundtrip : forall x, decode (encode x) = some x"),
    (Anicut.Core.MachineUpgrade.trace_commutes, "ext-trace-comm", "Old & New Versions Stay in Sync", "external", "core", 0,
      "Reusable upgrade theorem: replaying old events on the new server produces the exact same result as running them on the old server and migrating.",
      "MachineUpgrade.trace_commutes : (m2.trace (xs.map upcast)).1 = migrate (m1.trace xs).1"),
    (Anicut.Distributed.schemaDb_migrate_conserves_dbIntSumOver, "ext-db-conserve", "DB Upgrade Keeps Totals Exact", "external", "core", 0,
      "Reusable database theorem: upgrading every row in a database preserves total quantities across all records with zero drift.",
      "schemaDb_migrate_conserves_dbIntSumOver : dbIntSumOver after ks = dbIntSumOver before ks"),
    (Anicut.Core.VersionedCodec.decodes_historical, "ext-vcodec-dec", "Old Backups Always Open Cleanly", "external", "core", 0,
      "Reusable upgrade theorem: any saved file from an older release decodes into the exact upgraded format without failing.",
      "VersionedCodec.decodes_historical : decodeAny (vOld, encodeOld x) = some (migrate x)"),
    (Anicut.Distributed.versionedReceiver_forward_reject_zero_drop, "ext-fwd-reject", "Newer Clients Never Lose Data", "external", "core", 0,
      "Reusable rollout theorem: if a newer app talks to an older server, the server asks it to retry later without losing or corrupting the message.",
      "versionedReceiver_forward_reject_zero_drop : step s env = (s, [.upgradeRequired ...])"),
    (Anicut.Patterns.idempotentCausalReceiver, "ext-idem-rx", "Safe Wi-Fi Retry Wrapper", "external", "core", 0,
      "Wraps any server with per-device ordering and duplicate detection so flaky networks never double-apply an action.",
      "def idempotentCausalReceiver (m : Machine I O) : Machine (Envelope I) (ReceiverOut O)"),
    (Anicut.Patterns.causalIdem_duplicate_noop, "ext-idem-noop", "Duplicate Messages Do Nothing", "external", "core", 0,
      "Reusable network theorem: receiving the same event ID a second time leaves server state untouched and replays the saved receipt.",
      "causalIdem_duplicate_noop : lookupSeen s.seen id = some c -> step s env = (s, [.duplicate id c])"),
    (Anicut.Distributed.Reconcilable, "ext-reconcile", "Offline Preview & Merge Rule", "external", "core", 0,
      "Describes how an offline device can update its screen immediately and merge cleanly once the server confirms.",
      "structure Reconcilable (Server Client Op : Type)"),

    -- =====================================================================
    -- EXAMPLE 1: BANK LEDGER (4 architectural layers)
    -- =====================================================================
    -- Layer 1: Core State & Transition Logic
    (Examples.DoubleEntryLedger.ledgerStep, "led-step", "Transfer & Hold Rules", "system", "ledger", 1,
      "Handles every bank action one step at a time: transfers, pending holds, completing or canceling holds, and opening accounts.",
      "def ledgerStep (s : LedgerState) (cmd : LedgerCmd) : LedgerState x List LedgerOutput"),
    (Examples.DoubleEntryLedger.ledgerMachine, "sys-ledger", "Bank Ledger Core", "system", "ledger", 1,
      "The core bank ledger connecting the starting account balances with the transfer and hold rules.",
      "def ledgerMachine : Machine LedgerCmd LedgerOutput"),
    (Examples.DoubleEntryLedger.checkLedgerState, "led-validator", "Startup Backup Checker", "system", "ledger", 1,
      "Checks a saved backup file on startup to reject tampered or corrupted balances before the server accepts traffic.",
      "def checkLedgerState (s : LedgerState) : Bool"),

    -- Layer 2: Higher-Order Wrappers, Certified Codec & Step Invariant Bridge
    (Examples.DoubleEntryLedger.ledgerWireCodec, "led-codec", "Certified Backup Format", "migration", "ledger", 2,
      "Saves and loads account balances and pending holds with a mathematical proof that nothing is ever scrambled.",
      "def ledgerWireCodec : VerifiedCodec LedgerState WireBlob"),
    (Examples.DoubleEntryLedger.crashResilientLedger, "led-crash-sys", "Crash-Safe Bank Server", "system", "ledger", 2,
      "Combines the Bank Ledger Core, Certified Backup Format, and Startup Backup Checker into a crash-resilient server.",
      "def crashResilientLedger : Machine (CrashInput LedgerCmd) (CrashOutput LedgerOutput)"),
    (Examples.DoubleEntryLedger.ledger_inv, "led-step-inv", "Every Single Action Keeps Totals Exact", "theorem", "ledger", 2,
      "Proves that every individual transfer, hold, capture, or cancel preserves total money and keeps hold IDs consistent.",
      "theorem ledger_inv : Invariant ledgerMachine LedgerInv"),
    (Examples.DoubleEntryLedger.checkLedgerState_sound, "led-val-sound", "Backup Checker Guarantees Valid State", "theorem", "ledger", 2,
      "Proves that if the Startup Backup Checker accepts a file at boot, all bank conservation rules truly hold for that state.",
      "theorem checkLedgerState_sound : checkLedgerState s = true -> LedgerInv s"),

    -- Layer 3: Top-Level Laws & Spec Contract
    (Examples.DoubleEntryLedger.ledger_global_conservation, "thm-money", "Money Never Disappears", "theorem", "ledger", 3,
      "Guarantees that after any sequence of transfers, holds, or cancellations, total money across every account stays identical.",
      "forall cmds, ledgerTotalMoney (ledgerMachine.trace cmds).1 = initialSupply"),
    (Examples.DoubleEntryLedger.ledger_crash_safe_conservation, "thm-crash", "Money Stays Exact Across Crashes", "theorem", "ledger", 3,
      "Guarantees total money never drifts even across sudden server crashes, wiped memory, and disk backup restores.",
      "forall events, ledgerTotalMoney (crashResilientLedger.trace events).1.ram = initialSupply"),
    (Examples.DoubleEntryLedger.ledger_crash_then_restore_eq, "thm-crash-eq", "Crash & Restore Loses Zero Data", "theorem", "ledger", 3,
      "Guarantees that crashing and restoring from the saved log recovers the exact balances and holds from before the crash.",
      "restoreFromLog (crash cs) = cs"),
    (Examples.DoubleEntryLedger.ledger_no_overdraft_transfer, "thm-overdraft", "No Account Goes Negative", "theorem", "ledger", 3,
      "Guarantees any transfer larger than the sender balance is always rejected before a single cent moves.",
      "balanceOf s.accounts fromAcct < amount -> posted ... notin (ledgerStep s cmd).2"),
    (Examples.DoubleEntryLedger.ledger_idempotent_debits, "thm-idem-debit", "No Duplicate Payments", "theorem", "ledger", 3,
      "Guarantees the same payment ID can never be charged twice, no matter how many times a client retries.",
      "forall cmds, (debitTxIds (ledgerMachine.trace cmds).2).Nodup"),
    (Examples.DoubleEntryLedger.verifiedLedger, "ctr-ledger", "Locked Bank Ledger Contract", "theorem", "ledger", 3,
      "The human-locked checklist in Spec.lean: Lean checks every rule above before the bank ledger is allowed to ship.",
      "def verifiedLedger : VerifiedLedger"),

    -- =====================================================================
    -- EXAMPLE 2: MULTI-VERSION CATALOG (v1 -> v2 -> v3)
    -- =====================================================================
    -- Layer 1: Versioned Systems
    (Examples.SchemaEvolutionDemo.catalogMachineV1, "sys-cat-v1", "Store Catalog v1 (Original)", "system", "upgrades", 1,
      "The first release of a store inventory system: tracks SKU, price, stock count, and an old legacyTaxCode.",
      "def catalogMachineV1 : Machine CmdV1 OutEvent"),
    (Examples.SchemaEvolutionDemo.catalogMachineV2, "sys-cat-v2", "Store Catalog v2 (+ Supplier ID)", "system", "upgrades", 1,
      "Second release: adds an optional supplierId field to every product without removing any existing data.",
      "def catalogMachineV2 : Machine CmdV2 OutEvent"),
    (Examples.SchemaEvolutionDemo.catalogMachineV3, "sys-cat-v3", "Store Catalog v3 (Clean Schema)", "system", "upgrades", 1,
      "Third release: retires the old legacyTaxCode field while keeping SKU, price, stock, and supplierId intact.",
      "def catalogMachineV3 : Machine CmdV3 OutEvent"),

    -- Layer 2: Higher-Order Migrations, Registry, Versioned Codec & MachineUpgrade
    (Examples.SchemaEvolutionDemo.itemMigrationV1ToV2, "thm-upg-12", "v1 to v2 Lossless Upgrade", "migration", "upgrades", 2,
      "Proves adding supplierId loses zero data: every v1 product upgrades to v2 and converts back cleanly.",
      "def itemMigrationV1ToV2 : LosslessMigration CatalogItemV1 CatalogItemV2"),
    (Examples.SchemaEvolutionDemo.itemMigrationV2ToV3, "thm-upg-23", "v2 to v3 Explicit Field Drop", "migration", "upgrades", 2,
      "Explicitly declares legacyTaxCode as removed while proving SKU, price, stock, and supplierId stay identical.",
      "def itemMigrationV2ToV3 : AuditedMigration CatalogItemV2 CatalogItemV3 KeptCatalogItem"),
    (Examples.SchemaEvolutionDemo.catalogSchemaRegistry, "upg-registry", "Version Chain (v1 -> v2 -> v3)", "migration", "upgrades", 2,
      "Chains the v1-to-v2 and v2-to-v3 upgrades together so any older product record can step cleanly up to v3.",
      "def catalogSchemaRegistry : SchemaRegistry CatalogSchema 1 3"),
    (Examples.SchemaEvolutionDemo.catalogVersionedCodec, "upg-vcodec", "Multi-Version Backup Reader", "migration", "upgrades", 2,
      "Reads saved files from v1, v2, or v3 and upgrades them automatically into the latest v3 format.",
      "def catalogVersionedCodec : VersionedCodec CatalogSchema 1 3 (List Int)"),
    (Examples.SchemaEvolutionDemo.catalogUpgradeV1ToV2, "upg-mupg", "v1-to-v2 Behavior Equivalence", "migration", "upgrades", 2,
      "Links every v1 stock or price action to its exact v2 counterpart so behavior never silently changes on upgrade.",
      "def catalogUpgradeV1ToV2 : MachineUpgrade catalogMachineV1 catalogMachineV2"),

    -- Layer 3: Cross-Version Theorems & Spec Contract
    (Examples.SchemaEvolutionDemo.catalog_v1_to_v2_replay, "thm-replay", "v1 History Replays Identically on v2", "theorem", "upgrades", 3,
      "Guarantees that running old v1 actions on a v2 server gives the exact same inventory as running them on v1 and upgrading.",
      "(machineV2.trace (xs.map upcast)).1 = mig12.up (machineV1.trace xs).1"),
    (Examples.SchemaEvolutionDemo.catalog_db_conserves_23, "thm-db-mig", "Database Stock Never Drifts on Upgrade", "theorem", "upgrades", 3,
      "Guarantees that upgrading the live database from v2 to v3 keeps total stock across every product completely unchanged.",
      "dbIntSumOver afterMigrate ks = dbIntSumOver beforeMigrate ks"),
    (Examples.SchemaEvolutionDemo.catalog_cold_upgrade_v1_to_v3, "thm-cold-upg", "v3 Server Opens Old v1 Backups", "theorem", "upgrades", 3,
      "Guarantees a brand-new v3 server can restart directly from a v1 disk backup and land in the exact migrated v3 state.",
      "codecV3.decodeAny (1, encodeV1 x) = some (mig23.up (mig12.up x))"),
    (Examples.SchemaEvolutionDemo.catalog_v4_forward_reject_zero_drop, "thm-roll-sync", "Rolling Upgrades Never Drop Orders", "theorem", "upgrades", 3,
      "Guarantees that during a rolling rollout, if a newer v4 client hits a v3 server, the server asks it to wait without dropping data.",
      "step s envV4 = (s, [.upgradeRequired eid 4 3])"),
    (Examples.SchemaEvolutionDemo.verifiedSchemaEvolutionDemo, "ctr-upgrades", "Locked Multi-Version Contract", "theorem", "upgrades", 3,
      "The human-locked checklist in Spec.lean: Lean verifies all three versions, upgrades, and cross-version rules before shipping.",
      "def verifiedSchemaEvolutionDemo : VerifiedSchemaEvolutionDemo"),

    -- =====================================================================
    -- EXAMPLE 3: OFFLINE SHOP (Distributed POS Sync)
    -- =====================================================================
    -- Layer 1: Core Domain Logic
    (Examples.OfflinePosSync.grandTotalCents, "pos-pricing", "Cart Total & Tax Calculator", "system", "shop", 1,
      "Exact integer-cents pricing formula shared between the server and offline cash registers so totals always match.",
      "def grandTotalCents (items : List LineItem) (discountPct taxPct : Nat) : Nat"),
    (Examples.OfflinePosSync.canAuthorizeDiscount, "pos-roles", "Cashier Permission Rules", "system", "shop", 1,
      "Checks whether a staff role is allowed to give a discount or refund, capping cashiers at 15 percent off.",
      "def canAuthorizeDiscount (role : Role) (discountPct : Nat) : Bool"),
    (Examples.OfflinePosSync.posInnerServer, "pos-inner", "Core Cash Register Logic", "system", "shop", 1,
      "Processes sales, restocks, refunds, and cash/card/credit totals inside the shop.",
      "def posInnerServer : Machine PosAction PosServerOut"),

    -- Layer 2: Higher-Order Network & Offline Merge Combinators
    (Examples.OfflinePosSync.posServer, "sys-pos", "Offline-Safe Shop Server", "system", "shop", 2,
      "Wraps the Core Cash Register Logic with the Safe Wi-Fi Retry Wrapper so offline registers can sync safely.",
      "def posServer : Machine PosEvent (ReceiverOut Nat PosServerOut)"),
    (Examples.OfflinePosSync.posReconcile, "pos-reconcile", "Offline Stock Merge Rule", "migration", "shop", 2,
      "Applies pending offline register sales on top of the latest server stock so cashiers always see accurate counts.",
      "def posReconcile : Reconcilable PosState (Nat -> Int) (Nat x Int)"),

    -- Layer 3: Proved Laws & Spec Contract
    (Examples.OfflinePosSync.pos_idempotent_sync_noop, "thm-pos-retry", "Wi-Fi Retries Never Double-Charge", "theorem", "shop", 3,
      "Guarantees that if spotty Wi-Fi sends the same sale twice, the server returns the original receipt without charging again.",
      "lookupSeen s.seen ev.eventId = some cached -> step s ev = (s, [.duplicate ...])"),
    (Examples.OfflinePosSync.pos_signed_inventory_conservation, "thm-pos-inv", "Offline Stock Always Adds Up", "theorem", "shop", 3,
      "Guarantees store stock for every item always equals starting stock minus sales plus restocks, even across offline sync.",
      "forall events k, serverStock k = initialStock k + netDelta events k"),
    (Examples.OfflinePosSync.pos_single_refund_per_sale, "thm-pos-refund", "Each Sale Can Only Be Refunded Once", "theorem", "shop", 3,
      "Guarantees no sale receipt can ever be refunded a second time, preventing accidental or duplicate payouts.",
      "forall events, (refundedOutIds (posServer.trace events).2).Nodup"),
    (Examples.OfflinePosSync.pos_role_guard_cashier, "thm-pos-guard", "Cashier Discount & Refund Guard", "theorem", "shop", 3,
      "Guarantees cashiers can never issue refunds or grant discounts above 15 percent.",
      "canAuthorizeRefund .cashier = false /\\ (disc > 15 -> canAuthorizeDiscount .cashier disc = false)"),
    (Examples.OfflinePosSync.pos_causal_and_rebase, "thm-pos-rebase", "Offline Registers Sync in Order", "theorem", "shop", 3,
      "Guarantees queued offline events sync in exact order per register and local stock previews match the server once synced.",
      "theorem pos_causal_and_rebase"),
    (Examples.OfflinePosSync.verifiedOfflinePos, "ctr-pos", "Locked Offline Shop Contract", "theorem", "shop", 3,
      "The human-locked checklist in Spec.lean: Lean verifies every register, pricing, refund, and sync rule before shipping.",
      "def verifiedOfflinePos : VerifiedOfflinePos"),

    -- =====================================================================
    -- EXAMPLE 4: UNWINNABLE MAZE (Reachability Invariant Proof)
    -- =====================================================================
    -- Layer 1: Board & Step Mechanics
    (Examples.GridArena.wrapStep, "maze-wrap", "Wrap-Around Movement", "system", "maze", 1,
      "Moves the player one tile up, down, left, or right, wrapping smoothly off one edge of the 5x5 board to the other.",
      "def wrapStep (p : Pos) (m : Move) : Pos"),
    (Examples.GridArena.gridStep, "maze-step", "Wall Collision Rules", "system", "maze", 1,
      "Checks whether the target tile is a wall; if blocked, keeps the player in place and emits a wall-bump event.",
      "def gridStep (p : Pos) (m : Move) : Pos x List GameOutput"),
    (Examples.GridArena.gridArenaMachine, "sys-maze", "5x5 Wrap-Around Maze", "system", "maze", 1,
      "The full maze game starting at the top-left corner (0, 0) with the flag walled off at (4, 4).",
      "def gridArenaMachine : Machine Move GameOutput"),

    -- Layer 2: Reachability Invariant Bridge
    (Examples.GridArena.SafePos, "maze-safe-pred", "Reachable Region Rule", "migration", "maze", 2,
      "Defines the set of board tiles outside the walled-off flag corner that the player is allowed to occupy.",
      "def SafePos (p : Pos) : Prop"),
    (Examples.GridArena.gridArena_safe_inv, "maze-safe-inv", "No Single Move Can Cross the Walls", "theorem", "maze", 2,
      "Proves that from any reachable tile, stepping in any direction (even wrapping around the board edge) stays outside the flag.",
      "theorem gridArena_safe_inv : Invariant gridArenaMachine SafePos"),

    -- Layer 3: Proved Laws & Spec Contract
    (Examples.GridArena.gridArena_you_cant_win, "thm-maze-win", "Flag Is Proved Unreachable", "theorem", "maze", 3,
      "Guarantees no sequence of moves of any length can ever reach the flag, without needing to brute-force paths.",
      "forall moves : List Move, isWon (gridArenaMachine.trace moves).1 = false"),
    (Examples.GridArena.gridArena_never_emits_victory, "thm-maze-vic", "Victory Event Never Fires", "theorem", "maze", 3,
      "Guarantees the game can never emit a win event under any sequence of player inputs.",
      "forall moves p, GameOutput.victory p notin (gridArenaMachine.trace moves).2"),
    (Examples.GridArena.verifiedGridArena, "ctr-maze", "Locked Maze Contract", "theorem", "maze", 3,
      "The human-locked checklist in Spec.lean: Lean certifies unreachability, board bounds, and move handling.",
      "def verifiedGridArena : VerifiedGridArena")
  ]

def main : IO Unit := do
  let payload := siteDataJson
  IO.FS.createDirAll "docs/data"
  IO.FS.writeFile "docs/data/site-data.json" payload
  let js := "// Auto-generated by `lake exe anicut-site` from Lean 4 kernel manifests.\n" ++
            "// DO NOT EDIT BY HAND — regenerate with: lake exe anicut-site\n" ++
            "window.ANICUT_SITE_DATA = " ++ payload ++ ";\n"
  IO.FS.writeFile "docs/data/site-data.js" js
  let graphJson := anicutProofGraph.toJson
  IO.FS.writeFile "docs/data/proof-graph.json" graphJson
  let graphJs := "// Auto-generated by `lake exe anicut-site` from live Lean 4 kernel dependencies.\n" ++
                 "// DO NOT EDIT BY HAND — regenerate with: lake exe anicut-site\n" ++
                 "window.ANICUT_PROOF_GRAPH = " ++ graphJson ++ ";\n"
  IO.FS.writeFile "docs/data/proof-graph.js" graphJs
  IO.println s!"Generated docs/data/site-data.js ({payload.length} bytes) and docs/data/proof-graph.js ({anicutProofGraph.nodes.length} nodes, {anicutProofGraph.edges.length} kernel edges)."

end Examples.SiteGenerator

def main : IO Unit := Examples.SiteGenerator.main
