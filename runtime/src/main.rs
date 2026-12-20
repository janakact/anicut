use integration_runtime::ffi::{
    extract_manifest_port_ids, extract_routed_outputs, get_manifest_json, list_pipelines_json,
    parse_string_field, GenericVerifiedPipeline,
};
use std::time::Instant;

fn run_compiled_demo(pipeline_id: &str) {
    let manifest = get_manifest_json(pipeline_id);
    let title = parse_string_field(&manifest, "title").unwrap_or_else(|_| pipeline_id.into());
    let ports = extract_manifest_port_ids(&manifest);
    let scenario = parse_string_field(&manifest, "sampleScenario").unwrap_or_default();

    println!("=== {title} (`{pipeline_id}`) ===");
    println!("  Compiled egress ports: {ports:?}");

    let mut lp = GenericVerifiedPipeline::new(pipeline_id);
    let mut total_out = 0usize;
    let t0 = Instant::now();
    for raw in scenario.lines().map(str::trim).filter(|l| !l.is_empty()) {
        let resp = if raw.starts_with('{') {
            lp.step_json(raw)
        } else if let Some(rest) = raw.strip_prefix("deliver ") {
            lp.deliver(rest.trim().parse().unwrap_or(0))
        } else if raw == "drain" {
            lp.drain()
        } else if let Some(rest) = raw.strip_prefix("weight ") {
            let tid = rest.trim().parse().unwrap_or(0);
            println!("  [weight({tid})] = {}", lp.weight(tid));
            continue;
        } else {
            continue;
        };
        for (port, obj) in extract_routed_outputs(&resp) {
            total_out += 1;
            println!("  -> [{port:<16}] {obj}");
        }
    }
    println!(
        "  Completed in {:.2} ms ({total_out} routed outputs, remaining inflight={})\n",
        t0.elapsed().as_secs_f64() * 1000.0,
        lp.inflight()
    );
}

fn main() {
    println!("Registered compiled Lean 4 pipelines:\n  {}\n", list_pipelines_json());
    run_compiled_demo("medical-pipeline");
    run_compiled_demo("widget-gadget");
    run_compiled_demo("order-gateway");
    run_compiled_demo("grid-arena");
    run_compiled_demo("double-entry-ledger");
    run_compiled_demo("db-backed-ledger");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn medical_pipeline_never_leaks_unconsented_or_restricted() {
        let mut lp = GenericVerifiedPipeline::new("medical-pipeline");
        let cases = [
            (r#"{"recordId":1,"patientName":"Alice","nationalId":"N1","age":30,"diagnosisCode":"J45","consented":true,"restricted":false}"#, "publicResearch"),
            (r#"{"recordId":2,"patientName":"Bob","nationalId":"N2","age":45,"diagnosisCode":"E11","consented":false,"restricted":false}"#, "hospitalVault"),
            (r#"{"recordId":3,"patientName":"Carol","nationalId":"N3","age":40,"diagnosisCode":"F32","consented":true,"restricted":true}"#, "hospitalVault"),
            (r#"{"recordId":4,"patientName":"Dave","nationalId":"N4","age":0,"diagnosisCode":"R51","consented":true,"restricted":false}"#, "invalidAudit"),
        ];
        for (input, expected_port) in cases {
            let resp = lp.step_json(input);
            let outs = extract_routed_outputs(&resp);
            assert_eq!(outs.len(), 1);
            assert_eq!(outs[0].0, expected_port);
            if expected_port == "publicResearch" {
                assert!(!outs[0].1.contains("Alice"));
                assert!(!outs[0].1.contains("N1"));
            }
        }
    }

    #[test]
    fn widget_gadget_isolates_correlations_and_prevents_duplicates() {
        let mut lp = GenericVerifiedPipeline::new("widget-gadget");
        let r1 = lp.step_json(r#"{"orderId":10,"sku":"W1","kind":"widget","qty":2}"#);
        assert!(extract_routed_outputs(&r1).is_empty());
        assert_eq!(lp.weight(10), 1);

        let r2 = lp.step_json(r#"{"orderId":10,"sku":"G1","kind":"gadget","qty":1}"#);
        let outs2 = extract_routed_outputs(&r2);
        assert_eq!(outs2.len(), 1);
        assert_eq!(outs2[0].0, "completed");
        assert_eq!(lp.weight(10), 0);

        let r3 = lp.step_json(r#"{"orderId":10,"sku":"W-DUP","kind":"widget","qty":1}"#);
        let outs3 = extract_routed_outputs(&r3);
        assert_eq!(outs3.len(), 1);
        assert_eq!(outs3[0].0, "lateDuplicate");
    }

    #[test]
    fn order_gateway_blocks_restricted_and_deduplicates_replays() {
        let mut lp = GenericVerifiedPipeline::new("order-gateway");

        // Restricted & invalid orders never produce clientReceipt
        for bad in [
            r#"{"orderId":1,"customerId":"u1","item":"x","amountCents":500,"risk":"highRisk"}"#,
            r#"{"orderId":2,"customerId":"u2","item":"y","amountCents":500,"risk":"sanctioned"}"#,
            r#"{"orderId":3,"customerId":"u3","item":"z","amountCents":500,"risk":"internalTest"}"#,
            r#"{"orderId":4,"customerId":"u4","item":"w","amountCents":0,"risk":"standard"}"#,
        ] {
            let outs = extract_routed_outputs(&lp.step_json(bad));
            assert_eq!(outs.len(), 1);
            assert_ne!(outs[0].0, "clientReceipt");
        }

        // Duplicate replay of order 77 yields exactly 1 clientReceipt and 2 duplicateAudit
        let req = r#"{"orderId":77,"customerId":"alice","item":"mouse","amountCents":5000,"risk":"standard"}"#;
        lp.step_json(req);
        lp.step_json(req);
        let drained = extract_routed_outputs(&lp.drain());
        let receipts = drained.iter().filter(|(p, _)| p == "clientReceipt").count();
        let audits = drained.iter().filter(|(p, _)| p == "duplicateAudit").count();
        assert_eq!(receipts, 1);
        assert_eq!(audits, 2);
        assert_eq!(lp.inflight(), 0);
        assert_eq!(lp.weight(77), 0);
    }

    #[test]
    fn grid_arena_never_wins_even_with_wrap_around() {
        let manifest = get_manifest_json("grid-arena");
        assert!(manifest.contains("gridArena_you_cant_win"));
        assert!(!manifest.contains("sorryAx"));

        let mut lp = GenericVerifiedPipeline::new("grid-arena");

        // Wrap-around cheat attempts directly from (0,0) hit sealed torus walls (4,0) and (0,4)
        let r_left = extract_routed_outputs(&lp.step_json(r#"{"move":"left"}"#));
        assert_eq!(r_left.len(), 1);
        assert_eq!(r_left[0].0, "hitWall");
        assert!(r_left[0].1.contains(r#""blockedAt":{"x":4,"y":0}"#));

        let r_up = extract_routed_outputs(&lp.step_json(r#"{"move":"up"}"#));
        assert_eq!(r_up.len(), 1);
        assert_eq!(r_up[0].0, "hitWall");
        assert!(r_up[0].1.contains(r#""blockedAt":{"x":0,"y":4}"#));

        // Open wrap-around moves still work seamlessly: (0,0) -> right -> (1,0) -> up -> (1,4)
        let r_right = extract_routed_outputs(&lp.step_json(r#"{"move":"right"}"#));
        assert_eq!(r_right[0].0, "moved");
        assert!(r_right[0].1.contains(r#""to":{"x":1,"y":0}"#));

        let r_wrap = extract_routed_outputs(&lp.step_json(r#"{"move":"up"}"#));
        assert_eq!(r_wrap[0].0, "moved");
        assert!(r_wrap[0].1.contains(r#""to":{"x":1,"y":4}"#));
        assert_eq!(lp.weight(0), 14);

        // Exhaustive mixed assault around the board never emits victory
        let attack = [
            "left", "right", "right", "right", "down", "down", "down", "right",
            "right", "down", "left", "up", "up", "right", "down", "left",
        ];
        for mv in attack {
            let outs = extract_routed_outputs(&lp.step_json(&format!(r#"{{"move":"{mv}"}}"#)));
            assert_eq!(outs.len(), 1);
            assert_ne!(outs[0].0, "victory");
        }
    }

    #[test]
    fn double_entry_ledger_conserves_money_across_crash_and_restore() {
        let manifest = get_manifest_json("double-entry-ledger");
        assert!(manifest.contains("ledger_crash_safe_conservation"));
        assert!(manifest.contains("ledgerWire_roundtrip"));
        assert!(!manifest.contains("sorryAx"));

        let mut lp = GenericVerifiedPipeline::new("double-entry-ledger");
        assert_eq!(lp.weight(9999), 175000);

        // 1. Valid transfer $150 (1 -> 2) emits committed + storageJournal checkpoint
        let r1 = extract_routed_outputs(&lp.step_json(
            r#"{"cmd":"transfer","txId":1001,"fromAcct":1,"toAcct":2,"amount":15000}"#,
        ));
        assert_eq!(r1.len(), 2);
        assert_eq!(r1[0].0, "committed");
        assert_eq!(r1[1].0, "storageJournal");
        assert_eq!(lp.weight(9999), 175000);
        assert_eq!(lp.weight(1), 35000);
        assert_eq!(lp.weight(2), 40000);

        // 2. Duplicate replay blocked
        let r_dup = extract_routed_outputs(&lp.step_json(
            r#"{"cmd":"transfer","txId":1001,"fromAcct":1,"toAcct":2,"amount":15000}"#,
        ));
        assert_eq!(r_dup[0].0, "rejected");
        assert!(r_dup[0].1.contains("duplicateTx"));

        // 3. Overdraft blocked
        let r_ov = extract_routed_outputs(&lp.step_json(
            r#"{"cmd":"transfer","txId":1002,"fromAcct":1,"toAcct":2,"amount":99900}"#,
        ));
        assert_eq!(r_ov[0].0, "rejected");
        assert!(r_ov[0].1.contains("insufficientFunds"));

        // 4. Two-phase hold $100 (1 -> 3)
        let r_h = extract_routed_outputs(&lp.step_json(
            r#"{"cmd":"hold","txId":2001,"fromAcct":1,"toAcct":3,"amount":10000}"#,
        ));
        assert_eq!(r_h[0].0, "pendingHold");
        assert_eq!(r_h[1].0, "storageJournal");
        assert_eq!(lp.inflight(), 1);
        assert_eq!(lp.weight(9999), 175000);

        // 5. Unexpected crash wipes RAM and blocks client commands while recovering
        let r_cr = extract_routed_outputs(&lp.step_json(r#"{"cmd":"crash"}"#));
        assert_eq!(r_cr[0].0, "storageJournal");
        assert!(r_cr[0].1.contains("crashed"));
        assert_eq!(lp.weight(9999), 175000);

        let r_blk = extract_routed_outputs(&lp.step_json(
            r#"{"cmd":"transfer","txId":1003,"fromAcct":2,"toAcct":3,"amount":5000}"#,
        ));
        assert_eq!(r_blk[0].0, "rejected");
        assert!(r_blk[0].1.contains("blockedRecovering"));

        // 6. Restore from persisted wire checkpoint & settle pre-crash hold #2001
        let r_res = extract_routed_outputs(&lp.step_json(r#"{"cmd":"restoreLog"}"#));
        assert_eq!(r_res[0].0, "storageJournal");
        assert!(r_res[0].1.contains("\"ok\":true"));
        assert_eq!(lp.inflight(), 1);
        assert_eq!(lp.weight(1), 25000);

        let r_post = extract_routed_outputs(&lp.step_json(r#"{"cmd":"postHold","txId":2001}"#));
        assert_eq!(r_post[0].0, "committed");
        assert!(r_post[0].1.contains("holdPosted"));
        assert_eq!(lp.weight(3), 10000);
        assert_eq!(lp.weight(9999), 175000);
        assert_eq!(lp.inflight(), 0);

        // 7. Re-posting hold #2001 rejected
        let r_post2 = extract_routed_outputs(&lp.step_json(r#"{"cmd":"postHold","txId":2001}"#));
        assert_eq!(r_post2[0].0, "rejected");
        assert_eq!(lp.weight(9999), 175000);
    }

    #[test]
    fn db_backed_ledger_protocol_and_toctou_guard() {
        let manifest = get_manifest_json("db-backed-ledger");
        assert!(manifest.contains("dbLedger_conservation"));
        assert!(manifest.contains("dbLedger_query_above_sound"));
        assert!(!manifest.contains("sorryAx"));

        let mut lp = GenericVerifiedPipeline::new("db-backed-ledger");

        // 1. Transfer emits DbQuery.getPair and sets busy lock
        let r1 = extract_routed_outputs(&lp.step_json(
            r#"{"kind":"transfer","fromAcct":1,"toAcct":2,"amount":15000}"#,
        ));
        assert_eq!(r1.len(), 1);
        assert_eq!(r1[0].0, "dbQuery");
        assert!(r1[0].1.contains("\"op\":\"getPair\""));
        assert_eq!(lp.inflight(), 1);

        // 2. Concurrent transfer while awaiting DB is blocked by TOCTOU guard
        let r_busy = extract_routed_outputs(&lp.step_json(
            r#"{"kind":"transfer","fromAcct":1,"toAcct":3,"amount":5000}"#,
        ));
        assert_eq!(r_busy.len(), 1);
        assert_eq!(r_busy[0].0, "rejected");
        assert!(r_busy[0].1.contains("\"kind\":\"busy\""));

        // 3. External DB replies with balances -> Lean emits atomic DbQuery.tx
        let r_tx = extract_routed_outputs(&lp.step_json(
            r#"{"kind":"dbFoundPair","b1":50000,"b2":25000}"#,
        ));
        assert_eq!(r_tx.len(), 1);
        assert_eq!(r_tx[0].0, "dbQuery");
        assert!(r_tx[0].1.contains("\"op\":\"tx\""));

        // 4. External DB confirms commit -> Lean emits transferPosted and unlocks
        let r_done = extract_routed_outputs(&lp.step_json(r#"{"kind":"dbCommitted","ok":true}"#));
        assert_eq!(r_done.len(), 1);
        assert_eq!(r_done[0].0, "clientOut");
        assert!(r_done[0].1.contains("transferPosted"));
        assert_eq!(lp.inflight(), 0);

        // 5. Read query pushdown -> DbQuery.query -> dbRows -> clientOut queryResult
        let r_q = extract_routed_outputs(&lp.step_json(
            r#"{"kind":"queryBalanceAbove","minBal":30000}"#,
        ));
        assert_eq!(r_q[0].0, "dbQuery");
        assert!(r_q[0].1.contains("balanceAbove"));

        let r_rows = extract_routed_outputs(&lp.step_json(
            r#"{"kind":"dbRows","rows":[[0,100000],[2,40000]]}"#,
        ));
        assert_eq!(r_rows[0].0, "clientOut");
        assert!(r_rows[0].1.contains("queryResult"));
        assert_eq!(lp.inflight(), 0);
    }
}
