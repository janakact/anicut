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
}
