use integration_runtime::ffi::{GatewayOutput, OrderRequest, RiskTier, VerifiedOrderGateway};
use std::collections::HashSet;

fn main() {
    println!("=== Rust Runtime Driving Formally Verified Lean 4 Order & Payment Gateway ===\n");

    let mut gw = VerifiedOrderGateway::new();
    let mut all_outputs: Vec<GatewayOutput> = Vec::new();

    let orders = vec![
        OrderRequest {
            order_id: 101,
            customer_id: "alice".into(),
            item: "laptop".into(),
            amount_cents: 120_000,
            risk: RiskTier::Standard,
        },
        OrderRequest {
            order_id: 102,
            customer_id: "mallory".into(),
            item: "gold-bar".into(),
            amount_cents: 900_000,
            risk: RiskTier::Sanctioned,
        },
        OrderRequest {
            order_id: 103,
            customer_id: "qa-bot".into(),
            item: "probe".into(),
            amount_cents: 100,
            risk: RiskTier::InternalTest,
        },
        OrderRequest {
            order_id: 104,
            customer_id: "bob".into(),
            item: "zero-price-bug".into(),
            amount_cents: 0,
            risk: RiskTier::Standard,
        },
        OrderRequest {
            order_id: 105,
            customer_id: "carol".into(),
            item: "keyboard".into(),
            amount_cents: 15_000,
            risk: RiskTier::Standard,
        },
    ];

    println!("--- Step 1: Submitting 5 mixed orders into verified Lean core ---");
    for req in &orders {
        let outs = gw.submit_order(req);
        for o in &outs {
            println!("  [immediate] {o:?}");
        }
        all_outputs.extend(outs);
    }
    println!(
        "  In-flight internal messages queued in Scatter-Gather: {}\n",
        gw.inflight_count()
    );

    println!("--- Step 2: Delivering in-flight messages out-of-order (105 finishes before 101) ---");
    let reordered_schedule = [3u64, 2, 3, 2, 1, 0, 1, 0];
    for (step_idx, buf_idx) in reordered_schedule.iter().enumerate() {
        let outs = gw.deliver(*buf_idx);
        for o in &outs {
            println!("  [deliver step {step_idx}, idx {buf_idx}] {o:?}");
        }
        all_outputs.extend(outs);

        // Verify formal conservation invariant at EVERY intermediate step for Order 101!
        let state_w = gw.state_weight(101);
        let out_w: u64 = all_outputs.iter().map(|o| o.weight_for(101)).sum();
        assert_eq!(
            2,
            state_w + out_w,
            "Conservation violated for order 101 at step {step_idx}"
        );
    }
    assert_eq!(gw.inflight_count(), 0);

    // Runtime verification matching our Lean theorems:
    let client_ids: Vec<u64> = all_outputs
        .iter()
        .filter_map(|o| match o {
            GatewayOutput::ClientReceipt(r) => Some(r.order_id),
            _ => None,
        })
        .collect();
    println!("\n--- Step 3: Checking verified invariants at runtime ---");
    println!("  ClientReceipt orderIds: {client_ids:?}");
    assert_eq!(client_ids, vec![105, 101]);
    assert!(!client_ids.contains(&102), "Sanctioned order leaked to client!");
    assert!(!client_ids.contains(&103), "Internal test order leaked to client!");
    assert!(!client_ids.contains(&104), "Invalid order leaked to client!");

    let unique_ids: HashSet<u64> = client_ids.iter().copied().collect();
    assert_eq!(unique_ids.len(), client_ids.len(), "Duplicate client receipt!");

    for req in &orders {
        let in_w = 2u64;
        let st_w = gw.state_weight(req.order_id);
        let out_w: u64 = all_outputs.iter().map(|o| o.weight_for(req.order_id)).sum();
        assert_eq!(in_w, st_w + out_w);
        println!(
            "  Order {:3} conservation: input={in_w}, state={st_w}, output={out_w} (OK)",
            req.order_id
        );
    }

    println!("\n--- Step 4: Duplicate Replay Test (same orderId=201 submitted twice) ---");
    let dup_order = OrderRequest {
        order_id: 201,
        customer_id: "dave".into(),
        item: "monitor".into(),
        amount_cents: 45_000,
        risk: RiskTier::Standard,
    };
    let mut dup_outputs = Vec::new();
    dup_outputs.extend(gw.submit_order(&dup_order));
    dup_outputs.extend(gw.submit_order(&dup_order));
    dup_outputs.extend(gw.drain_fifo());
    for o in &dup_outputs {
        println!("  [replay] {o:?}");
    }
    let receipt_count = dup_outputs
        .iter()
        .filter(|o| matches!(o, GatewayOutput::ClientReceipt(r) if r.order_id == 201))
        .count();
    let audit_count = dup_outputs
        .iter()
        .filter(|o| matches!(o, GatewayOutput::DuplicateAudit { order_id: 201 }))
        .count();
    assert_eq!(receipt_count, 1, "Order 201 must complete at most once!");
    assert_eq!(audit_count, 2, "Duplicate replies must be audited, never lost!");
    let replay_out_w: u64 = dup_outputs.iter().map(|o| o.weight_for(201)).sum();
    assert_eq!(4, gw.state_weight(201) + replay_out_w);
    println!(
        "  Order 201 replay verified: receipts={receipt_count}, duplicateAudits={audit_count}, totalWeight={replay_out_w}/4 (OK)"
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn restricted_and_invalid_orders_never_produce_client_receipt() {
        let mut gw = VerifiedOrderGateway::new();
        let bad_orders = vec![
            OrderRequest {
                order_id: 1,
                customer_id: "u1".into(),
                item: "x".into(),
                amount_cents: 500,
                risk: RiskTier::HighRisk,
            },
            OrderRequest {
                order_id: 2,
                customer_id: "u2".into(),
                item: "y".into(),
                amount_cents: 500,
                risk: RiskTier::Sanctioned,
            },
            OrderRequest {
                order_id: 3,
                customer_id: "u3".into(),
                item: "z".into(),
                amount_cents: 500,
                risk: RiskTier::InternalTest,
            },
            OrderRequest {
                order_id: 4,
                customer_id: "u4".into(),
                item: "w".into(),
                amount_cents: 0,
                risk: RiskTier::Standard,
            },
        ];
        let mut outs = Vec::new();
        for o in &bad_orders {
            outs.extend(gw.submit_order(o));
        }
        outs.extend(gw.drain_fifo());
        assert!(
            !outs
                .iter()
                .any(|o| matches!(o, GatewayOutput::ClientReceipt(_))),
            "Restricted/invalid order unexpectedly produced a ClientReceipt: {outs:?}"
        );
        assert_eq!(outs.len(), 4);
    }

    #[test]
    fn duplicate_order_produces_single_receipt_and_conserves_weight() {
        let mut gw = VerifiedOrderGateway::new();
        let req = OrderRequest {
            order_id: 77,
            customer_id: "alice".into(),
            item: "mouse".into(),
            amount_cents: 5_000,
            risk: RiskTier::Standard,
        };
        let mut outs = Vec::new();
        outs.extend(gw.submit_order(&req));
        outs.extend(gw.submit_order(&req));
        outs.extend(gw.drain_fifo());

        let receipts = outs
            .iter()
            .filter(|o| matches!(o, GatewayOutput::ClientReceipt(r) if r.order_id == 77))
            .count();
        let audits = outs
            .iter()
            .filter(|o| matches!(o, GatewayOutput::DuplicateAudit { order_id: 77 }))
            .count();
        assert_eq!(receipts, 1);
        assert_eq!(audits, 2);
        let out_w: u64 = outs.iter().map(|o| o.weight_for(77)).sum();
        assert_eq!(4, gw.state_weight(77) + out_w);
    }
}
