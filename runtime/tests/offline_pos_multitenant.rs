use anicut_runtime::ffi::{get_manifest_json, list_pipelines_json};
use anicut_runtime::tenant_pool::TenantActorPool;
use std::thread;

#[test]
fn offline_pos_manifest_and_registration() {
    let list = list_pipelines_json();
    assert!(
        list.contains("\"id\":\"offline-pos-sync\""),
        "Expected offline-pos-sync in registry: {list}"
    );
    let manifest = get_manifest_json("offline-pos-sync");
    assert!(manifest.contains("\"type\":\"list\""));
    assert!(manifest.contains("\"type\":\"object\""));
    assert!(manifest.contains("\"sync\":{"));
    assert!(manifest.contains("pos_signed_inventory_conservation"));
    assert!(manifest.contains("\"verified\":true"));
}

#[test]
fn multitenant_isolation_idempotency_causal_and_guards() {
    let pool = TenantActorPool::new("offline-pos-sync", 2);

    // 1. Parallel execution across Tenant A and Tenant B (zero cross-tenant leakage)
    let pool_a = pool.clone();
    let pool_b = pool.clone();

    let h_a = thread::spawn(move || {
        // Tenant A sells 25x SKU#1 (oversells past initial stock 20 -> -5, triggers oversellAudit!)
        let oversell_evt = r#"{"kind":"completeSale","deviceId":1,"seq":0,"eventId":1001,"saleId":5001,"items":[{"sku":1,"qty":25,"unitPriceCents":1000}],"discountPct":10,"taxPct":8,"payment":"cash","role":"cashier"}"#.to_string();
        pool_a.push_batch("shop-alpha", &[oversell_evt])
    });

    let h_b = thread::spawn(move || {
        // Tenant B sells 2x SKU#1 -> stock stays at 18
        let normal_evt = r#"{"kind":"completeSale","deviceId":1,"seq":0,"eventId":2001,"saleId":6001,"items":[{"sku":1,"qty":2,"unitPriceCents":1250}],"discountPct":0,"taxPct":10,"payment":"card","role":"cashier"}"#.to_string();
        pool_b.push_batch("shop-beta", &[normal_evt])
    });

    let resp_a = h_a.join().expect("tenant A thread");
    let resp_b = h_b.join().expect("tenant B thread");

    assert!(resp_a.contains("\"sku1Stock\":-5"), "Tenant A expected -5 stock: {resp_a}");
    assert!(resp_a.contains("\"port\":\"oversellAudit\""), "Tenant A expected oversellAudit: {resp_a}");
    assert!(resp_b.contains("\"sku1Stock\":18"), "Tenant B expected isolated 18 stock: {resp_b}");
    assert!(!resp_b.contains("oversellAudit"), "Tenant B should not have oversell: {resp_b}");

    // 2. Duplicate retry storm on Tenant A (eventId=1001) leaves stock at -5 and emits duplicate ACK
    let dup_evt = r#"{"kind":"completeSale","deviceId":1,"seq":0,"eventId":1001,"saleId":5001,"items":[{"sku":1,"qty":25,"unitPriceCents":1000}],"discountPct":10,"taxPct":8,"payment":"cash","role":"cashier"}"#.to_string();
    let dup_resp = pool.push_batch("shop-alpha", &[dup_evt.clone(), dup_evt]);
    assert!(dup_resp.contains("\"duplicate\":true"), "Expected duplicate ACK: {dup_resp}");
    assert!(dup_resp.contains("\"sku1Stock\":-5"), "Duplicate must not mutate stock: {dup_resp}");

    // 3. Out-of-order causal delivery on Tenant B: seq=2 arrives before seq=1
    let seq2 = r#"{"kind":"refundSale","deviceId":1,"seq":2,"eventId":2003,"saleId":6001,"role":"manager"}"#.to_string();
    let seq1 = r#"{"kind":"refundSale","deviceId":1,"seq":1,"eventId":2002,"saleId":6001,"role":"cashier"}"#.to_string();

    let buf_resp = pool.push_batch("shop-beta", &[seq2]);
    assert!(buf_resp.contains("bufferedOutOfOrder"), "seq=2 should buffer until seq=1 arrives: {buf_resp}");

    // Now seq=1 arrives (cashier refund rejected), which automatically drains seq=2 (manager refund succeeds!)
    let drain_resp = pool.push_batch("shop-beta", &[seq1]);
    assert!(drain_resp.contains("manager_required"), "seq=1 cashier refund must be rejected: {drain_resp}");
    assert!(drain_resp.contains("refundRecorded"), "seq=2 manager refund should auto-drain after seq=1: {drain_resp}");
    assert!(drain_resp.contains("\"sku1Stock\":20"), "Refund must restore SKU#1 stock to 20: {drain_resp}");

    // 4. At-most-once refund: second manager refund on sale 6001 must be rejected
    let second_refund = r#"{"kind":"refundSale","deviceId":1,"seq":3,"eventId":2004,"saleId":6001,"role":"manager"}"#.to_string();
    let ref2_resp = pool.push_batch("shop-beta", &[second_refund]);
    assert!(ref2_resp.contains("already_refunded"), "Second refund must be blocked: {ref2_resp}");

    // 5. Incremental pull sync returns deltas since cursor 0
    let pull_b = pool.pull_since("shop-beta", 0);
    assert!(pull_b.contains("\"deltas\":["), "Expected deltas array: {pull_b}");
    assert!(pull_b.contains("refundRecorded"), "Expected refundRecorded in pull deltas: {pull_b}");

    // 6. LRU eviction when 3rd tenant spawns with max_actors=2
    let evt_c = r#"{"kind":"restock","deviceId":1,"seq":0,"eventId":3001,"sku":1,"qty":5}"#.to_string();
    let resp_c = pool.push_batch("shop-gamma", &[evt_c]);
    assert!(resp_c.contains("\"skuStock\":25"), "Tenant C restock failed: {resp_c}");
    assert_eq!(pool.active_tenant_count(), 2, "Pool should enforce max_actors=2 via LRU eviction");
}
