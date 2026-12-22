import React, { useEffect, useState } from "react";
import {
  canAuthorizeDiscount,
  cartSubtotal,
  discountCents,
  grandTotalCents,
  rebaseSkuStock,
  type LineItem,
  type StockDelta,
} from "./generated/posKernel";
import { appendOutbox, clearOutbox, loadOutbox, type OutboxEnvelope } from "./outbox";

const SERVER_URL = "http://127.0.0.1:7200";

const CATALOG = [
  { sku: 1, name: "Ceylon Tea Tin (250g)", unitPriceCents: 1250 },
  { sku: 2, name: "Organic Rice Pack (5kg)", unitPriceCents: 1890 },
  { sku: 3, name: "Spice Gift Box", unitPriceCents: 2400 },
];

function fmtUsd(cents: number): string {
  const sign = cents < 0 ? "-" : "";
  const abs = Math.abs(cents);
  return `${sign}$${(abs / 100).toFixed(2)}`;
}

export function App() {
  const [tenantId, setTenantId] = useState("shop-alpha");
  const [online, setOnline] = useState(true);
  const [role, setRole] = useState<"cashier" | "manager">("cashier");
  const [discountPct, setDiscountPct] = useState(10);
  const [taxPct] = useState(8);
  const [payment, setPayment] = useState<"cash" | "card" | "credit">("cash");
  const [cart, setCart] = useState<LineItem[]>([{ sku: 1, qty: 2, unitPriceCents: 1250 }]);
  const [outbox, setOutbox] = useState<OutboxEnvelope[]>([]);
  const [nextSeq, setNextSeq] = useState(0);
  const [serverStock, setServerStock] = useState<Record<number, number>>({ 1: 20, 2: 20, 3: 20 });
  const [syncLog, setSyncLog] = useState<string[]>([]);

  useEffect(() => {
    loadOutbox().then((rows) => {
      setOutbox(rows);
      if (rows.length > 0) {
        setNextSeq(Math.max(...rows.map((r) => r.seq)) + 1);
      }
    });
  }, []);

  useEffect(() => {
    if (!online) return;
    const es = new EventSource(`${SERVER_URL}/sync/stream?tenant=${encodeURIComponent(tenantId)}`);
    es.addEventListener("delta", (ev) => {
      try {
        const parsed = JSON.parse((ev as MessageEvent).data);
        const payload = parsed?.output?.payload;
        if (payload && typeof payload.sku1Stock === "number") {
          setServerStock((prev) => ({
            ...prev,
            1: payload.sku1Stock,
            2: typeof payload.sku2Stock === "number" ? payload.sku2Stock : prev[2],
          }));
        }
        setSyncLog((prev) => [`SSE cursor=${parsed.cursor}: ${parsed?.output?.port}`, ...prev.slice(0, 12)]);
      } catch {
        // ignore malformed frames
      }
    });
    return () => es.close();
  }, [online, tenantId]);

  const pendingDeltas: StockDelta[] = outbox.flatMap((e) => e.localDeltas);
  const sub = cartSubtotal(cart);
  const disc = discountCents(sub, discountPct);
  const total = grandTotalCents(cart, discountPct, taxPct);
  const allowed = canAuthorizeDiscount(role, discountPct);

  async function queueSale() {
    if (!allowed || cart.length === 0) return;
    const seq = nextSeq;
    const eventId = Date.now() % 1_000_000;
    const localDeltas: StockDelta[] = cart.map((it) => ({ sku: it.sku, delta: -it.qty }));
    const env: OutboxEnvelope = {
      kind: "completeSale",
      deviceId: 1,
      seq,
      eventId,
      saleId: eventId,
      items: cart,
      discountPct,
      taxPct,
      payment,
      role,
      localDeltas,
    };
    await appendOutbox(env);
    const updated = [...outbox, env];
    setOutbox(updated);
    setNextSeq(seq + 1);
    setSyncLog((prev) => [`Queued offline sale #${eventId} (seq=${seq}, total=${fmtUsd(total)})`, ...prev]);
    if (online) {
      await flushOutbox(updated, false);
    }
  }

  async function flushOutbox(itemsToSend = outbox, simulateDuplicateStorm = false) {
    if (itemsToSend.length === 0) return;
    const payloadEvents = simulateDuplicateStorm ? [...itemsToSend, ...itemsToSend] : itemsToSend;
    const res = await fetch(`${SERVER_URL}/sync/push`, {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ tenantId, events: payloadEvents }),
    });
    const data = await res.json();
    setSyncLog((prev) => [
      `Synced ${payloadEvents.length} envelope(s) -> cursor=${data.cursor} (lean=${data.leanUs}µs)`,
      ...prev,
    ]);
    await clearOutbox();
    setOutbox([]);
  }

  return (
    <div style={{ maxWidth: 960, margin: "32px auto", padding: "0 20px" }}>
      <header style={{ display: "flex", justifyContent: "space-between", alignItems: "center", marginBottom: 24 }}>
        <div>
          <h1 style={{ margin: 0, fontFamily: "Georgia, serif", color: "#144830" }}>Anicut Offline POS</h1>
          <p style={{ margin: "4px 0 0", color: "#425548", fontSize: 14 }}>
            Shared Lean 4 -&gt; TypeScript pricing &amp; rebase kernel + IndexedDB outbox
          </p>
        </div>
        <div style={{ display: "flex", gap: 10, alignItems: "center" }}>
          <input
            value={tenantId}
            onChange={(e) => setTenantId(e.target.value)}
            style={{ padding: "6px 10px", border: "1px solid #cbd5c0", borderRadius: 4 }}
            title="Tenant ID"
          />
          <button
            onClick={() => setOnline((v) => !v)}
            style={{
              padding: "8px 14px",
              borderRadius: 4,
              border: "none",
              cursor: "pointer",
              background: online ? "#1c6343" : "#8c6523",
              color: "#fff",
              fontWeight: 600,
            }}
          >
            {online ? "Online (SSE)" : "Offline Mode"}
          </button>
        </div>
      </header>

      <section style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 20 }}>
        <div style={{ background: "#f7faf3", border: "1px solid #d5decb", borderRadius: 6, padding: 20 }}>
          <h2 style={{ marginTop: 0, fontSize: 18 }}>Speculative Inventory (Rebased Locally)</h2>
          {CATALOG.map((item) => {
            const srv = serverStock[item.sku] ?? 0;
            const local = rebaseSkuStock(srv, item.sku, pendingDeltas);
            return (
              <div
                key={item.sku}
                style={{
                  display: "flex",
                  justifyContent: "space-between",
                  alignItems: "center",
                  padding: "10px 0",
                  borderBottom: "1px solid #e6ece0",
                }}
              >
                <div>
                  <strong>{item.name}</strong>
                  <div style={{ fontSize: 13, color: "#425548" }}>
                    {fmtUsd(item.unitPriceCents)} · Server: {srv} · Local Rebased:{" "}
                    <strong style={{ color: local < 0 ? "#8c6523" : "#144830" }}>{local}</strong>
                  </div>
                </div>
                <button
                  onClick={() =>
                    setCart((prev) => {
                      const existing = prev.find((x) => x.sku === item.sku);
                      if (existing) {
                        return prev.map((x) => (x.sku === item.sku ? { ...x, qty: x.qty + 1 } : x));
                      }
                      return [...prev, { sku: item.sku, qty: 1, unitPriceCents: item.unitPriceCents }];
                    })
                  }
                  style={{ padding: "6px 12px", background: "#1c6343", color: "#fff", border: "none", borderRadius: 4 }}
                >
                  + Add
                </button>
              </div>
            );
          })}
        </div>

        <div style={{ background: "#f7faf3", border: "1px solid #d5decb", borderRadius: 6, padding: 20 }}>
          <h2 style={{ marginTop: 0, fontSize: 18 }}>Checkout (Verified Lean Kernel Math)</h2>
          <div style={{ display: "flex", gap: 10, marginBottom: 12 }}>
            <select value={role} onChange={(e) => setRole(e.target.value as "cashier" | "manager")}>
              <option value="cashier">Cashier (max 15% off)</option>
              <option value="manager">Manager (up to 100% off)</option>
            </select>
            <input
              type="number"
              value={discountPct}
              onChange={(e) => setDiscountPct(Number(e.target.value) || 0)}
              style={{ width: 70 }}
            />
            <select value={payment} onChange={(e) => setPayment(e.target.value as "cash" | "card" | "credit")}>
              <option value="cash">Cash</option>
              <option value="card">Card</option>
              <option value="credit">Credit</option>
            </select>
          </div>
          <div style={{ fontFamily: "monospace", fontSize: 14, lineHeight: 1.7 }}>
            <div>Subtotal: {fmtUsd(sub)}</div>
            <div>Discount ({discountPct}%): -{fmtUsd(disc)}</div>
            <div>Grand Total (+{taxPct}% tax): <strong>{fmtUsd(total)}</strong></div>
            {!allowed && <div style={{ color: "#8c6523" }}>Blocked by verified role guard (&gt;15% needs manager)</div>}
          </div>
          <div style={{ display: "flex", gap: 8, marginTop: 14 }}>
            <button
              disabled={!allowed}
              onClick={queueSale}
              style={{
                padding: "8px 14px",
                background: allowed ? "#144830" : "#9aa89e",
                color: "#fff",
                border: "none",
                borderRadius: 4,
              }}
            >
              Complete Sale ({online ? "Sync Now" : "Queue Offline"})
            </button>
            <button
              disabled={!online || outbox.length === 0}
              onClick={() => flushOutbox(outbox, true)}
              style={{ padding: "8px 12px", background: "#8c6523", color: "#fff", border: "none", borderRadius: 4 }}
            >
              Sync (2x Retry Storm)
            </button>
          </div>
          <div style={{ marginTop: 12, fontSize: 13, color: "#425548" }}>
            IndexedDB Outbox: <strong>{outbox.length}</strong> pending envelope(s)
          </div>
        </div>
      </section>

      <section style={{ marginTop: 20, background: "#f7faf3", border: "1px solid #d5decb", borderRadius: 6, padding: 16 }}>
        <h3 style={{ marginTop: 0, fontSize: 15 }}>Sync &amp; SSE Log</h3>
        <pre style={{ margin: 0, fontSize: 12, color: "#17231b" }}>
          {syncLog.length === 0 ? "No events yet." : syncLog.join("\n")}
        </pre>
      </section>
    </div>
  );
}
