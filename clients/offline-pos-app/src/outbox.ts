import type { LineItem, StockDelta } from "./generated/posKernel";

export interface OutboxEnvelope {
  readonly kind: "completeSale" | "refundSale" | "restock";
  readonly deviceId: number;
  readonly seq: number;
  readonly eventId: number;
  readonly saleId?: number;
  readonly items?: readonly LineItem[];
  readonly discountPct?: number;
  readonly taxPct?: number;
  readonly payment?: "cash" | "card" | "credit";
  readonly role?: "cashier" | "manager";
  readonly sku?: number;
  readonly qty?: number;
  readonly localDeltas: readonly StockDelta[];
}

const DB_NAME = "anicut_offline_pos_v1";
const STORE = "outbox";

function openDb(): Promise<IDBDatabase> {
  return new Promise((resolve, reject) => {
    const req = indexedDB.open(DB_NAME, 1);
    req.onupgradeneeded = () => {
      if (!req.result.objectStoreNames.contains(STORE)) {
        req.result.createObjectStore(STORE, { keyPath: "eventId" });
      }
    };
    req.onsuccess = () => resolve(req.result);
    req.onerror = () => reject(req.error);
  });
}

export async function loadOutbox(): Promise<OutboxEnvelope[]> {
  const db = await openDb();
  return new Promise((resolve, reject) => {
    const tx = db.transaction(STORE, "readonly");
    const req = tx.objectStore(STORE).getAll();
    req.onsuccess = () => {
      const rows = (req.result as OutboxEnvelope[]).sort((a, b) => a.seq - b.seq);
      resolve(rows);
    };
    req.onerror = () => reject(req.error);
  });
}

export async function appendOutbox(env: OutboxEnvelope): Promise<void> {
  const db = await openDb();
  return new Promise((resolve, reject) => {
    const tx = db.transaction(STORE, "readwrite");
    tx.objectStore(STORE).put(env);
    tx.oncomplete = () => resolve();
    tx.onerror = () => reject(tx.error);
  });
}

export async function clearOutbox(): Promise<void> {
  const db = await openDb();
  return new Promise((resolve, reject) => {
    const tx = db.transaction(STORE, "readwrite");
    tx.objectStore(STORE).clear();
    tx.oncomplete = () => resolve();
    tx.onerror = () => reject(tx.error);
  });
}
