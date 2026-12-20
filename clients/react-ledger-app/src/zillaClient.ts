/// <reference types="vite/client" />

/**
 * Zilla HTTP + SSE Client for the Lean 4 Double-Entry Ledger (`db-backed-ledger`).
 *
 * Talks exclusively to Aklivity Zilla (`clients/zilla-gateway/zilla.yaml`):
 *   - POST /api/commands -> Kafka `ledger.commands` (Zilla `http-kafka`)
 *   - GET  /api/events   <- Kafka `ledger.events`   (Zilla `sse-kafka`)
 */

export const ZILLA_BASE_URL: string =
  (import.meta.env.VITE_ZILLA_URL as string | undefined)?.replace(/\/+$/, '') ||
  'http://127.0.0.1:7114';

export type LedgerCommand =
  | { kind: 'transfer'; fromAcct: number; toAcct: number; amount: number }
  | { kind: 'queryBalanceAbove'; minBal: number }
  | { kind: 'queryAllAccounts' };

export interface AccountRow {
  accountId: number;
  balance: number;
}

export type LedgerEventPayload =
  | { kind: 'transferPosted'; fromAcct: number; toAcct: number; amount: number }
  | { kind: 'transferRejected'; reason: string }
  | { kind: 'busy'; detail: string }
  | {
      kind: 'queryResult';
      query: { type: 'allAccounts' } | { type: 'balanceAbove'; minBal: number };
      rows: AccountRow[];
    };

export interface ZillaLedgerEvent {
  port: 'clientOut' | 'rejected' | string;
  seq?: number;
  leanUs?: number;
  ts?: number;
  payload: LedgerEventPayload;
}

export type ConnectionState = 'connecting' | 'connected' | 'reconnecting';

export async function sendLedgerCommand(cmd: LedgerCommand): Promise<void> {
  const resp = await fetch(`${ZILLA_BASE_URL}/api/commands`, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify(cmd),
  });
  if (!resp.ok) {
    const body = await resp.text().catch(() => '');
    throw new Error(`Zilla POST /api/commands failed (${resp.status}): ${body}`);
  }
}

export function subscribeLedgerEvents(
  onEvent: (ev: ZillaLedgerEvent) => void,
  onStatus: (status: ConnectionState) => void,
): () => void {
  onStatus('connecting');
  const es = new EventSource(`${ZILLA_BASE_URL}/api/events`);

  es.onopen = () => onStatus('connected');
  es.onerror = () => onStatus('reconnecting');
  es.onmessage = (msg) => {
    try {
      const parsed = JSON.parse(msg.data) as ZillaLedgerEvent;
      if (parsed && parsed.payload) {
        onEvent(parsed);
      }
    } catch {
      // Ignore non-JSON heartbeat frames
    }
  };

  return () => es.close();
}
