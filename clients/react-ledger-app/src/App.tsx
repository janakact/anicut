import React, { useEffect, useState } from 'react';
import {
  AccountRow,
  ConnectionState,
  ZILLA_BASE_URL,
  ZillaLedgerEvent,
  sendLedgerCommand,
  subscribeLedgerEvents,
} from './zillaClient';

const ACCOUNT_NAMES: Record<number, string> = {
  0: 'Treasury',
  1: 'Alice',
  2: 'Bob',
  3: 'Merchant',
};

function fmtUsd(cents: number): string {
  return `$${(cents / 100).toLocaleString('en-US', {
    minimumFractionDigits: 2,
    maximumFractionDigits: 2,
  })}`;
}

export function App() {
  const [conn, setConn] = useState<ConnectionState>('connecting');
  const [accounts, setAccounts] = useState<AccountRow[]>([]);
  const [filteredRows, setFilteredRows] = useState<AccountRow[] | null>(null);
  const [filteredMinCents, setFilteredMinCents] = useState<number>(30000);
  const [events, setEvents] = useState<ZillaLedgerEvent[]>([]);
  const [error, setError] = useState<string | null>(null);
  const [sending, setSending] = useState(false);

  // Transfer form state (amounts in cents)
  const [fromAcct, setFromAcct] = useState(1);
  const [toAcct, setToAcct] = useState(2);
  const [amountCents, setAmountCents] = useState(15000);
  const [queryMinCents, setQueryMinCents] = useState(30000);

  useEffect(() => {
    const unsubscribe = subscribeLedgerEvents(
      (ev) => {
        setEvents((prev) => [ev, ...prev].slice(0, 60));
        const p = ev.payload;
        if (p.kind === 'queryResult') {
          if (p.query.type === 'allAccounts') {
            setAccounts(p.rows);
          } else if (p.query.type === 'balanceAbove') {
            setFilteredMinCents(p.query.minBal);
            setFilteredRows(p.rows);
          }
        } else if (p.kind === 'transferPosted') {
          // Refresh PostgreSQL snapshot through Lean's verified query port
          void sendLedgerCommand({ kind: 'queryAllAccounts' }).catch(() => {});
        }
      },
      (status) => {
        setConn(status);
        if (status === 'connected') {
          void sendLedgerCommand({ kind: 'queryAllAccounts' }).catch(() => {});
        }
      },
    );
    return unsubscribe;
  }, []);

  async function dispatchCommand(cmd: Parameters<typeof sendLedgerCommand>[0]) {
    setError(null);
    setSending(true);
    try {
      await sendLedgerCommand(cmd);
    } catch (err) {
      setError(err instanceof Error ? err.message : String(err));
    } finally {
      setSending(false);
    }
  }

  function handleTransferSubmit(e: React.FormEvent) {
    e.preventDefault();
    void dispatchCommand({
      kind: 'transfer',
      fromAcct,
      toAcct,
      amount: amountCents,
    });
  }

  function handleQuerySubmit(e: React.FormEvent) {
    e.preventDefault();
    void dispatchCommand({
      kind: 'queryBalanceAbove',
      minBal: queryMinCents,
    });
  }

  const totalCents = accounts.reduce((acc, row) => acc + row.balance, 0);

  return (
    <div className="page">
      <header className="hdr">
        <div>
          <h1>Double-Entry Ledger</h1>
          <p className="sub">
            React → Zilla (<code>{ZILLA_BASE_URL}</code>) → Kafka → Lean 4 + Rust{' '}
            <code>db-backed-ledger</code> → PostgreSQL
          </p>
        </div>
        <div className="hdr-right">
          <span className={`pill pill-${conn}`}>
            <span className="dot" />
            Zilla SSE: {conn}
          </span>
          <button
            type="button"
            className="btn"
            disabled={sending}
            onClick={() => void dispatchCommand({ kind: 'queryAllAccounts' })}
          >
            Refresh Balances
          </button>
        </div>
      </header>

      {error && <div className="err-banner">{error}</div>}

      <main className="grid">
        {/* Left column: Write Transfer + SQL Read Pushdown */}
        <div className="col">
          <section className="panel">
            <h2>Atomic Double-Entry Transfer</h2>
            <p className="hint">
              Published via Zilla <code>POST /api/commands</code> → Kafka{' '}
              <code>ledger.commands</code>. Verified in Lean before PostgreSQL{' '}
              <code>BEGIN…COMMIT</code>.
            </p>
            <div className="presets">
              <button
                type="button"
                className="preset"
                onClick={() => {
                  setFromAcct(1);
                  setToAcct(2);
                  setAmountCents(15000);
                }}
              >
                $150 Alice → Bob
              </button>
              <button
                type="button"
                className="preset"
                onClick={() => {
                  setFromAcct(1);
                  setToAcct(2);
                  setAmountCents(99900);
                }}
              >
                $999 Overdraft Test
              </button>
              <button
                type="button"
                className="preset"
                onClick={() => {
                  setFromAcct(0);
                  setToAcct(3);
                  setAmountCents(20000);
                }}
              >
                $200 Treasury → Merchant
              </button>
            </div>
            <form onSubmit={handleTransferSubmit} className="form">
              <div className="row2">
                <label>
                  From Account
                  <select value={fromAcct} onChange={(e) => setFromAcct(Number(e.target.value))}>
                    {[0, 1, 2, 3].map((id) => (
                      <option key={id} value={id}>
                        #{id} {ACCOUNT_NAMES[id]}
                      </option>
                    ))}
                  </select>
                </label>
                <label>
                  To Account
                  <select value={toAcct} onChange={(e) => setToAcct(Number(e.target.value))}>
                    {[0, 1, 2, 3].map((id) => (
                      <option key={id} value={id}>
                        #{id} {ACCOUNT_NAMES[id]}
                      </option>
                    ))}
                  </select>
                </label>
              </div>
              <label>
                Amount (cents) — {fmtUsd(amountCents)}
                <input
                  type="number"
                  min={0}
                  step={100}
                  value={amountCents}
                  onChange={(e) => setAmountCents(Math.max(0, Number(e.target.value)))}
                />
              </label>
              <button type="submit" className="btn primary" disabled={sending}>
                Submit Transfer via Zilla
              </button>
            </form>
          </section>

          <section className="panel">
            <h2>PostgreSQL Read-Query Pushdown</h2>
            <p className="hint">
              Pushes <code>SELECT account_id, balance WHERE balance &gt;= $1</code> into
              PostgreSQL. Proved sound by <code>dbLedger_query_above_sound</code>.
            </p>
            <form onSubmit={handleQuerySubmit} className="form">
              <label>
                Minimum Balance (cents) — {fmtUsd(queryMinCents)}
                <input
                  type="number"
                  min={0}
                  step={5000}
                  value={queryMinCents}
                  onChange={(e) => setQueryMinCents(Math.max(0, Number(e.target.value)))}
                />
              </label>
              <button type="submit" className="btn" disabled={sending}>
                Run SQL Pushdown Query
              </button>
            </form>

            {filteredRows !== null && (
              <div className="query-box">
                <div className="query-hdr">
                  Matches with <code>balance ≥ {fmtUsd(filteredMinCents)}</code> ({filteredRows.length})
                </div>
                {filteredRows.length === 0 ? (
                  <p className="muted">No accounts match this threshold.</p>
                ) : (
                  <table className="tbl">
                    <thead>
                      <tr>
                        <th>Account</th>
                        <th className="num">Balance</th>
                      </tr>
                    </thead>
                    <tbody>
                      {filteredRows.map((r) => (
                        <tr key={r.accountId}>
                          <td>
                            #{r.accountId} {ACCOUNT_NAMES[r.accountId] ?? 'Account'}
                          </td>
                          <td className="num">{fmtUsd(r.balance)}</td>
                        </tr>
                      ))}
                    </tbody>
                  </table>
                )}
              </div>
            )}
          </section>
        </div>

        {/* Right column: PostgreSQL Account Balances + Live Zilla SSE Feed */}
        <div className="col">
          <section className="panel">
            <div className="panel-hdr">
              <h2>PostgreSQL Accounts</h2>
              <span className="conservation">
                Σ = {accounts.length > 0 ? fmtUsd(totalCents) : '—'}
              </span>
            </div>
            {accounts.length === 0 ? (
              <p className="muted">
                Waiting for <code>queryAllAccounts</code> result from Zilla SSE…
              </p>
            ) : (
              <table className="tbl">
                <thead>
                  <tr>
                    <th>ID</th>
                    <th>Owner</th>
                    <th className="num">Balance</th>
                  </tr>
                </thead>
                <tbody>
                  {accounts.map((row) => (
                    <tr key={row.accountId}>
                      <td className="mono">#{row.accountId}</td>
                      <td>{ACCOUNT_NAMES[row.accountId] ?? `Account ${row.accountId}`}</td>
                      <td className="num mono">{fmtUsd(row.balance)}</td>
                    </tr>
                  ))}
                </tbody>
              </table>
            )}
          </section>

          <section className="panel">
            <div className="panel-hdr">
              <h2>Live Zilla SSE Stream</h2>
              <span className="muted mono">{events.length} events</span>
            </div>
            <div className="feed">
              {events.length === 0 ? (
                <p className="muted">
                  Connected to <code>GET /api/events</code>. Submit a transfer or query to stream
                  verified events from Kafka.
                </p>
              ) : (
                events.map((ev, i) => (
                  <div
                    key={`${ev.seq ?? i}-${i}`}
                    className={`evt ${ev.port === 'rejected' ? 'evt-rej' : 'evt-ok'}`}
                  >
                    <div className="evt-meta">
                      <span>
                        <strong>{ev.payload.kind}</strong> · port: <code>{ev.port}</code>
                      </span>
                      <span>{ev.leanUs !== undefined ? `lean ${ev.leanUs}µs` : ''}</span>
                    </div>
                    <pre className="evt-body">{JSON.stringify(ev.payload)}</pre>
                  </div>
                ))
              )}
            </div>
          </section>
        </div>
      </main>
    </div>
  );
}
