use crate::ffi::{
    extract_routed_outputs, finalize_lean_thread, init_lean_thread, GenericVerifiedPipeline,
};
use crate::protocol::now_epoch_us;
use std::collections::HashMap;
use std::io::Write;
use std::net::TcpStream;
use std::sync::mpsc::{self, Sender};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

enum TenantMsg {
    Step {
        event_json: String,
        reply: Sender<StepOutcome>,
    },
    Shutdown,
}

struct StepOutcome {
    raw_json: String,
    routed: Vec<(String, String)>,
    inflight: u64,
    lean_us: u128,
}

struct TenantActor {
    tx: Sender<TenantMsg>,
    last_used: Instant,
}

#[derive(Default)]
struct TenantSyncLog {
    cursor: u64,
    entries: Vec<(u64, String)>,
    sse_clients: Vec<TcpStream>,
}

/// Multi-tenant keyed actor pool isolating each tenant (`shop_id` / `branch_id`) on its own
/// Lean 4 verified pipeline actor thread with LRU idle eviction, pull-sync cursors, and SSE streaming.
pub struct TenantActorPool {
    pipeline_id: String,
    max_actors: usize,
    actors: Mutex<HashMap<String, TenantActor>>,
    logs: Mutex<HashMap<String, TenantSyncLog>>,
}

impl TenantActorPool {
    pub fn new(pipeline_id: impl Into<String>, max_actors: usize) -> Arc<Self> {
        Arc::new(Self {
            pipeline_id: pipeline_id.into(),
            max_actors: max_actors.max(1),
            actors: Mutex::new(HashMap::new()),
            logs: Mutex::new(HashMap::new()),
        })
    }

    pub fn pipeline_id(&self) -> &str {
        &self.pipeline_id
    }

    pub fn active_tenant_count(&self) -> usize {
        self.actors.lock().map(|m| m.len()).unwrap_or(0)
    }

    fn get_or_spawn(&self, tenant_id: &str) -> Sender<TenantMsg> {
        let mut map = self.actors.lock().expect("actors mutex poisoned");
        if let Some(entry) = map.get_mut(tenant_id) {
            entry.last_used = Instant::now();
            return entry.tx.clone();
        }

        // LRU eviction if pool reached max_actors
        if map.len() >= self.max_actors {
            if let Some(lru_key) = map
                .iter()
                .min_by_key(|(_, v)| v.last_used)
                .map(|(k, _)| k.clone())
            {
                if let Some(evicted) = map.remove(&lru_key) {
                    let _ = evicted.tx.send(TenantMsg::Shutdown);
                }
            }
        }

        let (tx, rx) = mpsc::channel::<TenantMsg>();
        let pid = self.pipeline_id.clone();
        thread::spawn(move || {
            init_lean_thread();
            let mut lp = GenericVerifiedPipeline::new(&pid);
            for msg in rx {
                match msg {
                    TenantMsg::Step { event_json, reply } => {
                        let t0 = Instant::now();
                        let raw_json = lp.step_json(&event_json);
                        let lean_us = t0.elapsed().as_micros();
                        let inflight = lp.inflight();
                        let routed = extract_routed_outputs(&raw_json);
                        let _ = reply.send(StepOutcome {
                            raw_json,
                            routed,
                            inflight,
                            lean_us,
                        });
                    }
                    TenantMsg::Shutdown => break,
                }
            }
            drop(lp);
            finalize_lean_thread();
        });

        map.insert(
            tenant_id.to_string(),
            TenantActor {
                tx: tx.clone(),
                last_used: Instant::now(),
            },
        );
        tx
    }

    /// Step a single tenant actor with one or more queued client events, recording deltas
    /// for `GET /sync/pull` and broadcasting live updates to any SSE clients on `GET /sync/stream`.
    pub fn push_batch(&self, tenant_id: &str, events: &[String]) -> String {
        let tx = self.get_or_spawn(tenant_id);
        let mut results_json = Vec::with_capacity(events.len());
        let mut total_lean_us: u128 = 0;
        let mut last_inflight: u64 = 0;

        for ev in events {
            let (rtx, rrx) = mpsc::channel();
            if tx
                .send(TenantMsg::Step {
                    event_json: ev.clone(),
                    reply: rtx,
                })
                .is_err()
            {
                return "{\"ok\":false,\"error\":\"tenant actor unavailable\"}".to_string();
            }
            let Ok(out) = rrx.recv() else {
                return "{\"ok\":false,\"error\":\"tenant actor dropped reply\"}".to_string();
            };
            total_lean_us += out.lean_us;
            last_inflight = out.inflight;

            // Append routed outputs to tenant cursor log and push to SSE subscribers
            if let Ok(mut logs) = self.logs.lock() {
                let tlog = logs.entry(tenant_id.to_string()).or_default();
                for (_port_id, obj_json) in &out.routed {
                    tlog.cursor += 1;
                    let cur = tlog.cursor;
                    let delta = format!(
                        "{{\"cursor\":{cur},\"tenantId\":\"{}\",\"output\":{obj_json}}}",
                        escape_json(tenant_id)
                    );
                    tlog.entries.push((cur, delta.clone()));
                    let sse_frame = format!("id: {cur}\nevent: delta\ndata: {delta}\n\n");
                    tlog.sse_clients.retain_mut(|client| {
                        client.write_all(sse_frame.as_bytes()).is_ok() && client.flush().is_ok()
                    });
                }
            }

            results_json.push(out.raw_json);
        }

        let current_cursor = self
            .logs
            .lock()
            .ok()
            .and_then(|l| l.get(tenant_id).map(|t| t.cursor))
            .unwrap_or(0);

        format!(
            "{{\"ok\":true,\"tenantId\":\"{}\",\"cursor\":{current_cursor},\"processed\":{},\"inflight\":{last_inflight},\"leanUs\":{total_lean_us},\"serverEpochUs\":{},\"results\":[{}]}}",
            escape_json(tenant_id),
            results_json.len(),
            now_epoch_us(),
            results_json.join(",")
        )
    }

    /// Return all incremental deltas for `tenant_id` with `cursor > since_cursor`.
    pub fn pull_since(&self, tenant_id: &str, since_cursor: u64) -> String {
        let (cur, deltas) = if let Ok(logs) = self.logs.lock() {
            if let Some(tlog) = logs.get(tenant_id) {
                let items: Vec<String> = tlog
                    .entries
                    .iter()
                    .filter(|(c, _)| *c > since_cursor)
                    .map(|(_, json)| json.clone())
                    .collect();
                (tlog.cursor, items)
            } else {
                (0, Vec::new())
            }
        } else {
            (0, Vec::new())
        };

        format!(
            "{{\"ok\":true,\"tenantId\":\"{}\",\"cursor\":{cur},\"deltas\":[{}]}}",
            escape_json(tenant_id),
            deltas.join(",")
        )
    }

    /// Attach a live HTTP Server-Sent Events (SSE) stream subscribed to `tenant_id`.
    pub fn subscribe_sse(&self, tenant_id: &str, mut stream: TcpStream) {
        let cur = self
            .logs
            .lock()
            .ok()
            .and_then(|l| l.get(tenant_id).map(|t| t.cursor))
            .unwrap_or(0);
        let headers = concat!(
            "HTTP/1.1 200 OK\r\n",
            "Content-Type: text/event-stream\r\n",
            "Cache-Control: no-cache\r\n",
            "Connection: keep-alive\r\n",
            "Access-Control-Allow-Origin: *\r\n\r\n"
        );
        let init_evt = format!(
            "event: connected\ndata: {{\"tenantId\":\"{}\",\"cursor\":{cur}}}\n\n",
            escape_json(tenant_id)
        );
        if stream.write_all(headers.as_bytes()).is_err()
            || stream.write_all(init_evt.as_bytes()).is_err()
            || stream.flush().is_err()
        {
            return;
        }
        if let Ok(mut logs) = self.logs.lock() {
            logs.entry(tenant_id.to_string())
                .or_default()
                .sse_clients
                .push(stream);
        }
    }
}

fn escape_json(s: &str) -> String {
    s.replace('\\', "\\\\").replace('"', "\\\"")
}
