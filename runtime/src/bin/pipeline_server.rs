use anicut_runtime::ffi::{
    extract_json_array_for_key, extract_manifest_port_ids, extract_routed_outputs,
    get_manifest_json, list_pipelines_json, parse_string_field, parse_u64_field,
    split_top_level_objects, GenericVerifiedPipeline,
};
use anicut_runtime::protocol::{now_epoch_us, now_hms_ms};
use anicut_runtime::tenant_pool::TenantActorPool;
use std::collections::HashMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::mpsc::{self, Sender};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

type Subscribers = Arc<Mutex<Vec<TcpStream>>>;

struct DynamicEgressHub {
    ports: HashMap<String, (u16, Subscribers)>,
    ordered_ports: Vec<(String, u16)>,
}

impl DynamicEgressHub {
    fn start(host: &str, base_port: u16, port_ids: &[String]) -> Arc<Self> {
        let mut ports = HashMap::new();
        let mut ordered_ports = Vec::new();
        for (idx, port_id) in port_ids.iter().enumerate() {
            let port_num = base_port + 1 + (idx as u16);
            let subs: Subscribers = Arc::new(Mutex::new(Vec::new()));
            let addr = format!("{host}:{port_num}");
            let listener = TcpListener::bind(&addr)
                .unwrap_or_else(|e| panic!("Failed to bind egress port `{port_id}` on {addr}: {e}"));
            println!(
                "[{}] EGRESS  listening on {:<20} -> Lean port `{}`",
                now_hms_ms(),
                addr,
                port_id
            );
            let subs_clone = subs.clone();
            let pid_clone = port_id.clone();
            thread::spawn(move || {
                for incoming in listener.incoming() {
                    if let Ok(stream) = incoming {
                        let _ = stream.set_nodelay(true);
                        let peer = stream
                            .peer_addr()
                            .map(|a| a.to_string())
                            .unwrap_or_else(|_| "unknown".into());
                        println!(
                            "[{}] CONNECT client {} subscribed to egress :{} (`{}`)",
                            now_hms_ms(),
                            peer,
                            port_num,
                            pid_clone
                        );
                        if let Ok(mut guard) = subs_clone.lock() {
                            guard.push(stream);
                        }
                    }
                }
            });
            ports.insert(port_id.clone(), (port_num, subs));
            ordered_ports.push((port_id.clone(), port_num));
        }
        Arc::new(Self {
            ports,
            ordered_ports,
        })
    }

    fn ports_json(&self, ingress_port: u16) -> String {
        let items: Vec<String> = self
            .ordered_ports
            .iter()
            .map(|(id, num)| format!("{{\"id\":\"{id}\",\"port\":{num}}}"))
            .collect();
        format!(
            "{{\"ingress\":{ingress_port},\"egress\":[{}]}}",
            items.join(",")
        )
    }

    fn broadcast(&self, port_id: &str, routed_obj_json: &str, lean_us: u128, seq: u64) {
        let Some((port_num, subs)) = self.ports.get(port_id) else {
            return;
        };
        let ts_us = now_epoch_us();
        let trimmed = routed_obj_json.trim_end_matches('}');
        let line = format!(
            "{trimmed},\"tcpPort\":{port_num},\"seq\":{seq},\"leanUs\":{lean_us},\"serverEpochUs\":{ts_us}}}\n"
        );
        if let Ok(mut guard) = subs.lock() {
            guard.retain_mut(|client| {
                client.write_all(line.as_bytes()).is_ok() && client.flush().is_ok()
            });
        }
    }
}

enum CoreMsg {
    StepJson {
        input_json: String,
        reply: Sender<String>,
    },
    Deliver {
        idx: u64,
        reply: Sender<String>,
    },
    Drain {
        reply: Sender<String>,
    },
    Status {
        reply: Sender<String>,
    },
    Weight {
        target_id: u64,
        reply: Sender<String>,
    },
}

fn spawn_actor(pipeline_id: String, hub: Arc<DynamicEgressHub>) -> Sender<CoreMsg> {
    let (tx, rx) = mpsc::channel::<CoreMsg>();
    thread::spawn(move || {
        let mut lp = GenericVerifiedPipeline::new(&pipeline_id);
        let mut seq: u64 = 0;

        for msg in rx {
            match msg {
                CoreMsg::StepJson { input_json, reply } => {
                    let t0 = Instant::now();
                    let raw = lp.step_json(&input_json);
                    let lean_us = t0.elapsed().as_micros();
                    let inflight = lp.inflight();
                    let routed = extract_routed_outputs(&raw);
                    let count = routed.len();
                    for (port_id, obj_json) in &routed {
                        seq += 1;
                        hub.broadcast(port_id, obj_json, lean_us, seq);
                    }
                    println!(
                        "[{}] CORE    step({}) -> {} out(s), inflight={} [lean={}µs]",
                        now_hms_ms(),
                        pipeline_id,
                        count,
                        inflight,
                        lean_us
                    );
                    let body = raw.trim_end_matches('}');
                    let resp = format!(
                        "{body},\"emitted\":{count},\"inflight\":{inflight},\"leanUs\":{lean_us},\"serverEpochUs\":{}}}",
                        now_epoch_us()
                    );
                    let _ = reply.send(resp);
                }
                CoreMsg::Deliver { idx, reply } => {
                    let t0 = Instant::now();
                    let raw = lp.deliver(idx);
                    let lean_us = t0.elapsed().as_micros();
                    let inflight = lp.inflight();
                    let routed = extract_routed_outputs(&raw);
                    let count = routed.len();
                    for (port_id, obj_json) in &routed {
                        seq += 1;
                        hub.broadcast(port_id, obj_json, lean_us, seq);
                    }
                    println!(
                        "[{}] CORE    deliver(idx={}) -> {} out(s), inflight={} [lean={}µs]",
                        now_hms_ms(),
                        idx,
                        count,
                        inflight,
                        lean_us
                    );
                    let body = raw.trim_end_matches('}');
                    let resp = format!(
                        "{body},\"emitted\":{count},\"inflight\":{inflight},\"leanUs\":{lean_us},\"serverEpochUs\":{}}}",
                        now_epoch_us()
                    );
                    let _ = reply.send(resp);
                }
                CoreMsg::Drain { reply } => {
                    let t0 = Instant::now();
                    let raw = lp.drain();
                    let lean_us = t0.elapsed().as_micros();
                    let inflight = lp.inflight();
                    let routed = extract_routed_outputs(&raw);
                    let count = routed.len();
                    for (port_id, obj_json) in &routed {
                        seq += 1;
                        hub.broadcast(port_id, obj_json, lean_us, seq);
                    }
                    println!(
                        "[{}] CORE    drain() -> {} out(s), inflight={} [lean={}µs]",
                        now_hms_ms(),
                        count,
                        inflight,
                        lean_us
                    );
                    let body = raw.trim_end_matches('}');
                    let resp = format!(
                        "{body},\"emitted\":{count},\"inflight\":{inflight},\"leanUs\":{lean_us},\"serverEpochUs\":{}}}",
                        now_epoch_us()
                    );
                    let _ = reply.send(resp);
                }
                CoreMsg::Status { reply } => {
                    let t0 = Instant::now();
                    let inflight = lp.inflight();
                    let lean_us = t0.elapsed().as_micros();
                    let resp = format!(
                        "{{\"ok\":true,\"inflight\":{inflight},\"leanUs\":{lean_us},\"serverEpochUs\":{}}}",
                        now_epoch_us()
                    );
                    let _ = reply.send(resp);
                }
                CoreMsg::Weight { target_id, reply } => {
                    let t0 = Instant::now();
                    let w = lp.weight(target_id);
                    let lean_us = t0.elapsed().as_micros();
                    let resp = format!(
                        "{{\"ok\":true,\"targetId\":{target_id},\"stateWeight\":{w},\"leanUs\":{lean_us},\"serverEpochUs\":{}}}",
                        now_epoch_us()
                    );
                    let _ = reply.send(resp);
                }
            }
        }
    });
    tx
}

fn write_http_json(stream: &mut TcpStream, status: &str, body: &str) {
    let resp = format!(
        "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nAccess-Control-Allow-Origin: *\r\nAccess-Control-Allow-Methods: GET, POST, OPTIONS\r\nAccess-Control-Allow-Headers: Content-Type\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
        body.len()
    );
    let _ = stream.write_all(resp.as_bytes());
    let _ = stream.flush();
}

fn parse_query_param<'a>(path: &'a str, key: &str) -> Option<&'a str> {
    let (_, query) = path.split_once('?')?;
    for pair in query.split('&') {
        if let Some((k, v)) = pair.split_once('=') {
            if k == key {
                return Some(v);
            }
        }
    }
    None
}

fn handle_client(
    mut stream: TcpStream,
    core_tx: Sender<CoreMsg>,
    tenant_pool: Arc<TenantActorPool>,
    manifest_json: Arc<String>,
    pipelines_json: Arc<String>,
    ports_json: Arc<String>,
) {
    let _ = stream.set_nodelay(true);
    let mut reader = BufReader::new(stream.try_clone().expect("clone tcp"));
    let mut first = String::new();
    if reader.read_line(&mut first).unwrap_or(0) == 0 {
        return;
    }

    if first.starts_with("GET ") || first.starts_with("POST ") || first.starts_with("OPTIONS ") {
        let mut parts = first.split_whitespace();
        let method = parts.next().unwrap_or("");
        let full_path = parts.next().unwrap_or("/");
        let path_only = full_path.split('?').next().unwrap_or(full_path);
        let mut clen: usize = 0;
        loop {
            let mut hdr = String::new();
            if reader.read_line(&mut hdr).unwrap_or(0) == 0 {
                break;
            }
            if hdr.trim().is_empty() {
                break;
            }
            if let Some((k, v)) = hdr.trim().split_once(':') {
                if k.eq_ignore_ascii_case("content-length") {
                    clen = v.trim().parse().unwrap_or(0);
                }
            }
        }
        if method == "OPTIONS" {
            write_http_json(&mut stream, "204 No Content", "");
            return;
        }
        let mut body_buf = vec![0u8; clen];
        if clen > 0 {
            let _ = reader.read_exact(&mut body_buf);
        }
        let body = String::from_utf8_lossy(&body_buf).to_string();

        match (method, path_only) {
            ("GET", "/manifest") => write_http_json(&mut stream, "200 OK", &manifest_json),
            ("GET", "/pipelines") => write_http_json(&mut stream, "200 OK", &pipelines_json),
            ("GET", "/ports") => write_http_json(&mut stream, "200 OK", &ports_json),
            ("POST", "/sync/push") => {
                let tenant_id = parse_string_field(&body, "tenantId")
                    .or_else(|_| parse_string_field(&body, "tenant"))
                    .unwrap_or_else(|_| "default".to_string());
                let events = match extract_json_array_for_key(&body, "events") {
                    Some(arr) => split_top_level_objects(&arr),
                    None => vec![body.clone()],
                };
                let resp = tenant_pool.push_batch(&tenant_id, &events);
                write_http_json(&mut stream, "200 OK", &resp);
            }
            ("GET", "/sync/pull") => {
                let tenant_id = parse_query_param(full_path, "tenant").unwrap_or("default");
                let cursor: u64 = parse_query_param(full_path, "cursor")
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(0);
                let resp = tenant_pool.pull_since(tenant_id, cursor);
                write_http_json(&mut stream, "200 OK", &resp);
            }
            ("GET", "/sync/stream") => {
                let tenant_id = parse_query_param(full_path, "tenant").unwrap_or("default");
                tenant_pool.subscribe_sse(tenant_id, stream);
            }
            ("POST", "/step") => {
                let (rtx, rrx) = mpsc::channel();
                let _ = core_tx.send(CoreMsg::StepJson {
                    input_json: body,
                    reply: rtx,
                });
                let out = rrx.recv().unwrap_or_else(|_| "{\"ok\":false}".into());
                write_http_json(&mut stream, "200 OK", &out);
            }
            ("POST", "/deliver") => {
                let idx = parse_u64_field(&body, "idx").unwrap_or(0);
                let (rtx, rrx) = mpsc::channel();
                let _ = core_tx.send(CoreMsg::Deliver { idx, reply: rtx });
                let out = rrx.recv().unwrap_or_else(|_| "{\"ok\":false}".into());
                write_http_json(&mut stream, "200 OK", &out);
            }
            ("POST", "/drain") => {
                let (rtx, rrx) = mpsc::channel();
                let _ = core_tx.send(CoreMsg::Drain { reply: rtx });
                let out = rrx.recv().unwrap_or_else(|_| "{\"ok\":false}".into());
                write_http_json(&mut stream, "200 OK", &out);
            }
            ("GET", "/status") | ("POST", "/status") => {
                let (rtx, rrx) = mpsc::channel();
                let _ = core_tx.send(CoreMsg::Status { reply: rtx });
                let out = rrx.recv().unwrap_or_else(|_| "{\"ok\":false}".into());
                write_http_json(&mut stream, "200 OK", &out);
            }
            ("POST", "/weight") => {
                let tid = parse_u64_field(&body, "targetId")
                    .or_else(|_| parse_u64_field(&body, "orderId"))
                    .unwrap_or(0);
                let (rtx, rrx) = mpsc::channel();
                let _ = core_tx.send(CoreMsg::Weight {
                    target_id: tid,
                    reply: rtx,
                });
                let out = rrx.recv().unwrap_or_else(|_| "{\"ok\":false}".into());
                write_http_json(&mut stream, "200 OK", &out);
            }
            _ => write_http_json(&mut stream, "404 Not Found", "{\"ok\":false,\"error\":\"Not Found\"}"),
        }
        return;
    }

    // Persistent NDJSON TCP protocol (zero per-pipeline logic!)
    let mut line = first;
    loop {
        let trimmed = line.trim();
        if !trimmed.is_empty() {
            let (rtx, rrx) = mpsc::channel();
            let cmd = parse_string_field(trimmed, "cmd").unwrap_or_else(|_| "step".into());
            match cmd.as_str() {
                "deliver" => {
                    let idx = parse_u64_field(trimmed, "idx").unwrap_or(0);
                    let _ = core_tx.send(CoreMsg::Deliver { idx, reply: rtx });
                }
                "drain" => {
                    let _ = core_tx.send(CoreMsg::Drain { reply: rtx });
                }
                "status" => {
                    let _ = core_tx.send(CoreMsg::Status { reply: rtx });
                }
                "weight" => {
                    let tid = parse_u64_field(trimmed, "targetId")
                        .or_else(|_| parse_u64_field(trimmed, "orderId"))
                        .unwrap_or(0);
                    let _ = core_tx.send(CoreMsg::Weight {
                        target_id: tid,
                        reply: rtx,
                    });
                }
                _ => {
                    let _ = core_tx.send(CoreMsg::StepJson {
                        input_json: trimmed.to_string(),
                        reply: rtx,
                    });
                }
            }
            let reply = rrx.recv().unwrap_or_else(|_| "{\"ok\":false}".into());
            if stream.write_all(reply.as_bytes()).is_err()
                || stream.write_all(b"\n").is_err()
                || stream.flush().is_err()
            {
                break;
            }
        }
        line.clear();
        if reader.read_line(&mut line).unwrap_or(0) == 0 {
            break;
        }
    }
}

fn main() {
    let mut host = "127.0.0.1".to_string();
    let mut base_port: u16 = 7200;
    let mut pipeline_id = "order-gateway".to_string();
    let mut max_actors: usize = 128;

    let args: Vec<String> = std::env::args().collect();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--host" if i + 1 < args.len() => {
                host = args[i + 1].clone();
                i += 2;
            }
            "--base-port" if i + 1 < args.len() => {
                base_port = args[i + 1].parse().expect("invalid --base-port");
                i += 2;
            }
            "--pipeline" if i + 1 < args.len() => {
                pipeline_id = args[i + 1].clone();
                i += 2;
            }
            "--max-actors" if i + 1 < args.len() => {
                max_actors = args[i + 1].parse().expect("invalid --max-actors");
                i += 2;
            }
            "--list" => {
                println!("{}", list_pipelines_json());
                return;
            }
            "--help" | "-h" => {
                println!("Generic Single-Source Lean 4 Pipeline Server (TCP + Multi-Tenant HTTP/SSE Sync)");
                println!("Usage: pipeline_server [--pipeline offline-pos-sync|order-gateway|...] [--host 127.0.0.1] [--base-port 7200] [--max-actors 128] [--list]");
                return;
            }
            other => {
                eprintln!("Unknown argument: {other}");
                std::process::exit(1);
            }
        }
    }

    let manifest_json = Arc::new(get_manifest_json(&pipeline_id));
    let pipelines_json = Arc::new(list_pipelines_json());
    let port_ids = extract_manifest_port_ids(&manifest_json);

    println!("=== Generic Verified Lean 4 Pipeline Server (`{pipeline_id}`) ===");
    let hub = DynamicEgressHub::start(&host, base_port, &port_ids);
    let ports_json = Arc::new(hub.ports_json(base_port));
    let tenant_pool = TenantActorPool::new(pipeline_id.clone(), max_actors);
    let core_tx = spawn_actor(pipeline_id, hub);

    let ingress_addr = format!("{host}:{base_port}");
    let listener = TcpListener::bind(&ingress_addr)
        .unwrap_or_else(|e| panic!("Failed binding ingress on {ingress_addr}: {e}"));
    println!(
        "[{}] INGRESS listening on {:<20} -> HTTP/SSE Sync + NDJSON TCP (max_actors={})",
        now_hms_ms(),
        ingress_addr,
        max_actors
    );
    let _ = std::io::stdout().flush();

    for incoming in listener.incoming() {
        if let Ok(stream) = incoming {
            let tx = core_tx.clone();
            let tp = tenant_pool.clone();
            let m = manifest_json.clone();
            let p = pipelines_json.clone();
            let pj = ports_json.clone();
            thread::spawn(move || handle_client(stream, tx, tp, m, p, pj));
        }
    }
}
