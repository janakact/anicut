use integration_runtime::ffi::{
    parse_order_fields, parse_string_field, parse_u64_field, GatewayOutput, OrderRequest,
    VerifiedOrderGateway,
};
use integration_runtime::protocol::{now_epoch_us, now_hms_ms, PortMap};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::mpsc::{self, Sender};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

type Subscribers = Arc<Mutex<Vec<TcpStream>>>;

struct EgressHub {
    client_receipt: Subscribers,
    compliance_review: Subscribers,
    invalid_order: Subscribers,
    duplicate_audit: Subscribers,
}

impl EgressHub {
    fn new() -> Self {
        Self {
            client_receipt: Arc::new(Mutex::new(Vec::new())),
            compliance_review: Arc::new(Mutex::new(Vec::new())),
            invalid_order: Arc::new(Mutex::new(Vec::new())),
            duplicate_audit: Arc::new(Mutex::new(Vec::new())),
        }
    }

    fn spawn_port_listener(host: &str, port: u16, label: &'static str, subs: Subscribers) {
        let addr = format!("{host}:{port}");
        let listener = TcpListener::bind(&addr)
            .unwrap_or_else(|e| panic!("Failed to bind egress port {label} on {addr}: {e}"));
        println!("[{}] EGRESS  listening on {:<20} -> port {}", now_hms_ms(), addr, label);
        thread::spawn(move || {
            for incoming in listener.incoming() {
                match incoming {
                    Ok(stream) => {
                        let _ = stream.set_nodelay(true);
                        let peer = stream
                            .peer_addr()
                            .map(|a| a.to_string())
                            .unwrap_or_else(|_| "unknown".into());
                        println!(
                            "[{}] CONNECT client {} subscribed to egress port {} ({})",
                            now_hms_ms(),
                            peer,
                            port,
                            label
                        );
                        if let Ok(mut guard) = subs.lock() {
                            guard.push(stream);
                        }
                    }
                    Err(e) => eprintln!("[{}] Egress accept error on {}: {e}", now_hms_ms(), label),
                }
            }
        });
    }

    fn broadcast(&self, out: &GatewayOutput, lean_us: u128, seq: u64) {
        let subs = match out {
            GatewayOutput::ClientReceipt(_) => &self.client_receipt,
            GatewayOutput::ComplianceReview(_) => &self.compliance_review,
            GatewayOutput::InvalidOrder(_) => &self.invalid_order,
            GatewayOutput::DuplicateAudit { .. } => &self.duplicate_audit,
        };
        let ts_us = now_epoch_us();
        let inner = out.to_json();
        // Append server timing metadata cleanly into the flat JSON object.
        let body = inner.trim_end_matches('}');
        let line = format!(
            "{body},\"seq\":{seq},\"leanUs\":{lean_us},\"serverEpochUs\":{ts_us}}}\n"
        );

        if let Ok(mut guard) = subs.lock() {
            guard.retain_mut(|client| client.write_all(line.as_bytes()).is_ok() && client.flush().is_ok());
        }
    }
}

enum CoreRequest {
    SubmitOrder {
        req: OrderRequest,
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
        order_id: u64,
        reply: Sender<String>,
    },
}

fn spawn_lean_core_actor(hub: Arc<EgressHub>) -> Sender<CoreRequest> {
    let (tx, rx) = mpsc::channel::<CoreRequest>();
    thread::spawn(move || {
        // Initialize the compiled Lean 4 state machine exclusively on this dedicated actor thread.
        let mut gw = VerifiedOrderGateway::new();
        let mut seq: u64 = 0;

        for msg in rx {
            match msg {
                CoreRequest::SubmitOrder { req, reply } => {
                    let t0 = Instant::now();
                    let outs = gw.submit_order(&req);
                    let lean_us = t0.elapsed().as_micros();
                    let inflight = gw.inflight_count();
                    let count = outs.len();
                    for o in &outs {
                        seq += 1;
                        hub.broadcast(o, lean_us, seq);
                    }
                    println!(
                        "[{}] CORE    submit_order(id={}, risk={}, amt={}) -> {} out(s), inflight={} [lean={}µs]",
                        now_hms_ms(),
                        req.order_id,
                        req.risk.as_str(),
                        req.amount_cents,
                        count,
                        inflight,
                        lean_us
                    );
                    let resp = format!(
                        "{{\"ok\":true,\"op\":\"submit_order\",\"orderId\":{},\"emitted\":{},\"inflight\":{},\"leanUs\":{},\"serverEpochUs\":{}}}",
                        req.order_id,
                        count,
                        inflight,
                        lean_us,
                        now_epoch_us()
                    );
                    let _ = reply.send(resp);
                }
                CoreRequest::Deliver { idx, reply } => {
                    let t0 = Instant::now();
                    let outs = gw.deliver(idx);
                    let lean_us = t0.elapsed().as_micros();
                    let inflight = gw.inflight_count();
                    let count = outs.len();
                    for o in &outs {
                        seq += 1;
                        hub.broadcast(o, lean_us, seq);
                    }
                    println!(
                        "[{}] CORE    deliver(idx={}) -> {} out(s), inflight={} [lean={}µs]",
                        now_hms_ms(),
                        idx,
                        count,
                        inflight,
                        lean_us
                    );
                    let resp = format!(
                        "{{\"ok\":true,\"op\":\"deliver\",\"idx\":{},\"emitted\":{},\"inflight\":{},\"leanUs\":{},\"serverEpochUs\":{}}}",
                        idx,
                        count,
                        inflight,
                        lean_us,
                        now_epoch_us()
                    );
                    let _ = reply.send(resp);
                }
                CoreRequest::Drain { reply } => {
                    let t0 = Instant::now();
                    let outs = gw.drain_fifo();
                    let lean_us = t0.elapsed().as_micros();
                    let inflight = gw.inflight_count();
                    let count = outs.len();
                    for o in &outs {
                        seq += 1;
                        hub.broadcast(o, lean_us, seq);
                    }
                    println!(
                        "[{}] CORE    drain_fifo() -> {} out(s), inflight={} [lean={}µs]",
                        now_hms_ms(),
                        count,
                        inflight,
                        lean_us
                    );
                    let resp = format!(
                        "{{\"ok\":true,\"op\":\"drain\",\"emitted\":{},\"inflight\":{},\"leanUs\":{},\"serverEpochUs\":{}}}",
                        count,
                        inflight,
                        lean_us,
                        now_epoch_us()
                    );
                    let _ = reply.send(resp);
                }
                CoreRequest::Status { reply } => {
                    let t0 = Instant::now();
                    let inflight = gw.inflight_count();
                    let lean_us = t0.elapsed().as_micros();
                    let resp = format!(
                        "{{\"ok\":true,\"op\":\"status\",\"inflight\":{},\"leanUs\":{},\"serverEpochUs\":{}}}",
                        inflight,
                        lean_us,
                        now_epoch_us()
                    );
                    let _ = reply.send(resp);
                }
                CoreRequest::Weight { order_id, reply } => {
                    let t0 = Instant::now();
                    let w = gw.state_weight(order_id);
                    let lean_us = t0.elapsed().as_micros();
                    let resp = format!(
                        "{{\"ok\":true,\"op\":\"weight\",\"orderId\":{},\"stateWeight\":{},\"leanUs\":{},\"serverEpochUs\":{}}}",
                        order_id,
                        w,
                        lean_us,
                        now_epoch_us()
                    );
                    let _ = reply.send(resp);
                }
            }
        }
    });
    tx
}

fn dispatch_json_cmd(line: &str, core_tx: &Sender<CoreRequest>) -> Result<String, String> {
    let cmd = parse_string_field(line, "cmd")?;
    let (rtx, rrx) = mpsc::channel();
    match cmd.as_str() {
        "order" => {
            let req = parse_order_fields(line)?;
            core_tx
                .send(CoreRequest::SubmitOrder { req, reply: rtx })
                .map_err(|e| format!("Core actor offline: {e}"))?;
        }
        "deliver" => {
            let idx = parse_u64_field(line, "idx").unwrap_or(0);
            core_tx
                .send(CoreRequest::Deliver { idx, reply: rtx })
                .map_err(|e| format!("Core actor offline: {e}"))?;
        }
        "drain" => {
            core_tx
                .send(CoreRequest::Drain { reply: rtx })
                .map_err(|e| format!("Core actor offline: {e}"))?;
        }
        "status" => {
            core_tx
                .send(CoreRequest::Status { reply: rtx })
                .map_err(|e| format!("Core actor offline: {e}"))?;
        }
        "weight" => {
            let order_id = parse_u64_field(line, "orderId")?;
            core_tx
                .send(CoreRequest::Weight {
                    order_id,
                    reply: rtx,
                })
                .map_err(|e| format!("Core actor offline: {e}"))?;
        }
        other => return Err(format!("Unknown cmd `{other}`")),
    }
    rrx.recv().map_err(|e| format!("Core reply dropped: {e}"))
}

fn write_http_json(stream: &mut TcpStream, status: &str, body: &str) {
    let resp = format!(
        "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
        body.len()
    );
    let _ = stream.write_all(resp.as_bytes());
    let _ = stream.flush();
}

fn handle_ingress_client(mut stream: TcpStream, core_tx: Sender<CoreRequest>) {
    let _ = stream.set_nodelay(true);
    let mut reader = BufReader::new(stream.try_clone().expect("clone tcp stream"));
    let mut first_line = String::new();
    if reader.read_line(&mut first_line).unwrap_or(0) == 0 {
        return;
    }

    // Auto-detect HTTP/1.1 vs. persistent NDJSON line protocol!
    if first_line.starts_with("GET ") || first_line.starts_with("POST ") {
        let mut parts = first_line.split_whitespace();
        let method = parts.next().unwrap_or("");
        let path = parts.next().unwrap_or("/");
        let mut content_len: usize = 0;
        loop {
            let mut hdr = String::new();
            if reader.read_line(&mut hdr).unwrap_or(0) == 0 {
                break;
            }
            let t = hdr.trim();
            if t.is_empty() {
                break;
            }
            if let Some((k, v)) = t.split_once(':') {
                if k.eq_ignore_ascii_case("content-length") {
                    content_len = v.trim().parse().unwrap_or(0);
                }
            }
        }
        let mut body_buf = vec![0u8; content_len];
        if content_len > 0 {
            let _ = reader.read_exact(&mut body_buf);
        }
        let body = String::from_utf8_lossy(&body_buf).to_string();

        let (rtx, rrx) = mpsc::channel();
        let result: Result<String, String> = match (method, path) {
            ("POST", "/orders") => parse_order_fields(&body).and_then(|req| {
                core_tx
                    .send(CoreRequest::SubmitOrder { req, reply: rtx })
                    .map_err(|e| e.to_string())?;
                rrx.recv().map_err(|e| e.to_string())
            }),
            ("POST", "/deliver") => {
                let idx = parse_u64_field(&body, "idx").unwrap_or(0);
                core_tx
                    .send(CoreRequest::Deliver { idx, reply: rtx })
                    .map_err(|e| e.to_string())
                    .and_then(|_| rrx.recv().map_err(|e| e.to_string()))
            }
            ("POST", "/drain") => core_tx
                .send(CoreRequest::Drain { reply: rtx })
                .map_err(|e| e.to_string())
                .and_then(|_| rrx.recv().map_err(|e| e.to_string())),
            ("GET", "/status") => core_tx
                .send(CoreRequest::Status { reply: rtx })
                .map_err(|e| e.to_string())
                .and_then(|_| rrx.recv().map_err(|e| e.to_string())),
            ("GET", p) if p.starts_with("/weight?order_id=") => {
                let id_str = &p["/weight?order_id=".len()..];
                id_str
                    .parse::<u64>()
                    .map_err(|e| format!("Invalid order_id: {e}"))
                    .and_then(|order_id| {
                        core_tx
                            .send(CoreRequest::Weight {
                                order_id,
                                reply: rtx,
                            })
                            .map_err(|e| e.to_string())?;
                        rrx.recv().map_err(|e| e.to_string())
                    })
            }
            _ => Err(format!("Unsupported HTTP route: {method} {path}")),
        };

        match result {
            Ok(json) => write_http_json(&mut stream, "200 OK", &json),
            Err(err) => {
                let msg = format!("{{\"ok\":false,\"error\":\"{}\"}}", err.replace('"', "\\\""));
                write_http_json(&mut stream, "400 Bad Request", &msg);
            }
        }
        return;
    }

    // Persistent NDJSON TCP protocol (used by gateway_sim for lowest latency!)
    let mut line = first_line;
    loop {
        let trimmed = line.trim();
        if !trimmed.is_empty() {
            let reply_json = match dispatch_json_cmd(trimmed, &core_tx) {
                Ok(ok) => ok,
                Err(err) => format!("{{\"ok\":false,\"error\":\"{}\"}}", err.replace('"', "\\\"")),
            };
            if stream.write_all(reply_json.as_bytes()).is_err()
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
    let mut base_port: u16 = 7000;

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
            "--help" | "-h" => {
                println!("Usage: gateway_server [--host 127.0.0.1] [--base-port 7000]");
                println!("  base+0 : Ingress (HTTP/1.1 + NDJSON TCP)");
                println!("  base+1 : ClientReceipt Egress (TCP NDJSON stream)");
                println!("  base+2 : ComplianceReview Egress (TCP NDJSON stream)");
                println!("  base+3 : InvalidOrder DLQ Egress (TCP NDJSON stream)");
                println!("  base+4 : DuplicateAudit Egress (TCP NDJSON stream)");
                return;
            }
            other => {
                eprintln!("Unknown argument: {other}");
                std::process::exit(1);
            }
        }
    }

    let ports = PortMap::from_base(base_port);
    let hub = Arc::new(EgressHub::new());

    println!("=== Verified Lean 4 Order & Payment Gateway Server ===");
    EgressHub::spawn_port_listener(&host, ports.client_receipt, "ClientReceipt", hub.client_receipt.clone());
    EgressHub::spawn_port_listener(&host, ports.compliance_review, "ComplianceReview", hub.compliance_review.clone());
    EgressHub::spawn_port_listener(&host, ports.invalid_order, "InvalidOrder(DLQ)", hub.invalid_order.clone());
    EgressHub::spawn_port_listener(&host, ports.duplicate_audit, "DuplicateAudit", hub.duplicate_audit.clone());

    let core_tx = spawn_lean_core_actor(hub);

    let ingress_addr = format!("{host}:{}", ports.ingress);
    let ingress_listener = TcpListener::bind(&ingress_addr)
        .unwrap_or_else(|e| panic!("Failed to bind ingress on {ingress_addr}: {e}"));
    println!(
        "[{}] INGRESS listening on {:<20} -> HTTP + NDJSON TCP (ready!)",
        now_hms_ms(),
        ingress_addr
    );
    let _ = std::io::stdout().flush();

    for incoming in ingress_listener.incoming() {
        match incoming {
            Ok(stream) => {
                let tx = core_tx.clone();
                thread::spawn(move || handle_ingress_client(stream, tx));
            }
            Err(e) => eprintln!("[{}] Ingress accept error: {e}", now_hms_ms()),
        }
    }
}
