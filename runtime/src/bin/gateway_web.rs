use integration_runtime::ffi::{parse_order_fields, parse_u64_field};
use integration_runtime::protocol::{now_epoch_us, now_hms_ms, order_to_json, PortMap};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

const SIMULATOR_HTML: &str = include_str!("../../web/simulator.html");

type SseClients = Arc<Mutex<Vec<TcpStream>>>;

struct IngressConn {
    writer: TcpStream,
    reader: BufReader<TcpStream>,
}

impl IngressConn {
    fn connect(host: &str, port: u16) -> Result<Self, String> {
        let addr = format!("{host}:{port}");
        let deadline = Instant::now() + Duration::from_secs(4);
        let writer = loop {
            match TcpStream::connect(&addr) {
                Ok(s) => {
                    let _ = s.set_nodelay(true);
                    break s;
                }
                Err(e) => {
                    if Instant::now() >= deadline {
                        return Err(format!("Timed out connecting to ingress {addr}: {e}"));
                    }
                    thread::sleep(Duration::from_millis(30));
                }
            }
        };
        let reader_s = writer.try_clone().map_err(|e| e.to_string())?;
        Ok(Self {
            writer,
            reader: BufReader::new(reader_s),
        })
    }

    fn send_json_line(&mut self, line: &str) -> Result<String, String> {
        self.writer
            .write_all(line.as_bytes())
            .and_then(|_| self.writer.write_all(b"\n"))
            .and_then(|_| self.writer.flush())
            .map_err(|e| format!("Ingress write error: {e}"))?;
        let mut resp = String::new();
        let n = self
            .reader
            .read_line(&mut resp)
            .map_err(|e| format!("Ingress read error: {e}"))?;
        if n == 0 {
            return Err("Gateway server closed ingress connection".into());
        }
        Ok(resp.trim().to_string())
    }
}

fn spawn_egress_bridge(
    host: &str,
    port: u16,
    port_name: &'static str,
    sse_clients: SseClients,
) -> Result<(), String> {
    let addr = format!("{host}:{port}");
    let deadline = Instant::now() + Duration::from_secs(4);
    let stream = loop {
        match TcpStream::connect(&addr) {
            Ok(s) => {
                let _ = s.set_nodelay(true);
                break s;
            }
            Err(e) => {
                if Instant::now() >= deadline {
                    return Err(format!("Timed out connecting to egress {addr} ({port_name}): {e}"));
                }
                thread::sleep(Duration::from_millis(30));
            }
        }
    };
    println!("[{}] WEB-SIM subscribed to real TCP egress {}:{} ({})", now_hms_ms(), host, port, port_name);

    thread::spawn(move || {
        let mut reader = BufReader::new(stream);
        let mut line = String::new();
        loop {
            line.clear();
            match reader.read_line(&mut line) {
                Ok(0) | Err(_) => break,
                Ok(_) => {
                    let recv_epoch = now_epoch_us();
                    let trimmed = line.trim();
                    if trimmed.is_empty() {
                        continue;
                    }
                    let lean_us = parse_u64_field(trimmed, "leanUs").unwrap_or(0);
                    let srv_us = parse_u64_field(trimmed, "serverEpochUs").unwrap_or(0) as u128;
                    let wire_us = recv_epoch.saturating_sub(srv_us);

                    let sse_payload = format!(
                        "data: {{\"portName\":\"{port_name}\",\"port\":{port},\"leanUs\":{lean_us},\"wireUs\":{wire_us},\"payload\":{trimmed}}}\n\n"
                    );
                    if let Ok(mut guard) = sse_clients.lock() {
                        guard.retain_mut(|client| {
                            client.write_all(sse_payload.as_bytes()).is_ok()
                                && client.flush().is_ok()
                        });
                    }
                }
            }
        }
    });
    Ok(())
}

fn write_http(stream: &mut TcpStream, status: &str, content_type: &str, body: &[u8]) {
    let hdr = format!(
        "HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nCache-Control: no-cache\r\nConnection: close\r\n\r\n",
        body.len()
    );
    let _ = stream.write_all(hdr.as_bytes());
    let _ = stream.write_all(body);
    let _ = stream.flush();
}

fn handle_http(
    mut stream: TcpStream,
    ports: PortMap,
    ingress: Arc<Mutex<IngressConn>>,
    sse_clients: SseClients,
) {
    let _ = stream.set_nodelay(true);
    let mut reader = BufReader::new(stream.try_clone().expect("clone http stream"));
    let mut req_line = String::new();
    if reader.read_line(&mut req_line).unwrap_or(0) == 0 {
        return;
    }
    let mut parts = req_line.split_whitespace();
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

    match (method, path) {
        ("GET", "/") | ("GET", "/index.html") => {
            write_http(&mut stream, "200 OK", "text/html; charset=utf-8", SIMULATOR_HTML.as_bytes());
        }
        ("GET", "/api/config") => {
            let cfg = format!(
                "{{\"ingress\":{},\"clientReceipt\":{},\"complianceReview\":{},\"invalidOrder\":{},\"duplicateAudit\":{}}}",
                ports.ingress,
                ports.client_receipt,
                ports.compliance_review,
                ports.invalid_order,
                ports.duplicate_audit
            );
            write_http(&mut stream, "200 OK", "application/json", cfg.as_bytes());
        }
        ("GET", "/api/events") => {
            let hdr = "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nCache-Control: no-cache\r\nConnection: keep-alive\r\n\r\n: connected\n\n";
            if stream.write_all(hdr.as_bytes()).is_ok() && stream.flush().is_ok() {
                if let Ok(mut guard) = sse_clients.lock() {
                    guard.push(stream);
                }
            }
        }
        ("POST", "/api/order") => {
            let res = parse_order_fields(&body).and_then(|req| {
                let inner = order_to_json(&req);
                let cmd = format!("{{\"cmd\":\"order\",{}", &inner[1..]);
                ingress.lock().unwrap().send_json_line(&cmd)
            });
            match res {
                Ok(json) => write_http(&mut stream, "200 OK", "application/json", json.as_bytes()),
                Err(e) => {
                    let err = format!("{{\"ok\":false,\"error\":\"{}\"}}", e.replace('"', "\\\""));
                    write_http(&mut stream, "400 Bad Request", "application/json", err.as_bytes());
                }
            }
        }
        ("POST", "/api/deliver") => {
            let idx = parse_u64_field(&body, "idx").unwrap_or(0);
            let cmd = format!("{{\"cmd\":\"deliver\",\"idx\":{idx}}}");
            match ingress.lock().unwrap().send_json_line(&cmd) {
                Ok(json) => write_http(&mut stream, "200 OK", "application/json", json.as_bytes()),
                Err(e) => {
                    let err = format!("{{\"ok\":false,\"error\":\"{}\"}}", e.replace('"', "\\\""));
                    write_http(&mut stream, "500 Internal Server Error", "application/json", err.as_bytes());
                }
            }
        }
        ("POST", "/api/drain") => match ingress.lock().unwrap().send_json_line("{\"cmd\":\"drain\"}") {
            Ok(json) => write_http(&mut stream, "200 OK", "application/json", json.as_bytes()),
            Err(e) => {
                let err = format!("{{\"ok\":false,\"error\":\"{}\"}}", e.replace('"', "\\\""));
                write_http(&mut stream, "500 Internal Server Error", "application/json", err.as_bytes());
            }
        },
        ("POST", "/api/status") => match ingress.lock().unwrap().send_json_line("{\"cmd\":\"status\"}") {
            Ok(json) => write_http(&mut stream, "200 OK", "application/json", json.as_bytes()),
            Err(e) => {
                let err = format!("{{\"ok\":false,\"error\":\"{}\"}}", e.replace('"', "\\\""));
                write_http(&mut stream, "500 Internal Server Error", "application/json", err.as_bytes());
            }
        },
        ("POST", "/api/weight") => {
            let res = parse_u64_field(&body, "orderId").and_then(|oid| {
                let cmd = format!("{{\"cmd\":\"weight\",\"orderId\":{oid}}}");
                ingress.lock().unwrap().send_json_line(&cmd)
            });
            match res {
                Ok(json) => write_http(&mut stream, "200 OK", "application/json", json.as_bytes()),
                Err(e) => {
                    let err = format!("{{\"ok\":false,\"error\":\"{}\"}}", e.replace('"', "\\\""));
                    write_http(&mut stream, "400 Bad Request", "application/json", err.as_bytes());
                }
            }
        }
        _ => {
            write_http(&mut stream, "404 Not Found", "text/plain", b"Not Found");
        }
    }
}

fn spawn_gateway_server(host: &str, base_port: u16) -> Result<Child, String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let server_bin = exe
        .parent()
        .ok_or("cannot locate binary dir")?
        .join("gateway_server");
    Command::new(&server_bin)
        .args(["--host", host, "--base-port", &base_port.to_string()])
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| format!("Failed spawning {}: {e}", server_bin.display()))
}

fn main() {
    let mut host = "127.0.0.1".to_string();
    let mut base_port: u16 = 7000;
    let mut ui_port: u16 = 7080;
    let mut spawn_server = true;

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
            "--ui-port" if i + 1 < args.len() => {
                ui_port = args[i + 1].parse().expect("invalid --ui-port");
                i += 2;
            }
            "--no-spawn" => {
                spawn_server = false;
                i += 1;
            }
            "--help" | "-h" => {
                println!("Browser Simulator UI for the Verified Lean 4 + Rust Gateway");
                println!("Usage: gateway_web [OPTIONS]");
                println!("  --host <ip>         Bind/connect host (default: 127.0.0.1)");
                println!("  --base-port <port>  Gateway core base port (default: 7000; uses 7000..7004)");
                println!("  --ui-port <port>    Browser UI HTTP port (default: 7080)");
                println!("  --no-spawn          Connect to an already-running `gateway_server`");
                return;
            }
            other => {
                eprintln!("Unknown argument: {other}");
                std::process::exit(1);
            }
        }
    }

    let mut _child_guard: Option<Child> = None;
    if spawn_server {
        println!(
            "[{}] WEB-SIM starting compiled `gateway_server` on {}:{}..{}...",
            now_hms_ms(),
            host,
            base_port,
            base_port + 4
        );
        _child_guard = Some(spawn_gateway_server(&host, base_port).expect("spawn gateway_server"));
    }

    let ports = PortMap::from_base(base_port);
    let sse_clients: SseClients = Arc::new(Mutex::new(Vec::new()));

    for (name, port) in ports.egress_ports() {
        spawn_egress_bridge(&host, port, name, sse_clients.clone())
            .unwrap_or_else(|e| panic!("Egress bridge failed: {e}"));
    }

    let ingress = Arc::new(Mutex::new(
        IngressConn::connect(&host, ports.ingress)
            .unwrap_or_else(|e| panic!("Ingress bridge failed: {e}")),
    ));

    let ui_addr = format!("{host}:{ui_port}");
    let listener = TcpListener::bind(&ui_addr)
        .unwrap_or_else(|e| panic!("Failed to bind web simulator on {ui_addr}: {e}"));

    println!("\n======================================================================");
    println!("  Verified Lean 4 + Rust Browser Simulator READY");
    println!("  Open in browser : http://{ui_addr}/");
    println!("  Core ports      : Ingress :{0} | Egress :{1} (Client), :{2} (Compliance), :{3} (DLQ), :{4} (Audit)",
        ports.ingress, ports.client_receipt, ports.compliance_review, ports.invalid_order, ports.duplicate_audit);
    println!("======================================================================\n");
    let _ = std::io::stdout().flush();

    for incoming in listener.incoming() {
        if let Ok(stream) = incoming {
            let ing = ingress.clone();
            let sse = sse_clients.clone();
            thread::spawn(move || handle_http(stream, ports, ing, sse));
        }
    }
}
