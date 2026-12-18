use integration_runtime::ffi::parse_u64_field;
use integration_runtime::generic_ffi::{
    extract_manifest_port_ids, get_manifest_json, list_pipelines_json,
};
use integration_runtime::protocol::{now_epoch_us, now_hms_ms};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

const GENERIC_SIM_HTML: &str = include_str!("../../web/generic_simulator.html");

type SseClients = Arc<Mutex<Vec<TcpStream>>>;

struct IngressLink {
    writer: TcpStream,
    reader: BufReader<TcpStream>,
}

impl IngressLink {
    fn connect(host: &str, port: u16) -> Result<Self, String> {
        let addr = format!("{host}:{port}");
        let deadline = Instant::now() + Duration::from_secs(5);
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

    fn send_line(&mut self, line: &str) -> Result<String, String> {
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
            return Err("Pipeline server closed ingress connection".into());
        }
        Ok(resp.trim().to_string())
    }
}

fn spawn_egress_bridge(
    host: &str,
    port_num: u16,
    port_id: String,
    sse_clients: SseClients,
) -> Result<(), String> {
    let addr = format!("{host}:{port_num}");
    let deadline = Instant::now() + Duration::from_secs(5);
    let stream = loop {
        match TcpStream::connect(&addr) {
            Ok(s) => {
                let _ = s.set_nodelay(true);
                break s;
            }
            Err(e) => {
                if Instant::now() >= deadline {
                    return Err(format!("Timed out connecting to egress {addr} ({port_id}): {e}"));
                }
                thread::sleep(Duration::from_millis(30));
            }
        }
    };
    println!(
        "[{}] WEB-SIM subscribed to real TCP egress {}:{} (`{}`)",
        now_hms_ms(),
        host,
        port_num,
        port_id
    );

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
                    let srv_us = parse_u64_field(trimmed, "serverEpochUs").unwrap_or(0) as u128;
                    let wire_us = recv_epoch.saturating_sub(srv_us);
                    let body = trimmed.trim_end_matches('}');
                    let sse = format!("data: {body},\"wireUs\":{wire_us}}}\n\n");
                    if let Ok(mut guard) = sse_clients.lock() {
                        guard.retain_mut(|c| {
                            c.write_all(sse.as_bytes()).is_ok() && c.flush().is_ok()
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
    manifest_json: Arc<String>,
    ports_json: Arc<String>,
    pipelines_json: Arc<String>,
    ingress: Arc<Mutex<IngressLink>>,
    sse_clients: SseClients,
) {
    let _ = stream.set_nodelay(true);
    let mut reader = BufReader::new(stream.try_clone().expect("clone stream"));
    let mut req_line = String::new();
    if reader.read_line(&mut req_line).unwrap_or(0) == 0 {
        return;
    }
    let mut parts = req_line.split_whitespace();
    let method = parts.next().unwrap_or("");
    let path = parts.next().unwrap_or("/");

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
    let mut buf = vec![0u8; clen];
    if clen > 0 {
        let _ = reader.read_exact(&mut buf);
    }
    let body = String::from_utf8_lossy(&buf).to_string();

    match (method, path) {
        ("GET", "/") | ("GET", "/index.html") => {
            write_http(&mut stream, "200 OK", "text/html; charset=utf-8", GENERIC_SIM_HTML.as_bytes());
        }
        ("GET", "/api/manifest") => {
            write_http(&mut stream, "200 OK", "application/json", manifest_json.as_bytes());
        }
        ("GET", "/api/ports") => {
            write_http(&mut stream, "200 OK", "application/json", ports_json.as_bytes());
        }
        ("GET", "/api/pipelines") => {
            write_http(&mut stream, "200 OK", "application/json", pipelines_json.as_bytes());
        }
        ("GET", "/api/events") => {
            let hdr = "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nCache-Control: no-cache\r\nConnection: keep-alive\r\n\r\n: connected\n\n";
            if stream.write_all(hdr.as_bytes()).is_ok() && stream.flush().is_ok() {
                if let Ok(mut guard) = sse_clients.lock() {
                    guard.push(stream);
                }
            }
        }
        ("POST", "/api/step") => {
            let line = body.replace('\n', " ");
            match ingress.lock().unwrap().send_line(&line) {
                Ok(j) => write_http(&mut stream, "200 OK", "application/json", j.as_bytes()),
                Err(e) => write_http(
                    &mut stream,
                    "500 Internal Server Error",
                    "application/json",
                    format!("{{\"ok\":false,\"error\":\"{}\"}}", e.replace('"', "\\\"")).as_bytes(),
                ),
            }
        }
        ("POST", "/api/deliver") => {
            let idx = parse_u64_field(&body, "idx").unwrap_or(0);
            let cmd = format!("{{\"cmd\":\"deliver\",\"idx\":{idx}}}");
            match ingress.lock().unwrap().send_line(&cmd) {
                Ok(j) => write_http(&mut stream, "200 OK", "application/json", j.as_bytes()),
                Err(e) => write_http(
                    &mut stream,
                    "500 Internal Server Error",
                    "application/json",
                    format!("{{\"ok\":false,\"error\":\"{}\"}}", e.replace('"', "\\\"")).as_bytes(),
                ),
            }
        }
        ("POST", "/api/drain") => match ingress.lock().unwrap().send_line("{\"cmd\":\"drain\"}") {
            Ok(j) => write_http(&mut stream, "200 OK", "application/json", j.as_bytes()),
            Err(e) => write_http(
                &mut stream,
                "500 Internal Server Error",
                "application/json",
                format!("{{\"ok\":false,\"error\":\"{}\"}}", e.replace('"', "\\\"")).as_bytes(),
            ),
        },
        ("POST", "/api/status") => match ingress.lock().unwrap().send_line("{\"cmd\":\"status\"}") {
            Ok(j) => write_http(&mut stream, "200 OK", "application/json", j.as_bytes()),
            Err(e) => write_http(
                &mut stream,
                "500 Internal Server Error",
                "application/json",
                format!("{{\"ok\":false,\"error\":\"{}\"}}", e.replace('"', "\\\"")).as_bytes(),
            ),
        },
        ("POST", "/api/weight") => {
            let tid = parse_u64_field(&body, "targetId").unwrap_or(0);
            let cmd = format!("{{\"cmd\":\"weight\",\"targetId\":{tid}}}");
            match ingress.lock().unwrap().send_line(&cmd) {
                Ok(j) => write_http(&mut stream, "200 OK", "application/json", j.as_bytes()),
                Err(e) => write_http(
                    &mut stream,
                    "500 Internal Server Error",
                    "application/json",
                    format!("{{\"ok\":false,\"error\":\"{}\"}}", e.replace('"', "\\\"")).as_bytes(),
                ),
            }
        }
        _ => write_http(&mut stream, "404 Not Found", "text/plain", b"Not Found"),
    }
}

fn spawn_pipeline_server(pipeline_id: &str, host: &str, base_port: u16) -> Result<Child, String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let bin = exe
        .parent()
        .ok_or("cannot locate binary dir")?
        .join("pipeline_server");
    Command::new(&bin)
        .args([
            "--pipeline",
            pipeline_id,
            "--host",
            host,
            "--base-port",
            &base_port.to_string(),
        ])
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| format!("Failed spawning {}: {e}", bin.display()))
}

fn main() {
    let mut host = "127.0.0.1".to_string();
    let mut pipeline_id = "medical-pipeline".to_string();
    let mut base_port: u16 = 7200;
    let mut ui_port: u16 = 7082;
    let mut spawn_server = true;

    let args: Vec<String> = std::env::args().collect();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--pipeline" if i + 1 < args.len() => {
                pipeline_id = args[i + 1].clone();
                i += 2;
            }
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
                println!("Single-Source Generic Browser Simulator (Lean 4 → Rust → HTML)");
                println!("Usage: pipeline_web [--pipeline medical-pipeline|order-gateway] [--base-port 7200] [--ui-port 7082]");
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

    let mut _child: Option<Child> = None;
    if spawn_server {
        _child = Some(
            spawn_pipeline_server(&pipeline_id, &host, base_port)
                .expect("spawn pipeline_server"),
        );
    }

    let sse_clients: SseClients = Arc::new(Mutex::new(Vec::new()));
    let mut port_entries = Vec::new();
    for (idx, pid) in port_ids.iter().enumerate() {
        let pnum = base_port + 1 + (idx as u16);
        spawn_egress_bridge(&host, pnum, pid.clone(), sse_clients.clone())
            .expect("connect egress bridge");
        port_entries.push(format!("{{\"id\":\"{pid}\",\"port\":{pnum}}}"));
    }
    let ports_json = Arc::new(format!(
        "{{\"ingress\":{base_port},\"egress\":[{}]}}",
        port_entries.join(",")
    ));

    let ingress = Arc::new(Mutex::new(
        IngressLink::connect(&host, base_port).expect("connect ingress"),
    ));

    let ui_addr = format!("{host}:{ui_port}");
    let listener = TcpListener::bind(&ui_addr)
        .unwrap_or_else(|e| panic!("Failed binding UI on {ui_addr}: {e}"));

    println!("\n========================================================================");
    println!("  Single-Source Lean 4 Browser Simulator READY (`{pipeline_id}`)");
    println!("  Open in browser : http://{ui_addr}/");
    println!("  Compiled ports  : Ingress :{base_port} | {} Egress ports ({}..{})",
        port_ids.len(),
        base_port + 1,
        base_port + (port_ids.len() as u16)
    );
    println!("========================================================================\n");
    let _ = std::io::stdout().flush();

    for incoming in listener.incoming() {
        if let Ok(stream) = incoming {
            let m = manifest_json.clone();
            let pj = ports_json.clone();
            let pl = pipelines_json.clone();
            let ing = ingress.clone();
            let sse = sse_clients.clone();
            thread::spawn(move || handle_http(stream, m, pj, pl, ing, sse));
        }
    }
}
