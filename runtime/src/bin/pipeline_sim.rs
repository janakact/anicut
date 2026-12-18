use integration_runtime::ffi::{
    extract_manifest_port_ids, get_manifest_json, parse_string_field, parse_u64_field,
};
use integration_runtime::protocol::{now_epoch_us, now_hms_ms};
use std::collections::HashMap;
use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::net::TcpStream;
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

#[derive(Default)]
struct SimStats {
    lean_us: Vec<u64>,
    rtt_us: Vec<u64>,
    port_counts: HashMap<String, usize>,
}

fn connect_retry(addr: &str, timeout_ms: u64) -> Result<TcpStream, String> {
    let deadline = Instant::now() + Duration::from_millis(timeout_ms);
    loop {
        match TcpStream::connect(addr) {
            Ok(s) => {
                let _ = s.set_nodelay(true);
                return Ok(s);
            }
            Err(e) => {
                if Instant::now() >= deadline {
                    return Err(format!("Timed out connecting to {addr}: {e}"));
                }
                thread::sleep(Duration::from_millis(25));
            }
        }
    }
}

fn spawn_egress_reader(
    host: &str,
    port_num: u16,
    port_id: String,
    start: Instant,
    stats: Arc<Mutex<SimStats>>,
) -> Result<(), String> {
    let addr = format!("{host}:{port_num}");
    let stream = connect_retry(&addr, 4000)?;
    println!(
        "[{} | +{:>7.2}ms] CONNECTED egress :{} (`{}`)",
        now_hms_ms(),
        start.elapsed().as_secs_f64() * 1000.0,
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
                    let recv_us = now_epoch_us();
                    let trimmed = line.trim();
                    if trimmed.is_empty() {
                        continue;
                    }
                    let lu = parse_u64_field(trimmed, "leanUs").unwrap_or(0);
                    let srv_us = parse_u64_field(trimmed, "serverEpochUs").unwrap_or(0) as u128;
                    let wire_us = recv_us.saturating_sub(srv_us);
                    println!(
                        "[{} | +{:>7.2}ms] RECV  [PORT:{} {:<16}] lean={:>4}µs wire={:>4}µs | {}",
                        now_hms_ms(),
                        start.elapsed().as_secs_f64() * 1000.0,
                        port_num,
                        port_id,
                        lu,
                        wire_us,
                        trimmed
                    );
                    if let Ok(mut st) = stats.lock() {
                        *st.port_counts.entry(port_id.clone()).or_insert(0) += 1;
                    }
                }
            }
        }
    });
    Ok(())
}

fn spawn_server(pipeline_id: &str, host: &str, base_port: u16) -> Result<Child, String> {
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
        .stdout(Stdio::null())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| format!("Failed spawning {}: {e}", bin.display()))
}

fn summarize(xs: &[u64]) -> (u64, f64, u64) {
    if xs.is_empty() {
        return (0, 0.0, 0);
    }
    let min = *xs.iter().min().unwrap();
    let max = *xs.iter().max().unwrap();
    let avg = xs.iter().sum::<u64>() as f64 / xs.len() as f64;
    (min, avg, max)
}

fn main() {
    let mut host = "127.0.0.1".to_string();
    let mut base_port: u16 = 7400;
    let mut pipeline_id = "order-gateway".to_string();
    let mut scenario_path: Option<String> = None;
    let mut should_spawn = false;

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
            "--scenario" if i + 1 < args.len() => {
                scenario_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--spawn-server" => {
                should_spawn = true;
                i += 1;
            }
            "--help" | "-h" => {
                println!("Generic Multi-Port CLI Simulator (Lean 4 → Rust)");
                println!("Usage: pipeline_sim [--pipeline medical-pipeline|widget-gadget|order-gateway] [--spawn-server] [--base-port 7400] [--scenario <file>]");
                return;
            }
            other => {
                eprintln!("Unknown argument: {other}");
                std::process::exit(1);
            }
        }
    }

    let manifest = get_manifest_json(&pipeline_id);
    let title = parse_string_field(&manifest, "title").unwrap_or_else(|_| pipeline_id.clone());
    let port_ids = extract_manifest_port_ids(&manifest);

    let mut child: Option<Child> = None;
    if should_spawn {
        child = Some(spawn_server(&pipeline_id, &host, base_port).expect("spawn pipeline_server"));
    }

    let start = Instant::now();
    let stats = Arc::new(Mutex::new(SimStats::default()));
    println!("=== Multi-Port CLI Simulator: {title} (`{pipeline_id}`) ===");

    for (idx, pid) in port_ids.iter().enumerate() {
        let pnum = base_port + 1 + (idx as u16);
        spawn_egress_reader(&host, pnum, pid.clone(), start, stats.clone())
            .expect("connect egress");
    }

    let mut writer = connect_retry(&format!("{host}:{base_port}"), 4000).expect("connect ingress");
    let mut reader = BufReader::new(writer.try_clone().expect("clone ingress"));
    println!(
        "[{} | +{:>7.2}ms] CONNECTED ingress :{} (ready)\n",
        now_hms_ms(),
        start.elapsed().as_secs_f64() * 1000.0,
        base_port
    );
    thread::sleep(Duration::from_millis(40));

    let scenario_text = match scenario_path {
        Some(path) => fs::read_to_string(&path).expect("read scenario"),
        None => parse_string_field(&manifest, "sampleScenario").unwrap_or_default(),
    };

    for raw in scenario_text.lines().map(str::trim) {
        if raw.is_empty() || raw.starts_with('#') || raw.starts_with("//") {
            continue;
        }
        let cmd_json = if raw.starts_with('{') {
            raw.to_string()
        } else if let Some(rest) = raw.strip_prefix("deliver ") {
            let idx: u64 = rest.trim().parse().unwrap_or(0);
            format!("{{\"cmd\":\"deliver\",\"idx\":{idx}}}")
        } else if raw == "drain" {
            "{\"cmd\":\"drain\"}".to_string()
        } else if let Some(rest) = raw.strip_prefix("weight ") {
            let tid: u64 = rest.trim().parse().unwrap_or(0);
            format!("{{\"cmd\":\"weight\",\"targetId\":{tid}}}")
        } else if raw == "status" {
            "{\"cmd\":\"status\"}".to_string()
        } else {
            continue;
        };

        let t0 = Instant::now();
        writer.write_all(cmd_json.as_bytes()).expect("write");
        writer.write_all(b"\n").expect("write nl");
        writer.flush().expect("flush");
        let mut resp = String::new();
        reader.read_line(&mut resp).expect("read ack");
        let rtt = t0.elapsed().as_micros() as u64;
        let lu = parse_u64_field(&resp, "leanUs").unwrap_or(0);
        let inf = parse_u64_field(&resp, "inflight").unwrap_or(0);

        println!(
            "[{} | +{:>7.2}ms] SEND  [PORT:{} {:<16}] lean={:>4}µs rtt={:>4}µs inflight={} | {}",
            now_hms_ms(),
            start.elapsed().as_secs_f64() * 1000.0,
            base_port,
            "Ingress",
            lu,
            rtt,
            inf,
            raw
        );
        if let Ok(mut st) = stats.lock() {
            st.lean_us.push(lu);
            st.rtt_us.push(rtt);
        }
    }

    thread::sleep(Duration::from_millis(80));
    let st = stats.lock().unwrap();
    let (lmin, lavg, lmax) = summarize(&st.lean_us);
    let (rmin, ravg, rmax) = summarize(&st.rtt_us);
    println!("\n=== Timing & Egress Port Summary (`{pipeline_id}`) ===");
    println!("  Total wall time : {:.2} ms", start.elapsed().as_secs_f64() * 1000.0);
    println!("  Lean 4 FFI core : min={lmin}µs  avg={lavg:.1}µs  max={lmax}µs  (n={})", st.lean_us.len());
    println!("  TCP round-trip  : min={rmin}µs  avg={ravg:.1}µs  max={rmax}µs");
    for (idx, pid) in port_ids.iter().enumerate() {
        let pnum = base_port + 1 + (idx as u16);
        let c = st.port_counts.get(pid).copied().unwrap_or(0);
        println!("  - Port {:<5} {:<18}: {} message(s)", pnum, pid, c);
    }

    if let Some(mut c) = child {
        let _ = c.kill();
        let _ = c.wait();
    }
}
