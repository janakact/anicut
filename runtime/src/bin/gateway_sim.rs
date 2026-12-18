use integration_runtime::ffi::{parse_u64_field, OrderRequest, RiskTier};
use integration_runtime::protocol::{
    now_epoch_us, now_hms_ms, order_to_json, parse_csv_order, parse_sim_command, PortMap, SimAction,
};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::{self, BufRead, BufReader, Write};
use std::net::TcpStream;
use std::process::{Child, Command, Stdio};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

#[derive(Default)]
struct SimStats {
    lean_latencies_us: Vec<u64>,
    rtt_latencies_us: Vec<u64>,
    egress_counts: HashMap<String, usize>,
    client_receipt_ids: Vec<u64>,
    submitted_restricted_or_invalid: HashSet<u64>,
    submitted_standard: HashSet<u64>,
    total_egress_events: usize,
}

fn connect_with_retry(addr: &str, timeout_ms: u64) -> Result<TcpStream, String> {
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

fn spawn_egress_listener(
    host: &str,
    port: u16,
    port_name: &'static str,
    sim_start: Instant,
    stats: Arc<Mutex<SimStats>>,
) -> Result<(), String> {
    let addr = format!("{host}:{port}");
    let stream = connect_with_retry(&addr, 3000)?;
    println!(
        "[{} | +{:>7.2}ms] CONNECTED egress port {:<5} ({})",
        now_hms_ms(),
        sim_start.elapsed().as_secs_f64() * 1000.0,
        port,
        port_name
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
                    let elapsed_ms = sim_start.elapsed().as_secs_f64() * 1000.0;
                    let trimmed = line.trim();
                    if trimmed.is_empty() {
                        continue;
                    }
                    let lean_us = parse_u64_field(trimmed, "leanUs").unwrap_or(0);
                    let srv_us = parse_u64_field(trimmed, "serverEpochUs").unwrap_or(0) as u128;
                    let wire_us = recv_epoch.saturating_sub(srv_us);
                    let oid = parse_u64_field(trimmed, "orderId").unwrap_or(0);

                    println!(
                        "[{} | +{:>7.2}ms] RECV  [PORT:{} {:<16}] lean={:>4}µs wire={:>4}µs | {}",
                        now_hms_ms(),
                        elapsed_ms,
                        port,
                        port_name,
                        lean_us,
                        wire_us,
                        trimmed
                    );

                    if let Ok(mut st) = stats.lock() {
                        *st.egress_counts.entry(port_name.to_string()).or_insert(0) += 1;
                        st.total_egress_events += 1;
                        if port_name == "clientReceipt" {
                            st.client_receipt_ids.push(oid);
                        }
                    }
                }
            }
        }
    });
    Ok(())
}

struct IngressClient {
    writer: TcpStream,
    reader: BufReader<TcpStream>,
}

impl IngressClient {
    fn connect(host: &str, port: u16) -> Result<Self, String> {
        let addr = format!("{host}:{port}");
        let writer = connect_with_retry(&addr, 3000)?;
        let reader_stream = writer
            .try_clone()
            .map_err(|e| format!("Failed cloning ingress socket: {e}"))?;
        Ok(Self {
            writer,
            reader: BufReader::new(reader_stream),
        })
    }

    fn send_cmd(&mut self, json_line: &str) -> Result<(String, u64), String> {
        let t0 = Instant::now();
        self.writer
            .write_all(json_line.as_bytes())
            .and_then(|_| self.writer.write_all(b"\n"))
            .and_then(|_| self.writer.flush())
            .map_err(|e| format!("Failed writing to ingress: {e}"))?;

        let mut resp = String::new();
        let n = self
            .reader
            .read_line(&mut resp)
            .map_err(|e| format!("Failed reading ingress response: {e}"))?;
        if n == 0 {
            return Err("Ingress server closed connection".into());
        }
        let rtt_us = t0.elapsed().as_micros() as u64;
        Ok((resp.trim().to_string(), rtt_us))
    }
}

fn execute_action(
    action: &SimAction,
    ingress: &mut IngressClient,
    ingress_port: u16,
    sim_start: Instant,
    stats: &Arc<Mutex<SimStats>>,
) -> Result<(), String> {
    let elapsed_ms = sim_start.elapsed().as_secs_f64() * 1000.0;
    match action {
        SimAction::SleepMs(ms) => {
            println!(
                "[{} | +{:>7.2}ms] SLEEP {}ms",
                now_hms_ms(),
                elapsed_ms,
                ms
            );
            thread::sleep(Duration::from_millis(*ms));
            Ok(())
        }
        SimAction::Order(req) => {
            if let Ok(mut st) = stats.lock() {
                if req.amount_cents == 0 || req.risk != RiskTier::Standard {
                    st.submitted_restricted_or_invalid.insert(req.order_id);
                } else {
                    st.submitted_standard.insert(req.order_id);
                }
            }
            let inner = order_to_json(req);
            let cmd = format!("{{\"cmd\":\"order\",{}", &inner[1..]);
            println!(
                "[{} | +{:>7.2}ms] SEND  [PORT:{} Ingress         ] order id={} customer={} item={} amt={} risk={}",
                now_hms_ms(),
                elapsed_ms,
                ingress_port,
                req.order_id,
                req.customer_id,
                req.item,
                req.amount_cents,
                req.risk.as_str()
            );
            let (resp, rtt_us) = ingress.send_cmd(&cmd)?;
            let lean_us = parse_u64_field(&resp, "leanUs").unwrap_or(0);
            let inflight = parse_u64_field(&resp, "inflight").unwrap_or(0);
            println!(
                "[{} | +{:>7.2}ms] ACK   [PORT:{} Ingress         ] lean={:>4}µs rtt={:>4}µs inflight={}",
                now_hms_ms(),
                sim_start.elapsed().as_secs_f64() * 1000.0,
                ingress_port,
                lean_us,
                rtt_us,
                inflight
            );
            if let Ok(mut st) = stats.lock() {
                st.lean_latencies_us.push(lean_us);
                st.rtt_latencies_us.push(rtt_us);
            }
            Ok(())
        }
        SimAction::Deliver(idx) => {
            let cmd = format!("{{\"cmd\":\"deliver\",\"idx\":{idx}}}");
            println!(
                "[{} | +{:>7.2}ms] SEND  [PORT:{} Ingress         ] deliver idx={}",
                now_hms_ms(),
                elapsed_ms,
                ingress_port,
                idx
            );
            let (resp, rtt_us) = ingress.send_cmd(&cmd)?;
            let lean_us = parse_u64_field(&resp, "leanUs").unwrap_or(0);
            let inflight = parse_u64_field(&resp, "inflight").unwrap_or(0);
            println!(
                "[{} | +{:>7.2}ms] ACK   [PORT:{} Ingress         ] lean={:>4}µs rtt={:>4}µs inflight={}",
                now_hms_ms(),
                sim_start.elapsed().as_secs_f64() * 1000.0,
                ingress_port,
                lean_us,
                rtt_us,
                inflight
            );
            if let Ok(mut st) = stats.lock() {
                st.lean_latencies_us.push(lean_us);
                st.rtt_latencies_us.push(rtt_us);
            }
            Ok(())
        }
        SimAction::Drain => {
            println!(
                "[{} | +{:>7.2}ms] SEND  [PORT:{} Ingress         ] drain (FIFO remaining in-flight)",
                now_hms_ms(),
                elapsed_ms,
                ingress_port
            );
            let (resp, rtt_us) = ingress.send_cmd("{\"cmd\":\"drain\"}")?;
            let lean_us = parse_u64_field(&resp, "leanUs").unwrap_or(0);
            let inflight = parse_u64_field(&resp, "inflight").unwrap_or(0);
            println!(
                "[{} | +{:>7.2}ms] ACK   [PORT:{} Ingress         ] lean={:>4}µs rtt={:>4}µs inflight={}",
                now_hms_ms(),
                sim_start.elapsed().as_secs_f64() * 1000.0,
                ingress_port,
                lean_us,
                rtt_us,
                inflight
            );
            if let Ok(mut st) = stats.lock() {
                st.lean_latencies_us.push(lean_us);
                st.rtt_latencies_us.push(rtt_us);
            }
            Ok(())
        }
        SimAction::Weight(oid) => {
            let cmd = format!("{{\"cmd\":\"weight\",\"orderId\":{oid}}}");
            let (resp, rtt_us) = ingress.send_cmd(&cmd)?;
            let w = parse_u64_field(&resp, "stateWeight").unwrap_or(0);
            let lean_us = parse_u64_field(&resp, "leanUs").unwrap_or(0);
            println!(
                "[{} | +{:>7.2}ms] QUERY [PORT:{} Ingress         ] stateWeight(orderId={}) = {} [lean={}µs rtt={}µs]",
                now_hms_ms(),
                sim_start.elapsed().as_secs_f64() * 1000.0,
                ingress_port,
                oid,
                w,
                lean_us,
                rtt_us
            );
            Ok(())
        }
        SimAction::Status => {
            let (resp, rtt_us) = ingress.send_cmd("{\"cmd\":\"status\"}")?;
            let inflight = parse_u64_field(&resp, "inflight").unwrap_or(0);
            let lean_us = parse_u64_field(&resp, "leanUs").unwrap_or(0);
            println!(
                "[{} | +{:>7.2}ms] QUERY [PORT:{} Ingress         ] inflight={} [lean={}µs rtt={}µs]",
                now_hms_ms(),
                sim_start.elapsed().as_secs_f64() * 1000.0,
                ingress_port,
                inflight,
                lean_us,
                rtt_us
            );
            Ok(())
        }
    }
}

fn default_scenario() -> Vec<SimAction> {
    vec![
        SimAction::Order(OrderRequest {
            order_id: 101,
            customer_id: "alice".into(),
            item: "laptop".into(),
            amount_cents: 120_000,
            risk: RiskTier::Standard,
        }),
        SimAction::Order(OrderRequest {
            order_id: 102,
            customer_id: "mallory".into(),
            item: "gold-bar".into(),
            amount_cents: 900_000,
            risk: RiskTier::Sanctioned,
        }),
        SimAction::Order(OrderRequest {
            order_id: 103,
            customer_id: "qa-bot".into(),
            item: "probe".into(),
            amount_cents: 100,
            risk: RiskTier::InternalTest,
        }),
        SimAction::Order(OrderRequest {
            order_id: 104,
            customer_id: "bob".into(),
            item: "zero-price-bug".into(),
            amount_cents: 0,
            risk: RiskTier::Standard,
        }),
        SimAction::Order(OrderRequest {
            order_id: 105,
            customer_id: "carol".into(),
            item: "keyboard".into(),
            amount_cents: 15_000,
            risk: RiskTier::Standard,
        }),
        // Out-of-order deliveries: complete order 105 before order 101!
        SimAction::Deliver(3),
        SimAction::Deliver(2),
        SimAction::Deliver(3),
        SimAction::Deliver(2),
        SimAction::Weight(101),
        SimAction::Drain,
        // Duplicate replay test: submit order 201 twice!
        SimAction::Order(OrderRequest {
            order_id: 201,
            customer_id: "dave".into(),
            item: "monitor".into(),
            amount_cents: 45_000,
            risk: RiskTier::Standard,
        }),
        SimAction::Order(OrderRequest {
            order_id: 201,
            customer_id: "dave".into(),
            item: "monitor".into(),
            amount_cents: 45_000,
            risk: RiskTier::Standard,
        }),
        SimAction::Drain,
    ]
}

fn summarize_us(samples: &[u64]) -> (u64, f64, u64) {
    if samples.is_empty() {
        return (0, 0.0, 0);
    }
    let min = *samples.iter().min().unwrap();
    let max = *samples.iter().max().unwrap();
    let avg = samples.iter().sum::<u64>() as f64 / samples.len() as f64;
    (min, avg, max)
}

fn spawn_local_server(host: &str, base_port: u16) -> Result<Child, String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let server_bin = exe
        .parent()
        .ok_or("cannot locate binary directory")?
        .join("gateway_server");
    Command::new(&server_bin)
        .args(["--host", host, "--base-port", &base_port.to_string()])
        .stdout(Stdio::null())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| format!("Failed spawning {}: {e}", server_bin.display()))
}

fn main() {
    let mut host = "127.0.0.1".to_string();
    let mut base_port: u16 = 7000;
    let mut scenario_path: Option<String> = None;
    let mut custom_orders: Vec<OrderRequest> = Vec::new();
    let mut interactive = false;
    let mut auto_drain = true;
    let mut spawn_server = false;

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
            "--scenario" if i + 1 < args.len() => {
                scenario_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--order" if i + 1 < args.len() => {
                let req = parse_csv_order(&args[i + 1]).expect("invalid --order");
                custom_orders.push(req);
                i += 2;
            }
            "--interactive" | "-i" => {
                interactive = true;
                i += 1;
            }
            "--no-drain" => {
                auto_drain = false;
                i += 1;
            }
            "--spawn-server" => {
                spawn_server = true;
                i += 1;
            }
            "--help" | "-h" => {
                println!("Multi-Port Client Simulator for the Verified Lean 4 Order Gateway");
                println!("Usage: gateway_sim [OPTIONS]");
                println!("  --host <ip>                  Server host (default: 127.0.0.1)");
                println!("  --base-port <port>           Base port (default: 7000; connects to 7000..7004)");
                println!("  --spawn-server               Auto-launch compiled `gateway_server` for this run");
                println!("  --scenario <file>            Run custom commands from scenario file");
                println!("  --order id,cust,item,amt,risk  Submit custom order (repeatable)");
                println!("  --no-drain                   Don't auto-drain after --order flags");
                println!("  --interactive, -i            Interactive REPL mode");
                return;
            }
            other => {
                eprintln!("Unknown argument: {other}");
                std::process::exit(1);
            }
        }
    }

    let mut child_server: Option<Child> = None;
    if spawn_server {
        println!(
            "[{}] Launching compiled `gateway_server` on {}:{}..{}...",
            now_hms_ms(),
            host,
            base_port,
            base_port + 4
        );
        child_server = Some(spawn_local_server(&host, base_port).expect("spawn server"));
    }

    let ports = PortMap::from_base(base_port);
    let sim_start = Instant::now();
    let stats = Arc::new(Mutex::new(SimStats::default()));

    println!("=== Multi-Port Client Simulator (Connecting to ALL 5 Gateway Ports) ===");
    for (name, port) in ports.egress_ports() {
        spawn_egress_listener(&host, port, name, sim_start, stats.clone())
            .unwrap_or_else(|e| panic!("Could not connect to egress port {port} ({name}): {e}"));
    }

    let mut ingress = IngressClient::connect(&host, ports.ingress)
        .unwrap_or_else(|e| panic!("Could not connect to ingress port {}: {e}", ports.ingress));
    println!(
        "[{} | +{:>7.2}ms] CONNECTED ingress port {:<5} (Order & Scheduler Ingress)\n",
        now_hms_ms(),
        sim_start.elapsed().as_secs_f64() * 1000.0,
        ports.ingress
    );

    // Small settle pause so server registers all 4 egress subscribers before first message.
    thread::sleep(Duration::from_millis(40));

    if interactive {
        println!("Interactive mode ready! Commands:");
        println!("  order <id> <customer> <item> <amount_cents> <standard|highRisk|sanctioned|internalTest>");
        println!("  deliver <buf_idx>  |  drain  |  weight <order_id>  |  status  |  sleep <ms>  |  quit");
        let stdin = io::stdin();
        loop {
            print!("sim> ");
            let _ = io::stdout().flush();
            let mut line = String::new();
            if stdin.lock().read_line(&mut line).unwrap_or(0) == 0 {
                break;
            }
            if matches!(line.trim(), "quit" | "exit" | "q") {
                break;
            }
            match parse_sim_command(&line) {
                Ok(Some(act)) => {
                    if let Err(e) = execute_action(&act, &mut ingress, ports.ingress, sim_start, &stats) {
                        eprintln!("Error: {e}");
                    }
                    thread::sleep(Duration::from_millis(25));
                }
                Ok(None) => {}
                Err(e) => eprintln!("{e}"),
            }
        }
    } else {
        let actions: Vec<SimAction> = if let Some(path) = scenario_path {
            let content = fs::read_to_string(&path)
                .unwrap_or_else(|e| panic!("Failed reading scenario file `{path}`: {e}"));
            content
                .lines()
                .enumerate()
                .filter_map(|(ln, l)| match parse_sim_command(l) {
                    Ok(opt) => opt,
                    Err(e) => panic!("{path}:{}: {e}", ln + 1),
                })
                .collect()
        } else if !custom_orders.is_empty() {
            let mut acts: Vec<SimAction> = custom_orders.into_iter().map(SimAction::Order).collect();
            if auto_drain {
                acts.push(SimAction::Drain);
            }
            acts
        } else {
            default_scenario()
        };

        for act in &actions {
            execute_action(act, &mut ingress, ports.ingress, sim_start, &stats)
                .expect("action failed");
        }
        // Allow egress reader threads to flush final packets.
        thread::sleep(Duration::from_millis(80));
    }

    // Print timing & verified-invariant report
    let total_ms = sim_start.elapsed().as_secs_f64() * 1000.0;
    let st = stats.lock().unwrap();
    let (lmin, lavg, lmax) = summarize_us(&st.lean_latencies_us);
    let (rmin, ravg, rmax) = summarize_us(&st.rtt_latencies_us);

    println!("\n=== Simulation Timing & Multi-Port Summary ===");
    println!("  Total wall time        : {:.2} ms", total_ms);
    println!(
        "  Lean 4 FFI core time   : min={}µs  avg={:.1}µs  max={}µs  (n={})",
        lmin,
        lavg,
        lmax,
        st.lean_latencies_us.len()
    );
    println!(
        "  Client TCP round-trip  : min={}µs  avg={:.1}µs  max={}µs  (n={})",
        rmin,
        ravg,
        rmax,
        st.rtt_latencies_us.len()
    );
    println!("  Egress ports received  :");
    for (name, port) in ports.egress_ports() {
        let c = st.egress_counts.get(name).copied().unwrap_or(0);
        println!("    - Port {:<5} {:<18}: {} message(s)", port, name, c);
    }

    // Live runtime check mirroring the formal Lean 4 theorems
    let leaked: Vec<u64> = st
        .client_receipt_ids
        .iter()
        .copied()
        .filter(|id| {
            st.submitted_restricted_or_invalid.contains(id) && !st.submitted_standard.contains(id)
        })
        .collect();
    let unique: HashSet<u64> = st.client_receipt_ids.iter().copied().collect();
    println!("  Non-leakage check      : {} (leaked={:?})", if leaked.is_empty() { "PASS" } else { "FAIL" }, leaked);
    println!(
        "  No-duplicate-receipt   : {} (receipts={:?})",
        if unique.len() == st.client_receipt_ids.len() { "PASS" } else { "FAIL" },
        st.client_receipt_ids
    );

    if let Some(mut child) = child_server {
        let _ = child.kill();
        let _ = child.wait();
    }
}
