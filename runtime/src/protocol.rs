use crate::ffi::{escape_json, OrderRequest, RiskTier};
use std::time::{SystemTime, UNIX_EPOCH};

/// Port layout for the multi-port verified Order & Payment Gateway.
#[derive(Debug, Clone, Copy)]
pub struct PortMap {
    pub ingress: u16,           // base + 0: HTTP / NDJSON Order & Scheduler Ingress
    pub client_receipt: u16,    // base + 1: ClientReceipt Egress Stream
    pub compliance_review: u16, // base + 2: ComplianceReview Egress Stream
    pub invalid_order: u16,     // base + 3: InvalidOrder (DLQ) Egress Stream
    pub duplicate_audit: u16,   // base + 4: DuplicateAudit Egress Stream
}

impl PortMap {
    pub fn from_base(base: u16) -> Self {
        Self {
            ingress: base,
            client_receipt: base + 1,
            compliance_review: base + 2,
            invalid_order: base + 3,
            duplicate_audit: base + 4,
        }
    }

    pub fn egress_ports(&self) -> [(&'static str, u16); 4] {
        [
            ("clientReceipt", self.client_receipt),
            ("complianceReview", self.compliance_review),
            ("invalidOrder", self.invalid_order),
            ("duplicateAudit", self.duplicate_audit),
        ]
    }
}

/// Current wall-clock epoch time in microseconds.
pub fn now_epoch_us() -> u128 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_micros()
}

/// Format wall-clock UTC time as `HH:MM:SS.mmm` without external crates.
pub fn now_hms_ms() -> String {
    let dur = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default();
    let total_secs = dur.as_secs();
    let secs_today = total_secs % 86_400;
    let h = secs_today / 3600;
    let m = (secs_today % 3600) / 60;
    let s = secs_today % 60;
    let ms = dur.subsec_millis();
    format!("{h:02}:{m:02}:{s:02}.{ms:03}")
}

/// Serialize an `OrderRequest` to a flat JSON line accepted by `gateway_server`.
pub fn order_to_json(req: &OrderRequest) -> String {
    format!(
        "{{\"orderId\":{},\"customerId\":\"{}\",\"item\":\"{}\",\"amountCents\":{},\"risk\":\"{}\"}}",
        req.order_id,
        escape_json(&req.customer_id),
        escape_json(&req.item),
        req.amount_cents,
        req.risk.as_str()
    )
}

/// Parse compact comma-separated CLI order: `id,customer,item,amount_cents,risk`
pub fn parse_csv_order(spec: &str) -> Result<OrderRequest, String> {
    let parts: Vec<&str> = spec.split(',').map(|s| s.trim()).collect();
    if parts.len() != 5 {
        return Err(format!(
            "Expected `id,customer,item,amount_cents,risk`, got `{spec}`"
        ));
    }
    Ok(OrderRequest {
        order_id: parts[0]
            .parse::<u64>()
            .map_err(|e| format!("Invalid order_id `{}`: {e}", parts[0]))?,
        customer_id: parts[1].to_string(),
        item: parts[2].to_string(),
        amount_cents: parts[3]
            .parse::<u64>()
            .map_err(|e| format!("Invalid amount_cents `{}`: {e}", parts[3]))?,
        risk: RiskTier::from_str(parts[4])?,
    })
}

/// Simulator command parsed from scenario files, CLI flags, or interactive REPL.
#[derive(Debug, Clone)]
pub enum SimAction {
    Order(OrderRequest),
    Deliver(u64),
    Drain,
    Weight(u64),
    Status,
    SleepMs(u64),
}

/// Parse a human-friendly command line:
/// - `order <id> <customer> <item> <amount_cents> <risk>`
/// - `deliver <idx>`
/// - `drain`
/// - `weight <order_id>`
/// - `status`
/// - `sleep <ms>`
pub fn parse_sim_command(line: &str) -> Result<Option<SimAction>, String> {
    let trimmed = line.trim();
    if trimmed.is_empty() || trimmed.starts_with('#') || trimmed.starts_with("//") {
        return Ok(None);
    }
    let toks: Vec<&str> = trimmed.split_whitespace().collect();
    match toks[0].to_ascii_lowercase().as_str() {
        "order" => {
            if toks.len() != 6 {
                return Err(format!(
                    "Usage: order <id> <customer> <item> <amount_cents> <risk>  (got `{trimmed}`)"
                ));
            }
            Ok(Some(SimAction::Order(OrderRequest {
                order_id: toks[1]
                    .parse::<u64>()
                    .map_err(|e| format!("Invalid order_id `{}`: {e}", toks[1]))?,
                customer_id: toks[2].to_string(),
                item: toks[3].to_string(),
                amount_cents: toks[4]
                    .parse::<u64>()
                    .map_err(|e| format!("Invalid amount_cents `{}`: {e}", toks[4]))?,
                risk: RiskTier::from_str(toks[5])?,
            })))
        }
        "deliver" => {
            if toks.len() != 2 {
                return Err(format!("Usage: deliver <buf_idx>  (got `{trimmed}`)"));
            }
            let idx = toks[1]
                .parse::<u64>()
                .map_err(|e| format!("Invalid idx `{}`: {e}", toks[1]))?;
            Ok(Some(SimAction::Deliver(idx)))
        }
        "drain" => Ok(Some(SimAction::Drain)),
        "weight" => {
            if toks.len() != 2 {
                return Err(format!("Usage: weight <order_id>  (got `{trimmed}`)"));
            }
            let oid = toks[1]
                .parse::<u64>()
                .map_err(|e| format!("Invalid order_id `{}`: {e}", toks[1]))?;
            Ok(Some(SimAction::Weight(oid)))
        }
        "status" => Ok(Some(SimAction::Status)),
        "sleep" => {
            if toks.len() != 2 {
                return Err(format!("Usage: sleep <ms>  (got `{trimmed}`)"));
            }
            let ms = toks[1]
                .parse::<u64>()
                .map_err(|e| format!("Invalid sleep ms `{}`: {e}", toks[1]))?;
            Ok(Some(SimAction::SleepMs(ms)))
        }
        other => Err(format!(
            "Unknown command `{other}`. Try: order | deliver | drain | weight | status | sleep"
        )),
    }
}
