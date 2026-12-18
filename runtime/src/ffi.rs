use std::ffi::{c_char, c_int, c_void, CStr, CString};
use std::sync::Once;

extern "C" {
    fn gateway_runtime_init() -> c_int;
    fn gateway_new() -> *mut c_void;
    fn gateway_free(handle: *mut c_void);
    fn gateway_submit_order(
        handle_ptr: *mut *mut c_void,
        order_id: u64,
        customer_id: *const c_char,
        item: *const c_char,
        amount_cents: u64,
        risk_code: u8,
    ) -> *mut c_char;
    fn gateway_deliver(handle_ptr: *mut *mut c_void, idx: u64) -> *mut c_char;
    fn gateway_inflight_count(handle: *mut c_void) -> u64;
    fn gateway_state_weight(handle: *mut c_void, target_order_id: u64) -> u64;
    fn gateway_free_string(s: *mut c_char);
}

static LEAN_INIT: Once = Once::new();

fn ensure_lean_runtime_initialized() {
    LEAN_INIT.call_once(|| {
        let rc = unsafe { gateway_runtime_init() };
        assert_eq!(rc, 0, "Failed to initialize Lean 4 runtime module");
    });
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RiskTier {
    Standard = 0,
    HighRisk = 1,
    Sanctioned = 2,
    InternalTest = 3,
}

impl RiskTier {
    pub fn from_str(s: &str) -> Result<Self, String> {
        match s {
            "standard" => Ok(Self::Standard),
            "highRisk" | "high_risk" => Ok(Self::HighRisk),
            "sanctioned" => Ok(Self::Sanctioned),
            "internalTest" | "internal_test" => Ok(Self::InternalTest),
            other => Err(format!("Unknown risk tier: {other}")),
        }
    }

    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Standard => "standard",
            Self::HighRisk => "highRisk",
            Self::Sanctioned => "sanctioned",
            Self::InternalTest => "internalTest",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OrderRequest {
    pub order_id: u64,
    pub customer_id: String,
    pub item: String,
    pub amount_cents: u64,
    pub risk: RiskTier,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClientReceipt {
    pub order_id: u64,
    pub customer_id: String,
    pub item: String,
    pub amount_cents: u64,
    pub payment_ok: bool,
    pub inventory_ok: bool,
    pub confirmed_services: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GatewayOutput {
    ClientReceipt(ClientReceipt),
    ComplianceReview(OrderRequest),
    InvalidOrder(OrderRequest),
    DuplicateAudit { order_id: u64 },
}

impl GatewayOutput {
    pub fn port_name(&self) -> &'static str {
        match self {
            GatewayOutput::ClientReceipt(_) => "clientReceipt",
            GatewayOutput::ComplianceReview(_) => "complianceReview",
            GatewayOutput::InvalidOrder(_) => "invalidOrder",
            GatewayOutput::DuplicateAudit { .. } => "duplicateAudit",
        }
    }

    pub fn to_json(&self) -> String {
        match self {
            GatewayOutput::ClientReceipt(r) => format!(
                "{{\"kind\":\"clientReceipt\",\"orderId\":{},\"customerId\":\"{}\",\"item\":\"{}\",\"amountCents\":{},\"paymentOk\":{},\"inventoryOk\":{},\"confirmedServices\":{}}}",
                r.order_id,
                escape_json(&r.customer_id),
                escape_json(&r.item),
                r.amount_cents,
                r.payment_ok,
                r.inventory_ok,
                r.confirmed_services
            ),
            GatewayOutput::ComplianceReview(o) => format!(
                "{{\"kind\":\"complianceReview\",\"orderId\":{},\"customerId\":\"{}\",\"item\":\"{}\",\"amountCents\":{},\"risk\":\"{}\"}}",
                o.order_id,
                escape_json(&o.customer_id),
                escape_json(&o.item),
                o.amount_cents,
                o.risk.as_str()
            ),
            GatewayOutput::InvalidOrder(o) => format!(
                "{{\"kind\":\"invalidOrder\",\"orderId\":{},\"customerId\":\"{}\",\"item\":\"{}\",\"amountCents\":{},\"risk\":\"{}\"}}",
                o.order_id,
                escape_json(&o.customer_id),
                escape_json(&o.item),
                o.amount_cents,
                o.risk.as_str()
            ),
            GatewayOutput::DuplicateAudit { order_id } => format!(
                "{{\"kind\":\"duplicateAudit\",\"orderId\":{}}}",
                order_id
            ),
        }
    }

    /// Output accounting weight matching `gatewayOutputWeight` in Lean (`OrderGateway.lean`).
    pub fn weight_for(&self, target_order_id: u64) -> u64 {
        match self {
            GatewayOutput::ClientReceipt(r) => {
                if r.order_id == target_order_id {
                    r.confirmed_services
                } else {
                    0
                }
            }
            GatewayOutput::ComplianceReview(o) | GatewayOutput::InvalidOrder(o) => {
                if o.order_id == target_order_id {
                    2
                } else {
                    0
                }
            }
            GatewayOutput::DuplicateAudit { order_id } => {
                if *order_id == target_order_id {
                    1
                } else {
                    0
                }
            }
        }
    }
}

/// Safe Rust wrapper around the formally verified Lean 4 `orderGateway` state machine.
pub struct VerifiedOrderGateway {
    handle: *mut c_void,
}

impl VerifiedOrderGateway {
    pub fn new() -> Self {
        ensure_lean_runtime_initialized();
        let handle = unsafe { gateway_new() };
        assert!(!handle.is_null(), "Lean gateway_new returned null");
        Self { handle }
    }

    pub fn submit_order(&mut self, req: &OrderRequest) -> Vec<GatewayOutput> {
        let customer = CString::new(req.customer_id.as_str())
            .expect("customer_id must not contain interior NUL bytes");
        let item =
            CString::new(req.item.as_str()).expect("item must not contain interior NUL bytes");
        let raw = unsafe {
            gateway_submit_order(
                &mut self.handle,
                req.order_id,
                customer.as_ptr(),
                item.as_ptr(),
                req.amount_cents,
                req.risk as u8,
            )
        };
        take_and_parse_ndjson(raw)
    }

    pub fn deliver(&mut self, idx: u64) -> Vec<GatewayOutput> {
        let raw = unsafe { gateway_deliver(&mut self.handle, idx) };
        take_and_parse_ndjson(raw)
    }

    pub fn drain_fifo(&mut self) -> Vec<GatewayOutput> {
        let mut all = Vec::new();
        while self.inflight_count() > 0 {
            all.extend(self.deliver(0));
        }
        all
    }

    pub fn inflight_count(&self) -> u64 {
        unsafe { gateway_inflight_count(self.handle) }
    }

    pub fn state_weight(&self, target_order_id: u64) -> u64 {
        unsafe { gateway_state_weight(self.handle, target_order_id) }
    }
}

impl Drop for VerifiedOrderGateway {
    fn drop(&mut self) {
        if !self.handle.is_null() {
            unsafe { gateway_free(self.handle) };
            self.handle = std::ptr::null_mut();
        }
    }
}

fn take_and_parse_ndjson(ptr: *mut c_char) -> Vec<GatewayOutput> {
    assert!(!ptr.is_null(), "Lean FFI returned null string");
    let text = unsafe {
        let s = CStr::from_ptr(ptr)
            .to_str()
            .expect("Lean FFI returned invalid UTF-8")
            .to_owned();
        gateway_free_string(ptr);
        s
    };
    parse_ndjson_outputs(&text).expect("Failed to parse NDJSON emitted by Lean FFI")
}

/* Minimal dependency-free parser for the flat JSON objects emitted by OrderGatewayFFI.lean. */

fn extract_raw_field<'a>(line: &'a str, key: &str) -> Result<&'a str, String> {
    let needle = format!("\"{key}\":");
    let start = line
        .find(&needle)
        .ok_or_else(|| format!("Missing field `{key}` in `{line}`"))?
        + needle.len();
    let rest = &line[start..];
    if let Some(after_quote) = rest.strip_prefix('"') {
        let mut escaped = false;
        for (i, ch) in after_quote.char_indices() {
            if escaped {
                escaped = false;
                continue;
            }
            if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                return Ok(&rest[..i + 2]);
            }
        }
        Err(format!("Unterminated string for `{key}` in `{line}`"))
    } else {
        let end = rest
            .find(|c| c == ',' || c == '}')
            .unwrap_or(rest.len());
        Ok(&rest[..end])
    }
}

pub fn escape_json(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            other => out.push(other),
        }
    }
    out
}

pub fn parse_string_field(line: &str, key: &str) -> Result<String, String> {
    let raw = extract_raw_field(line, key)?;
    let inner = raw
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .ok_or_else(|| format!("Expected quoted string for `{key}`, got `{raw}`"))?;
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some(other) => out.push(other),
                None => break,
            }
        } else {
            out.push(ch);
        }
    }
    Ok(out)
}

pub fn parse_u64_field(line: &str, key: &str) -> Result<u64, String> {
    extract_raw_field(line, key)?
        .parse::<u64>()
        .map_err(|e| format!("Invalid u64 for `{key}`: {e}"))
}

pub fn parse_bool_field(line: &str, key: &str) -> Result<bool, String> {
    match extract_raw_field(line, key)? {
        "true" => Ok(true),
        "false" => Ok(false),
        other => Err(format!("Invalid bool for `{key}`: {other}")),
    }
}

pub fn parse_order_fields(line: &str) -> Result<OrderRequest, String> {
    Ok(OrderRequest {
        order_id: parse_u64_field(line, "orderId")?,
        customer_id: parse_string_field(line, "customerId")?,
        item: parse_string_field(line, "item")?,
        amount_cents: parse_u64_field(line, "amountCents")?,
        risk: RiskTier::from_str(&parse_string_field(line, "risk")?)?,
    })
}

pub fn parse_ndjson_outputs(ndjson: &str) -> Result<Vec<GatewayOutput>, String> {
    let mut outputs = Vec::new();
    for line in ndjson.lines().filter(|l| !l.trim().is_empty()) {
        let kind = parse_string_field(line, "kind")?;
        let parsed = match kind.as_str() {
            "clientReceipt" => GatewayOutput::ClientReceipt(ClientReceipt {
                order_id: parse_u64_field(line, "orderId")?,
                customer_id: parse_string_field(line, "customerId")?,
                item: parse_string_field(line, "item")?,
                amount_cents: parse_u64_field(line, "amountCents")?,
                payment_ok: parse_bool_field(line, "paymentOk")?,
                inventory_ok: parse_bool_field(line, "inventoryOk")?,
                confirmed_services: parse_u64_field(line, "confirmedServices")?,
            }),
            "complianceReview" => GatewayOutput::ComplianceReview(parse_order_fields(line)?),
            "invalidOrder" => GatewayOutput::InvalidOrder(parse_order_fields(line)?),
            "duplicateAudit" => GatewayOutput::DuplicateAudit {
                order_id: parse_u64_field(line, "orderId")?,
            },
            other => return Err(format!("Unknown GatewayOutput kind: {other}")),
        };
        outputs.push(parsed);
    }
    Ok(outputs)
}
