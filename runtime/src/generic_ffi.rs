use crate::ffi::parse_string_field;
use std::ffi::{c_char, c_int, c_void, CStr, CString};
use std::sync::Once;

extern "C" {
    fn gateway_runtime_init() -> c_int;
    fn gateway_free_string(s: *mut c_char);

    fn pipeline_list_json() -> *mut c_char;
    fn pipeline_manifest_json(pipeline_id: *const c_char) -> *mut c_char;
    fn pipeline_new(pipeline_id: *const c_char) -> *mut c_void;
    fn pipeline_free(handle: *mut c_void);
    fn pipeline_step_json(handle_ptr: *mut *mut c_void, input_json: *const c_char) -> *mut c_char;
    fn pipeline_deliver(handle_ptr: *mut *mut c_void, idx: u64) -> *mut c_char;
    fn pipeline_drain(handle_ptr: *mut *mut c_void) -> *mut c_char;
    fn pipeline_inflight(handle: *mut c_void) -> u64;
    fn pipeline_weight(handle: *mut c_void, target_id: u64) -> u64;
}

static INIT_ONCE: Once = Once::new();

pub fn ensure_runtime_init() {
    INIT_ONCE.call_once(|| {
        let rc = unsafe { gateway_runtime_init() };
        assert_eq!(rc, 0, "Failed to initialize Lean 4 runtime module");
    });
}

fn take_c_string(ptr: *mut c_char) -> String {
    assert!(!ptr.is_null(), "Lean FFI returned null string");
    unsafe {
        let s = CStr::from_ptr(ptr)
            .to_str()
            .expect("Lean FFI returned invalid UTF-8")
            .to_owned();
        gateway_free_string(ptr);
        s
    }
}

/// JSON list of all compiled Lean pipelines registered in `GenericPipelineFFI.lean`.
pub fn list_pipelines_json() -> String {
    ensure_runtime_init();
    take_c_string(unsafe { pipeline_list_json() })
}

/// Full single-source JSON manifest compiled directly from Lean 4 (schemas, topology, ports, kernel theorems).
pub fn get_manifest_json(pipeline_id: &str) -> String {
    ensure_runtime_init();
    let c = CString::new(pipeline_id).expect("pipeline_id NUL");
    take_c_string(unsafe { pipeline_manifest_json(c.as_ptr()) })
}

/// Extract ordered egress port IDs straight from Lean's compiled manifest JSON.
pub fn extract_manifest_port_ids(manifest_json: &str) -> Vec<String> {
    let Some(ports_arr) = extract_json_array_for_key(manifest_json, "ports") else {
        return Vec::new();
    };
    split_top_level_objects(&ports_arr)
        .into_iter()
        .filter_map(|obj| parse_string_field(&obj, "id").ok())
        .collect()
}

/// Extract routed output JSON objects emitted by `lean_pipeline_step_json` / `deliver` / `drain`.
pub fn extract_routed_outputs(step_result_json: &str) -> Vec<(String, String)> {
    let Some(arr) = extract_json_array_for_key(step_result_json, "outputs") else {
        return Vec::new();
    };
    split_top_level_objects(&arr)
        .into_iter()
        .filter_map(|obj| {
            let port = parse_string_field(&obj, "port").ok()?;
            Some((port, obj))
        })
        .collect()
}

/// 100% pipeline-agnostic wrapper around ANY compiled Lean 4 `LivePipeline`.
pub struct GenericVerifiedPipeline {
    handle: *mut c_void,
}

impl GenericVerifiedPipeline {
    pub fn new(pipeline_id: &str) -> Self {
        ensure_runtime_init();
        let c = CString::new(pipeline_id).expect("pipeline_id NUL");
        let handle = unsafe { pipeline_new(c.as_ptr()) };
        assert!(!handle.is_null(), "Lean pipeline_new returned null");
        Self { handle }
    }

    pub fn step_json(&mut self, input_json: &str) -> String {
        let c = CString::new(input_json).expect("input_json NUL");
        take_c_string(unsafe { pipeline_step_json(&mut self.handle, c.as_ptr()) })
    }

    pub fn deliver(&mut self, idx: u64) -> String {
        take_c_string(unsafe { pipeline_deliver(&mut self.handle, idx) })
    }

    pub fn drain(&mut self) -> String {
        take_c_string(unsafe { pipeline_drain(&mut self.handle) })
    }

    pub fn inflight(&self) -> u64 {
        unsafe { pipeline_inflight(self.handle) }
    }

    pub fn weight(&self, target_id: u64) -> u64 {
        unsafe { pipeline_weight(self.handle, target_id) }
    }
}

impl Drop for GenericVerifiedPipeline {
    fn drop(&mut self) {
        if !self.handle.is_null() {
            unsafe { pipeline_free(self.handle) };
            self.handle = std::ptr::null_mut();
        }
    }
}

/* ---- Minimal balanced-bracket JSON array/object slicers (zero external crates) ---- */

fn extract_json_array_for_key(json: &str, key: &str) -> Option<String> {
    let needle = format!("\"{key}\":[");
    let pos = json.find(&needle)?;
    let start = pos + needle.len() - 1; // points to '['
    let bytes = json.as_bytes();
    let mut depth: i32 = 0;
    let mut in_str = false;
    let mut esc = false;
    for i in start..bytes.len() {
        let b = bytes[i];
        if in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_str = false;
            }
            continue;
        }
        match b {
            b'"' => in_str = true,
            b'[' => depth += 1,
            b']' => {
                depth -= 1;
                if depth == 0 {
                    return Some(json[start..=i].to_string());
                }
            }
            _ => {}
        }
    }
    None
}

fn split_top_level_objects(array_json: &str) -> Vec<String> {
    let bytes = array_json.as_bytes();
    let mut out = Vec::new();
    let mut depth: i32 = 0;
    let mut in_str = false;
    let mut esc = false;
    let mut obj_start: Option<usize> = None;

    for i in 0..bytes.len() {
        let b = bytes[i];
        if in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_str = false;
            }
            continue;
        }
        match b {
            b'"' => in_str = true,
            b'{' => {
                if depth == 0 {
                    obj_start = Some(i);
                }
                depth += 1;
            }
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    if let Some(s) = obj_start.take() {
                        out.push(array_json[s..=i].to_string());
                    }
                }
            }
            _ => {}
        }
    }
    out
}
