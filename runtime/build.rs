use std::env;
use std::path::{Path, PathBuf};
use std::process::Command;

fn detect_lean_prefix(repo_root: &Path) -> PathBuf {
    if let Ok(prefix) = env::var("LEAN_SYSROOT") {
        return PathBuf::from(prefix);
    }
    let output = Command::new("lean")
        .arg("--print-prefix")
        .current_dir(repo_root)
        .output()
        .expect("Failed to execute `lean --print-prefix`. Ensure Lean/elan is in PATH or set LEAN_SYSROOT.");
    assert!(
        output.status.success(),
        "`lean --print-prefix` failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    PathBuf::from(String::from_utf8(output.stdout).unwrap().trim())
}

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let repo_root = manifest_dir
        .parent()
        .expect("runtime/ must live inside the Lean repository root");
    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap());

    let lean_prefix = detect_lean_prefix(repo_root);
    let lean_include = lean_prefix.join("include");
    let lean_lib = lean_prefix.join("lib").join("lean");
    let lake_lib = repo_root.join(".lake").join("build").join("lib");
    let static_lib = lake_lib.join("libintegration_Integration.a");

    println!("cargo:rerun-if-changed=csrc/lean_shim.c");
    println!("cargo:rerun-if-changed={}", static_lib.display());
    println!("cargo:rerun-if-env-changed=LEAN_SYSROOT");

    assert!(
        static_lib.exists(),
        "Missing Lean static library at {}. Run `lake build Integration:static` in the repo root first.",
        static_lib.display()
    );

    // Compile the tiny C shim that bridges Lean's inline refcount macros to a pure C ABI.
    let shim_c = manifest_dir.join("csrc").join("lean_shim.c");
    let shim_o = out_dir.join("lean_shim.o");
    let shim_a = out_dir.join("liblean_shim.a");

    let cc = env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let cc_status = Command::new(&cc)
        .args(["-O2", "-fPIC", "-c"])
        .arg(&shim_c)
        .arg(format!("-I{}", lean_include.display()))
        .arg("-o")
        .arg(&shim_o)
        .status()
        .expect("Failed to invoke C compiler for lean_shim.c");
    assert!(cc_status.success(), "Failed compiling csrc/lean_shim.c");

    let ar_status = Command::new("ar")
        .args(["rcs"])
        .arg(&shim_a)
        .arg(&shim_o)
        .status()
        .expect("Failed to invoke `ar` to archive liblean_shim.a");
    assert!(ar_status.success(), "Failed archiving liblean_shim.a");

    println!("cargo:rustc-link-search=native={}", out_dir.display());
    println!("cargo:rustc-link-search=native={}", lake_lib.display());
    println!("cargo:rustc-link-search=native={}", lean_lib.display());

    println!("cargo:rustc-link-lib=static=lean_shim");
    println!("cargo:rustc-link-lib=static=integration_Integration");
    println!("cargo:rustc-link-lib=dylib=leanshared");
    println!("cargo:rustc-link-arg=-Wl,-rpath,{}", lean_lib.display());
}
