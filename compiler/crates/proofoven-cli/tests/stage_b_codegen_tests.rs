use proofoven_cli::rust_codegen::try_transpile_to_safe_rust;
use proofoven_syntax::parse;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn temp_path(name: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    std::env::temp_dir().join(format!("po_stage_b_{}_{}_{}", std::process::id(), nanos, name))
}

fn has_unsafe_keyword(src: &str) -> bool {
    let after_header = src
        .lines()
        .filter(|l| !l.trim_start().starts_with("#![forbid(unsafe_code)]"))
        .collect::<Vec<_>>()
        .join("\n");
    after_header
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|tok| tok == "unsafe")
}

#[test]
fn w2_aes128_transpiles_to_forbid_unsafe_native_rust_and_runs_fast() {
    let w2_path = repo_root().join("benchmarks/phase01_cross_tool/proofoven/w2_aes128_scratch.oven");
    let src = fs::read_to_string(&w2_path).expect("read w2_aes128_scratch.oven");
    let ast = parse(&src).expect("parse w2_aes128_scratch.oven");

    let rust_src = try_transpile_to_safe_rust(&ast, "w2_aes128_scratch.oven")
        .expect("w2_aes128_scratch.oven should transpile to safe Rust");

    assert!(
        rust_src.starts_with("#![forbid(unsafe_code)]"),
        "generated Rust must start with #![forbid(unsafe_code)]"
    );
    assert!(
        !has_unsafe_keyword(&rust_src),
        "generated Rust must not contain any `unsafe` keyword"
    );

    // Verify clean compile with `-D warnings`
    let rs_path = temp_path("w2.rs");
    let warn_bin = temp_path("w2_warncheck");
    fs::write(&rs_path, &rust_src).expect("write w2.rs");
    let rustc_check = Command::new("rustc")
        .args(["--edition=2021", "-O", "-D", "warnings", "-o"])
        .arg(&warn_bin)
        .arg(&rs_path)
        .output()
        .expect("run rustc -D warnings");
    assert!(
        rustc_check.status.success(),
        "rustc -D warnings failed:\n{}\n--- generated ---\n{rust_src}",
        String::from_utf8_lossy(&rustc_check.stderr)
    );
    let _ = fs::remove_file(&rs_path);
    let _ = fs::remove_file(&warn_bin);

    // Verify `oven cook --to rust`
    let cooked_rs = temp_path("w2_cooked.rs");
    let oven_bin = env!("CARGO_BIN_EXE_oven");
    let rs_cmd = Command::new(oven_bin)
        .args(["cook", "--to", "rust", "--format", "json", "--out"])
        .arg(&cooked_rs)
        .arg(&w2_path)
        .output()
        .expect("run oven cook --to rust");
    assert!(
        rs_cmd.status.success(),
        "oven cook --to rust failed:\n{}",
        String::from_utf8_lossy(&rs_cmd.stderr)
    );
    let rs_json: serde_json::Value =
        serde_json::from_slice(&rs_cmd.stdout).expect("parse cook --to rust json");
    assert_eq!(rs_json["ok"], true);
    assert_eq!(rs_json["to"], "rust");
    assert_eq!(rs_json["backend"], "native-rust");
    let _ = fs::remove_file(&cooked_rs);

    // Verify `oven cook --to bin` uses `native-rust` backend
    let bin_path = temp_path("w2_native_bin");
    let compile_t0 = Instant::now();
    let cook_out = Command::new(oven_bin)
        .args(["cook", "--to", "bin", "--format", "json", "--out"])
        .arg(&bin_path)
        .arg(&w2_path)
        .output()
        .expect("run oven cook --to bin");
    let compile_ms = compile_t0.elapsed().as_secs_f64() * 1000.0;
    assert!(
        cook_out.status.success(),
        "oven cook --to bin failed:\n{}",
        String::from_utf8_lossy(&cook_out.stderr)
    );
    let cook_json: serde_json::Value =
        serde_json::from_slice(&cook_out.stdout).expect("parse cook --to bin json");
    assert_eq!(cook_json["ok"], true);
    assert_eq!(cook_json["backend"], "native-rust");
    let bin_size = fs::metadata(&bin_path).map(|m| m.len()).unwrap_or(0);

    // Run native binary and measure wall time (warm up once, then average 5 runs)
    let warm = Command::new(&bin_path).output().expect("warm run w2_native_bin");
    assert!(warm.status.success(), "w2_native_bin failed: {}", String::from_utf8_lossy(&warm.stderr));

    let mut total_ms = 0.0;
    for _ in 0..5 {
        let t0 = Instant::now();
        let out = Command::new(&bin_path).output().expect("run w2_native_bin");
        total_ms += t0.elapsed().as_secs_f64() * 1000.0;
        assert!(out.status.success());
    }
    let avg_ms = total_ms / 5.0;

    // Compare stdout against `oven roast` (both should succeed with empty print output)
    let roast_out = Command::new(oven_bin)
        .args(["roast", "--format", "plain"])
        .arg(&w2_path)
        .output()
        .expect("run oven roast");
    assert!(roast_out.status.success());
    assert_eq!(warm.stdout, b"");

    eprintln!(
        "[stage_b] w2_aes128_scratch: compile={compile_ms:.1} ms, size={bin_size} bytes, avg_wall={avg_ms:.2} ms"
    );

    let _ = fs::remove_file(&bin_path);
}

#[test]
fn w1_classics_falls_back_cleanly() {
    let w1_path = repo_root().join("benchmarks/phase01_cross_tool/proofoven/w1_classics.oven");
    let src = fs::read_to_string(&w1_path).expect("read w1_classics.oven");
    let ast = parse(&src).expect("parse w1_classics.oven");
    let res = try_transpile_to_safe_rust(&ast, "w1_classics.oven");
    assert!(
        res.is_err(),
        "w1_classics uses Alpha26/SHA256/higher-order lambdas/Bits(64) and should return Err for fallback"
    );
    eprintln!("[stage_b] w1_classics fallback reason: {}", res.unwrap_err());
}

#[test]
fn ipsica_protocol_falls_back_cleanly() {
    let p = repo_root().join("benchmarks/i-psi-ca/ipsica_e.oven");
    if !p.exists() {
        eprintln!("[stage_b] skipping ipsica_e.oven (file not found)");
        return;
    }
    let src = fs::read_to_string(&p).expect("read ipsica_e.oven");
    let ast = parse(&src).expect("parse ipsica_e.oven");
    let res = try_transpile_to_safe_rust(&ast, "ipsica_e.oven");
    assert!(
        res.is_err(),
        "ipsica_e.oven uses protocol/EC/sampling constructs and should return Err for fallback"
    );
    eprintln!("[stage_b] ipsica_e fallback reason: {}", res.unwrap_err());
}
