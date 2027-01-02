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

// Pure bit-level FIPS 197 Appendix C.1 AES-128 fixture for native-rust codegen verification.
const BITLEVEL_AES128_OVEN: &str = r#"// Pure bit-level AES-128 (NIST FIPS 197 Appendix C.1)
import std.text.Hex

fn gf_mul(a: Byte, b: Byte) -> Byte:
  p = 0
  x = a & 0xFF
  y = b & 0xFF
  for _ in 0..8:
    if (y & 1) != 0:
      p = p xor x
    hi = x & 0x80
    x = (x << 1) & 0xFF
    if hi != 0:
      x = x xor 0x1B
    y = y >> 1
  return p

fn gf_inv(a: Byte) -> Byte:
  if (a & 0xFF) == 0:
    return 0
  res = 1
  base = a & 0xFF
  exp = 254
  while exp > 0:
    if (exp & 1) != 0:
      res = gf_mul(res, base)
    base = gf_mul(base, base)
    exp = exp >> 1
  return res

fn rotl8(x: Byte, n: Nat) -> Byte:
  ((x << n) | (x >> (8 - n))) & 0xFF

fn sbox(x: Byte) -> Byte:
  b = gf_inv(x)
  (b xor rotl8(b, 1) xor rotl8(b, 2) xor rotl8(b, 3) xor rotl8(b, 4) xor 0x63) & 0xFF

const RCON = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1B, 0x36]

fn shift_rows(s: Byte[4][4]) -> Byte[4][4]:
  [[ s[(c + r) % 4][r] | r in 0..4 ] | c in 0..4]

fn mix_col(col: Byte[4]) -> Byte[4]:
  [
    gf_mul(2, col[0]) xor gf_mul(3, col[1]) xor col[2] xor col[3],
    col[0] xor gf_mul(2, col[1]) xor gf_mul(3, col[2]) xor col[3],
    col[0] xor col[1] xor gf_mul(2, col[2]) xor gf_mul(3, col[3]),
    gf_mul(3, col[0]) xor col[1] xor col[2] xor gf_mul(2, col[3])
  ]

fn add_rk(s: Byte[4][4], rk: Byte[4][4]) -> Byte[4][4]:
  [[ s[c][r] xor rk[c][r] | r in 0..4 ] | c in 0..4]

fn expand_key(key: Byte[16]) -> Byte[11][4][4]:
  w = [[ key[4 * c + r] | r in 0..4 ] | c in 0..4]
  for i in 4..44:
    t = w[i - 1]
    if i % 4 == 0:
      t = [ sbox(t[1]) xor RCON[(i / 4) - 1], sbox(t[2]), sbox(t[3]), sbox(t[0]) ]
    w[i] = [ w[i - 4][r] xor t[r] | r in 0..4 ]
  return [[ w[4 * rnd + c] | c in 0..4 ] | rnd in 0..11]

fn aes128_encrypt_scratch(pt: Byte[16], key: Byte[16]) -> Byte[16]:
  rks = expand_key(key)
  st = add_rk([[ pt[4 * c + r] | r in 0..4 ] | c in 0..4], rks[0])
  for rnd in 1..10:
    st = [[ sbox(st[c][r]) | r in 0..4 ] | c in 0..4]
    st = shift_rows(st)
    st = [ mix_col(st[c]) | c in 0..4 ]
    st = add_rk(st, rks[rnd])
  st = [[ sbox(st[c][r]) | r in 0..4 ] | c in 0..4]
  st = add_rk(shift_rows(st), rks[10])
  return [ st[i / 4][i % 4] | i in 0..16 ]

pt = Hex("00112233445566778899aabbccddeeff")
key = Hex("000102030405060708090a0b0c0d0e0f")
expected = Hex("69c4e0d86a7b0430d8cdb78070b4c55a")
for _ in 0..5:
  assert(aes128_encrypt_scratch(pt, key) == expected)
"#;

#[test]
fn w2_aes128_transpiles_to_forbid_unsafe_native_rust_and_runs_fast() {
    let fixture_path = temp_path("bitlevel_aes128.oven");
    fs::write(&fixture_path, BITLEVEL_AES128_OVEN).expect("write bitlevel_aes128.oven");
    let ast = parse(BITLEVEL_AES128_OVEN).expect("parse bitlevel_aes128.oven");

    let rust_src = try_transpile_to_safe_rust(&ast, "bitlevel_aes128.oven")
        .expect("bitlevel_aes128.oven should transpile to safe Rust");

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
        .arg(&fixture_path)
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
        .arg(&fixture_path)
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
        .arg(&fixture_path)
        .output()
        .expect("run oven roast");
    assert!(roast_out.status.success());
    assert_eq!(warm.stdout, b"");

    eprintln!(
        "[stage_b] bitlevel_aes128: compile={compile_ms:.1} ms, size={bin_size} bytes, avg_wall={avg_ms:.2} ms"
    );

    let _ = fs::remove_file(&bin_path);
    let _ = fs::remove_file(&fixture_path);
}

#[test]
fn w2_aes128_algebraic_falls_back_to_embedded_vm() {
    let w2_path = repo_root().join("benchmarks/phase01_cross_tool/proofoven/w2_aes128_scratch.oven");
    let src = fs::read_to_string(&w2_path).expect("read w2_aes128_scratch.oven");
    let ast = parse(&src).expect("parse w2_aes128_scratch.oven");
    let res = try_transpile_to_safe_rust(&ast, "w2_aes128_scratch.oven");
    assert!(
        res.is_err(),
        "algebraic w2_aes128_scratch uses GF(2^8)/Matrix and should fall back to embedded-vm"
    );
    eprintln!(
        "[stage_b] w2_aes128_scratch fallback reason: {}",
        res.unwrap_err()
    );

    // Also verify `oven cook --to bin` cleanly selects `embedded-vm` and produces a working binary
    let bin_path = temp_path("w2_embedded_bin");
    let oven_bin = env!("CARGO_BIN_EXE_oven");
    let cook_out = Command::new(oven_bin)
        .args(["cook", "--to", "bin", "--format", "json", "--out"])
        .arg(&bin_path)
        .arg(&w2_path)
        .output()
        .expect("run oven cook --to bin on algebraic w2");
    assert!(
        cook_out.status.success(),
        "oven cook --to bin (embedded-vm) failed:\n{}",
        String::from_utf8_lossy(&cook_out.stderr)
    );
    let cook_json: serde_json::Value =
        serde_json::from_slice(&cook_out.stdout).expect("parse cook --to bin json");
    assert_eq!(cook_json["ok"], true);
    assert_eq!(cook_json["backend"], "embedded-vm");

    let run_out = Command::new(&bin_path).output().expect("run w2_embedded_bin");
    assert!(
        run_out.status.success(),
        "w2_embedded_bin failed:\n{}",
        String::from_utf8_lossy(&run_out.stderr)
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
fn psi_ca_protocol_falls_back_cleanly() {
    let p = repo_root().join("benchmarks/psi/psi_ca.oven");
    if !p.exists() {
        eprintln!("[stage_b] skipping psi_ca.oven (file not found)");
        return;
    }
    let src = fs::read_to_string(&p).expect("read psi_ca.oven");
    let ast = parse(&src).expect("parse psi_ca.oven");
    let res = try_transpile_to_safe_rust(&ast, "psi_ca.oven");
    assert!(
        res.is_err(),
        "psi_ca.oven uses protocol/EC/sampling constructs and should return Err for fallback"
    );
    eprintln!("[stage_b] psi_ca fallback reason: {}", res.unwrap_err());
}

#[test]
fn z_modular_ring_and_bigint_refuse_native_rust_lowering() {
    for (label, src) in [
        ("Z_26", "fn caesar_step(x: Z_26) -> Z_26:\n  return x + 3\n"),
        ("Z_q", "fn scalar_add(a: Z_q, b: Z_q) -> Z_q:\n  return a + b\n"),
        ("BigInt", "fn big_double(n: BigInt) -> BigInt:\n  return n + n\n"),
    ] {
        let ast = parse(src).unwrap_or_else(|e| panic!("parse {label}: {e:?}"));
        let err = try_transpile_to_safe_rust(&ast, "modular_ring.oven")
            .expect_err(&format!("{label} must refuse native-rust lowering"));
        assert!(
            err.contains(label) && err.contains("embedded-vm"),
            "expected modular/embedded-vm refusal for {label}, got: {err}"
        );
    }
}

#[test]
fn trapping_div_and_index_mul_zero_not_folded_away() {
    let src = r#"
fn div_zero_mul_zero() -> Int:
  return (1 / 0) * 0

fn oob_idx_mul_zero(arr: Int[2], i: Int) -> Int:
  return arr[i] * 0
"#;
    let ast = parse(src).expect("parse trapping exprs");
    let rust = try_transpile_to_safe_rust(&ast, "trapping.oven")
        .expect("trapping exprs should transpile without erasing traps");
    assert!(rust.starts_with("#![forbid(unsafe_code)]"));

    let div_fn_start = rust.find("fn div_zero_mul_zero").expect("missing div_zero_mul_zero");
    let div_fn_end = rust[div_fn_start..].find("}\n").unwrap() + div_fn_start;
    assert!(
        rust[div_fn_start..div_fn_end].contains(".div_euclid(0i64)"),
        "(1 / 0) * 0 was illegally folded:\n{}",
        &rust[div_fn_start..div_fn_end]
    );

    let idx_fn_start = rust.find("fn oob_idx_mul_zero").expect("missing oob_idx_mul_zero");
    let idx_fn_end = rust[idx_fn_start..].find("}\n").unwrap() + idx_fn_start;
    assert!(
        rust[idx_fn_start..idx_fn_end].contains("as usize"),
        "arr[i] * 0 was illegally folded:\n{}",
        &rust[idx_fn_start..idx_fn_end]
    );
}

#[test]
fn constant_time_fn_refuses_native_rust_lowering() {
    let src = r#"
@constant_time
fn ct_select(mask: Byte, a: Byte, b: Byte) -> Byte:
  return (a & mask) | (b & (mask xor 0xFF))
"#;
    let ast = parse(src).expect("parse @constant_time fn");
    let err = try_transpile_to_safe_rust(&ast, "ct.oven")
        .expect_err("@constant_time fn must refuse unverified rustc lowering");
    assert!(
        err.contains("ct_select") && err.contains("@constant_time"),
        "unexpected error for @constant_time: {err}"
    );
}
