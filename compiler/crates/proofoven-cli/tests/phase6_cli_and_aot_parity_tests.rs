use proofoven_eval::{roast_file, roast_file_ast_only, EvalOptions};
use proofoven_syntax::parse;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

static TEST_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn temp_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let seq = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "po_phase6_{}_{}_{}_{}",
        std::process::id(),
        nanos,
        seq,
        tag
    ));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn run_oven(args: &[&str]) -> Output {
    let bin = env!("CARGO_BIN_EXE_oven");
    Command::new(bin)
        .current_dir(repo_root())
        .env("NO_COLOR", "1")
        .args(args)
        .output()
        .expect("execute oven binary")
}

// ===========================================================================
// 1. Pillar 6.3 — Zero-Seam AOT Parity (`AST == Bytecode VM == cook --to bin`)
//    and Live Lean 4 Translation-Validation Certificate (`cook --to rust --certify`)
// ===========================================================================

const CLASSICAL_WORKLOAD_OVEN: &str = r#"// Pure classical shift + XOR stream cipher workload
fn shift_byte(b: Byte, k: Byte) -> Byte:
  return ((b + k) % 256)

fn classical_round(msg: Byte[16], key: Byte[4]) -> Byte[16]:
  out = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for i in 0..16:
    s = shift_byte(msg[i], key[i % 4])
    out[i] = (s xor ((i * 17 + 5) & 0xFF)) & 0xFF
  return out

fn checksum(buf: Byte[16]) -> Int:
  acc = 0
  for i in 0..16:
    acc = (acc * 31 + buf[i]) % 1000000007
  return acc

msg = [0x48, 0x45, 0x4C, 0x4C, 0x4F, 0x50, 0x52, 0x4F, 0x4F, 0x46, 0x4F, 0x56, 0x45, 0x4E, 0x36, 0x21]
key = [0x03, 0x07, 0x11, 0x1D]
ct = classical_round(msg, key)
print(checksum(ct))
"#;

const AES128_SCRATCH_WORKLOAD_OVEN: &str = r#"// Pure bit-level FIPS 197 Appendix C.1 AES-128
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
ct = aes128_encrypt_scratch(pt, key)
expected = Hex("69c4e0d86a7b0430d8cdb78070b4c55a")
assert(ct == expected)
print(ct[0], ct[1], ct[14], ct[15])
"#;

const MATH_WORKLOAD_OVEN: &str = r#"// Pure math workload: modular exponentiation, GCD, and Horner polynomial eval
fn mod_pow_iter(base: Int, exp: Int, modulus: Int) -> Int:
  res = 1
  b = base % modulus
  e = exp
  while e > 0:
    if (e & 1) == 1:
      res = (res * b) % modulus
    b = (b * b) % modulus
    e = e >> 1
  return res

fn gcd_iter(a: Int, b: Int) -> Int:
  x = a
  y = b
  while y != 0:
    t = x % y
    x = y
    y = t
  return x

fn horner_mod(coeffs: Int[5], x: Int, p: Int) -> Int:
  acc = 0
  for i in 0..5:
    acc = (acc * x + coeffs[i]) % p
  return acc

p = 65537
r1 = mod_pow_iter(3, 12345, p)
r2 = gcd_iter(462, 1071)
r3 = horner_mod([7, 13, 5, 2, 19], 42, p)
print(r1, r2, r3)
"#;

#[test]
fn zero_seam_aot_parity_ast_vm_and_cook_bin_across_workloads() {
    let dir = temp_dir("aot_parity");
    let workloads = [
        ("classical", CLASSICAL_WORKLOAD_OVEN),
        ("aes128_scratch", AES128_SCRATCH_WORKLOAD_OVEN),
        ("math", MATH_WORKLOAD_OVEN),
    ];

    for (name, src) in workloads {
        let oven_path = dir.join(format!("{name}.oven"));
        let bin_path = dir.join(format!("{name}_bin"));
        fs::write(&oven_path, src).expect("write workload .oven");

        let ast = parse(src).unwrap_or_else(|e| panic!("parse {name}: {e:?}"));
        let ast_report =
            roast_file_ast_only(&ast, EvalOptions::default()).unwrap_or_else(|e| panic!("AST {name}: {e}"));
        let vm_report =
            roast_file(&ast, EvalOptions::default()).unwrap_or_else(|e| panic!("VM {name}: {e}"));

        // AST == Bytecode VM exact output parity
        assert_eq!(
            ast_report.prints, vm_report.prints,
            "AST vs VM print mismatch on `{name}`"
        );
        assert_eq!(
            ast_report.last_value, vm_report.last_value,
            "AST vs VM last_value mismatch on `{name}`"
        );

        // Compile via `oven cook --to bin` (native-rust Stage B backend)
        let cook_out = run_oven(&[
            "cook",
            oven_path.to_str().unwrap(),
            "--to",
            "bin",
            "--format",
            "json",
            "--out",
            bin_path.to_str().unwrap(),
        ]);
        assert_eq!(
            cook_out.status.code(),
            Some(0),
            "cook --to bin failed for `{name}`:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&cook_out.stdout),
            String::from_utf8_lossy(&cook_out.stderr)
        );
        let cook_json: serde_json::Value =
            serde_json::from_slice(&cook_out.stdout).expect("parse cook json");
        assert_eq!(cook_json["ok"], true);
        assert_eq!(cook_json["backend"], "native-rust");

        // Execute compiled native binary and assert exact stdout parity with AST & VM!
        let run_bin = Command::new(&bin_path)
            .output()
            .unwrap_or_else(|e| panic!("run compiled bin for {name}: {e}"));
        assert!(
            run_bin.status.success(),
            "native bin `{name}` failed: {}",
            String::from_utf8_lossy(&run_bin.stderr)
        );
        let bin_stdout = String::from_utf8_lossy(&run_bin.stdout);
        let bin_lines: Vec<String> = bin_stdout.lines().map(|l| l.to_string()).collect();
        assert_eq!(
            bin_lines, vm_report.prints,
            "Native AOT binary vs VM print mismatch on `{name}`"
        );
        assert!(
            !bin_lines.is_empty(),
            "workload `{name}` must produce observable output for parity check"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cook_to_rust_certify_emits_lean4_obligations_verified_live_with_zero_sorry() {
    let dir = temp_dir("rust_certify");
    let oven_path = dir.join("math_cert.oven");
    let out_dir = dir.join("out");
    fs::write(&oven_path, MATH_WORKLOAD_OVEN).expect("write math_cert.oven");

    let out = run_oven(&[
        "cook",
        oven_path.to_str().unwrap(),
        "--to",
        "rust",
        "--certify",
        "--verify",
        "--format",
        "json",
        "--out",
        out_dir.to_str().unwrap(),
    ]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "cook --to rust --certify --verify failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
    assert_eq!(json["ok"], true);
    assert_eq!(json["backend"], "native-rust");
    assert_eq!(json["cert"]["forbid_unsafe_code"], true);
    assert_eq!(json["cert"]["zero_unsafe_tokens"], true);
    assert_eq!(json["cert"]["lean_verified"], true);
    assert_eq!(json["cert"]["lean_status"], "verified");
    assert_eq!(json["cert"]["axiom_audit_clean"], true);

    let cert_path = out_dir.join("math_cert.cert.lean");
    let cert_text = fs::read_to_string(&cert_path).expect("read emitted .cert.lean");
    assert!(cert_text.contains("theorem witness_safe_rust"));
    assert!(cert_text.contains("theorem witness_digests_valid"));
    assert!(cert_text.contains("theorem witness_exports_preserved"));
    assert!(cert_text.contains("#print axioms witness_safe_rust"));
    assert!(cert_text.contains("#print axioms witness_digests_valid"));
    assert!(cert_text.contains("#print axioms witness_exports_preserved"));
    assert!(
        !cert_text.contains("kernel_cert_strict_l3_valid"),
        "structural digest receipt must not emit tautological kernel_cert_strict_l3_valid"
    );
    assert!(
        !cert_text.contains("sorry"),
        "certified codegen Lean artifact must contain 0 `sorry`"
    );

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// 2. Pillar 6.6 — End-to-End `oven resolve` -> `oven bake` Soundness Lock
// ===========================================================================

#[test]
fn resolve_positive_families_combinators_impossibility_and_mus() {
    let dir = temp_dir("resolve_e2e");

    // A. Positive resolution across AEAD, Hash+LENGTH_EXTENSION_IMMUNE, ADDITIVE_HOMOMORPHIC, PQ_SAFE KEM
    let pos_src = r#"
level L1

stub Channel : AEAD:
  properties: [AEAD, IND_CCA2, CONSTANT_TIME]
  view: [stateless, public_nonce]
  forbid: [QUANTUM_BROKEN]
  threat: QPT
  min_bits: classical 256, quantum 128

stub SafeHash : Hash:
  properties: [COLLISION_RESISTANT, LENGTH_EXTENSION_IMMUNE]
  view: [stateless, unkeyed]

stub TallyEnc:
  properties: [ADDITIVE_HOMOMORPHIC]

stub PqKem : KEM:
  properties: [KEM, PQ_SAFE, IND_CCA2]
  threat: QPT
"#;
    let pos_path = dir.join("positive.oven");
    fs::write(&pos_path, pos_src).expect("write positive.oven");

    let res_out = run_oven(&["resolve", pos_path.to_str().unwrap(), "--format", "json"]);
    assert_eq!(
        res_out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&res_out.stdout),
        String::from_utf8_lossy(&res_out.stderr)
    );
    let json: serde_json::Value = serde_json::from_slice(&res_out.stdout).expect("parse json");
    assert_eq!(json["ok"], true);
    let entries = json["entries"].as_array().expect("entries array");
    assert_eq!(entries.len(), 4);

    // 1) AEAD
    assert_eq!(entries[0]["stub_name"], "Channel");
    assert_eq!(entries[0]["outcome"]["outcome"], "resolved");
    let aead_names: Vec<&str> = entries[0]["outcome"]["candidates"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["name"].as_str().unwrap())
        .collect();
    assert!(aead_names.contains(&"ChaCha20_Poly1305"));

    // 2) Hash + LENGTH_EXTENSION_IMMUNE
    assert_eq!(entries[1]["stub_name"], "SafeHash");
    let hash_names: Vec<&str> = entries[1]["outcome"]["candidates"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["name"].as_str().unwrap())
        .collect();
    assert!(hash_names.contains(&"SHA3_256") || hash_names.contains(&"BLAKE3"));
    assert!(
        !hash_names.contains(&"SHA256"),
        "SHA256 is vulnerable to length-extension and must not match LENGTH_EXTENSION_IMMUNE"
    );

    // 3) ADDITIVE_HOMOMORPHIC
    assert_eq!(entries[2]["stub_name"], "TallyEnc");
    let hom_names: Vec<&str> = entries[2]["outcome"]["candidates"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["name"].as_str().unwrap())
        .collect();
    assert!(hom_names.contains(&"Paillier"));

    // 4) PQ_SAFE KEM (also includes curated combinators like HybridKEM / FO_KEM!)
    assert_eq!(entries[3]["stub_name"], "PqKem");
    let kem_names: Vec<&str> = entries[3]["outcome"]["candidates"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["name"].as_str().unwrap())
        .collect();
    assert_eq!(kem_names[0], "MLKEM");
    assert!(
        kem_names
            .iter()
            .any(|n| n.contains("HybridKEM") || n.contains("FO_KEM")),
        "expected curated KEM combinator recipe in candidates, got {kem_names:?}"
    );

    // Also verify `--emit-using` output
    let using_out = run_oven(&["resolve", pos_path.to_str().unwrap(), "--emit-using"]);
    assert_eq!(using_out.status.code(), Some(0));
    let using_str = String::from_utf8_lossy(&using_out.stdout);
    assert!(using_str.contains("--using Channel=ChaCha20_Poly1305"));
    assert!(using_str.contains("--using PqKem=MLKEM"));

    // B. Impossibility (`DETERMINISTIC + IND_CPA`) -> `E_RESOLVE_IMPOSSIBLE_SPEC`
    let imp_src = r#"
level L1
stub BadDetEnc:
  properties: [DETERMINISTIC, IND_CPA]
"#;
    let imp_path = dir.join("impossible.oven");
    fs::write(&imp_path, imp_src).expect("write impossible.oven");
    let imp_out = run_oven(&["resolve", imp_path.to_str().unwrap(), "--format", "json"]);
    assert_ne!(imp_out.status.code(), Some(0));
    let imp_json: serde_json::Value = serde_json::from_slice(&imp_out.stdout).expect("parse json");
    assert_eq!(imp_json["ok"], false);
    assert_eq!(imp_json["entries"][0]["outcome"]["outcome"], "impossible");
    assert_eq!(
        imp_json["entries"][0]["outcome"]["code"],
        "E_RESOLVE_IMPOSSIBLE_SPEC"
    );

    // C. Catalog-gap MUS (`ADDITIVE_HOMOMORPHIC + PQ_SAFE`) -> `E_RESOLVE_NO_MATCH` + exact MUS
    let mus_src = r#"
level L1
stub PqHomEnc:
  properties: [ADDITIVE_HOMOMORPHIC, PQ_SAFE]
"#;
    let mus_path = dir.join("mus.oven");
    fs::write(&mus_path, mus_src).expect("write mus.oven");
    let mus_out = run_oven(&["resolve", mus_path.to_str().unwrap(), "--format", "json"]);
    assert_ne!(mus_out.status.code(), Some(0));
    let mus_json: serde_json::Value = serde_json::from_slice(&mus_out.stdout).expect("parse json");
    assert_eq!(mus_json["ok"], false);
    assert_eq!(mus_json["entries"][0]["outcome"]["outcome"], "no_match");
    assert_eq!(mus_json["entries"][0]["outcome"]["code"], "E_RESOLVE_NO_MATCH");
    let mus_vec = mus_json["entries"][0]["outcome"]["minimal_unsat_subset"]
        .as_array()
        .unwrap();
    assert_eq!(
        mus_vec.len(),
        2,
        "exact MUS for ADDITIVE_HOMOMORPHIC + PQ_SAFE must have 2 elements: {mus_vec:?}"
    );
    let near_misses = mus_json["entries"][0]["outcome"]["rejected_near_misses"]
        .as_array()
        .unwrap();
    assert!(
        near_misses.iter().any(|nm| nm["name"] == "Paillier"),
        "expected Paillier as rejected near-miss: {near_misses:?}"
    );

    // D. Byte-identical JSON parity with `proofoven-wasm::resolve`!
    for (label, src, allow_legacy, quantum) in [
        ("positive", pos_src, false, false),
        ("positive_quantum", pos_src, false, true),
        ("impossible", imp_src, false, false),
        ("mus", mus_src, false, false),
    ] {
        let fpath = dir.join(format!("parity_{label}.oven"));
        fs::write(&fpath, src).expect("write parity .oven");
        let mut args = vec!["resolve", fpath.to_str().unwrap(), "--format", "json"];
        if allow_legacy {
            args.push("--allow-legacy");
        }
        if quantum {
            args.push("--quantum");
        }
        let cli_out = run_oven(&args);
        let cli_json_str = String::from_utf8_lossy(&cli_out.stdout).trim().to_string();
        let wasm_json_str = proofoven_wasm::resolve(src, allow_legacy, quantum);
        assert_eq!(
            cli_json_str, wasm_json_str,
            "CLI `oven resolve --format json` vs `proofoven_wasm::resolve` mismatch on `{label}`"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn resolve_behavioral_law_positive_and_counterexample_rejection() {
    let dir = temp_dir("resolve_laws");

    // Positive AEAD roundtrip + 96-bit nonce law:
    // ChaCha20_Poly1305 & AES_GCM PASS (96-bit nonce), Ascon FAILS (128-bit nonce) with counterexample!
    // SC-05 intentionally marks AES_GCM `constant_time: false` (GHASH table lookups are
    // secret-indexed), so requiring CONSTANT_TIME here would legitimately exclude AES_GCM.
    let pos_law_src = r#"
level L1

stub Channel : AEAD:
  properties: [AEAD, IND_CCA2]
  view: [stateless, public_nonce]
  law roundtrip(k, n, m, ad): dec(k, n, enc(k, n, m, ad), ad) == m
  law nonce96: nonce_len == 96
"#;
    let pos_path = dir.join("law_pos.oven");
    fs::write(&pos_path, pos_law_src).expect("write law_pos.oven");
    let pos_out = run_oven(&["resolve", pos_path.to_str().unwrap(), "--format", "json"]);
    assert_eq!(
        pos_out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&pos_out.stdout),
        String::from_utf8_lossy(&pos_out.stderr)
    );
    let pos_json: serde_json::Value = serde_json::from_slice(&pos_out.stdout).expect("parse json");
    assert_eq!(pos_json["ok"], true);
    let surviving: Vec<&str> = pos_json["entries"][0]["outcome"]["candidates"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["name"].as_str().unwrap())
        .collect();
    assert!(surviving.contains(&"ChaCha20_Poly1305"));
    assert!(surviving.contains(&"AES_GCM"));
    assert!(
        !surviving.contains(&"Ascon"),
        "Ascon (128-bit nonce) must be rejected by `law nonce96: nonce_len == 96`"
    );
    let rejections = pos_json["entries"][0]["law_rejections"].as_array().unwrap();
    assert!(
        rejections
            .iter()
            .any(|r| r["candidate"] == "Ascon" && r["law_name"] == "nonce96"),
        "expected Ascon law_rejection for nonce96, got {rejections:?}"
    );

    // Negative behavioral law: `law identity(m): hash(m) == m` MUST reject all hash candidates
    // with concrete hex counterexample input `m`!
    let neg_law_src = r#"
level L1

stub BadHash : Hash:
  properties: [COLLISION_RESISTANT, LENGTH_EXTENSION_IMMUNE]
  view: [stateless, unkeyed]
  law identity(m): hash(m) == m
"#;
    let neg_path = dir.join("law_neg.oven");
    fs::write(&neg_path, neg_law_src).expect("write law_neg.oven");
    let neg_out = run_oven(&["resolve", neg_path.to_str().unwrap(), "--format", "json"]);
    assert_ne!(neg_out.status.code(), Some(0));
    let neg_json: serde_json::Value = serde_json::from_slice(&neg_out.stdout).expect("parse json");
    assert_eq!(neg_json["ok"], false);
    assert_eq!(neg_json["entries"][0]["outcome"]["outcome"], "no_match");
    let neg_rejs = neg_json["entries"][0]["law_rejections"].as_array().unwrap();
    assert!(
        neg_rejs.iter().any(|r| {
            r["law_name"] == "identity"
                && r["inputs"]["m"]
                    .as_str()
                    .is_some_and(|v| v.starts_with("0x"))
        }),
        "expected concrete hex counterexample `m=0x...` in law_rejections, got {neg_rejs:?}"
    );

    // Byte-identical JSON parity with `proofoven-wasm::resolve` on behavioral laws too!
    assert_eq!(
        String::from_utf8_lossy(&pos_out.stdout).trim(),
        proofoven_wasm::resolve(pos_law_src, false, false)
    );
    assert_eq!(
        String::from_utf8_lossy(&neg_out.stdout).trim(),
        proofoven_wasm::resolve(neg_law_src, false, false)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn resolve_write_auto_resolve_and_l3_unpinned_gate() {
    let dir = temp_dir("resolve_write_and_l3");

    // 1) `--write` materialization -> `oven roast` + `oven bake` soundness lock
    let l1_src = r#"level L1

stub HashFn : Hash:
  properties: [COLLISION_RESISTANT, LENGTH_EXTENSION_IMMUNE]
  view: [stateless, unkeyed]
  law det(m): hash(m) == hash(m)

digest = HashFn("hello proofoven")
assert(len(digest) == 32)
print(len(digest))
"#;
    let write_path = dir.join("materialize.oven");
    fs::write(&write_path, l1_src).expect("write materialize.oven");

    // First test `oven roast --auto-resolve` BEFORE materializing `--write`
    let auto_roast = run_oven(&[
        "roast",
        write_path.to_str().unwrap(),
        "--auto-resolve",
        "--format",
        "json",
    ]);
    assert_eq!(
        auto_roast.status.code(),
        Some(0),
        "oven roast --auto-resolve failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&auto_roast.stdout),
        String::from_utf8_lossy(&auto_roast.stderr)
    );
    let roast_json: serde_json::Value =
        serde_json::from_slice(&auto_roast.stdout).expect("parse roast json");
    assert_eq!(roast_json["ok"], true);
    assert_eq!(roast_json["prints"][0], "32");
    assert!(
        roast_json["auto_resolved"]["HashFn"].is_string(),
        "expected HashFn in auto_resolved: {roast_json}"
    );

    // Now test `oven bake --auto-resolve --suggest-primitives` at L1 (must succeed!)
    let auto_bake_l1 = run_oven(&[
        "bake",
        write_path.to_str().unwrap(),
        "--auto-resolve",
        "--suggest-primitives",
        "--no-lean",
        "--format",
        "json",
    ]);
    assert_eq!(
        auto_bake_l1.status.code(),
        Some(0),
        "oven bake --auto-resolve at L1 failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&auto_bake_l1.stdout),
        String::from_utf8_lossy(&auto_bake_l1.stderr)
    );
    let bake_l1_json: serde_json::Value =
        serde_json::from_slice(&auto_bake_l1.stdout).expect("parse bake json");
    assert_eq!(bake_l1_json["ok"], true);
    assert!(bake_l1_json["auto_resolved"]["HashFn"].is_string());
    assert!(bake_l1_json["suggested_primitives"].is_array());

    // Now run `oven resolve --write` to materialize the concrete import into the file!
    let write_out = run_oven(&["resolve", write_path.to_str().unwrap(), "--write"]);
    assert_eq!(
        write_out.status.code(),
        Some(0),
        "resolve --write failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&write_out.stdout),
        String::from_utf8_lossy(&write_out.stderr)
    );
    let materialized = fs::read_to_string(&write_path).expect("read materialized .oven");
    assert!(
        materialized.contains("import std.crypto.") && materialized.contains("as HashFn"),
        "expected materialized import in file, got:\n{materialized}"
    );
    assert!(
        !materialized.contains("stub HashFn"),
        "stub block should be replaced after --write:\n{materialized}"
    );

    // Materialized file must roast AND bake cleanly WITHOUT `--auto-resolve`!
    let roast_after = run_oven(&["roast", write_path.to_str().unwrap(), "--format", "json"]);
    assert_eq!(roast_after.status.code(), Some(0));
    let bake_after = run_oven(&[
        "bake",
        write_path.to_str().unwrap(),
        "--no-lean",
        "--format",
        "json",
    ]);
    assert_eq!(bake_after.status.code(), Some(0));

    // 2) `L3 --strict --auto-resolve` MUST reject with `E_L3_UNPINNED_AUTO_RESOLVE`!
    let l3_src = r#"level L3

stub KemPrim : KEM:
  properties: [KEM, IND_CCA2, PQ_SAFE]
  threat: QPT
  min_bits: classical 128, quantum 128
"#;
    let l3_path = dir.join("l3_unpinned.oven");
    fs::write(&l3_path, l3_src).expect("write l3_unpinned.oven");

    let l3_out = run_oven(&[
        "bake",
        l3_path.to_str().unwrap(),
        "--strict",
        "--auto-resolve",
        "--no-lean",
        "--format",
        "json",
    ]);
    assert_ne!(
        l3_out.status.code(),
        Some(0),
        "L3 --strict --auto-resolve MUST exit non-zero"
    );
    let l3_json: serde_json::Value =
        serde_json::from_slice(&l3_out.stdout).expect("parse L3 bake json");
    assert_eq!(l3_json["ok"], false);
    assert!(
        l3_json["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["code"] == "E_L3_UNPINNED_AUTO_RESOLVE"),
        "expected E_L3_UNPINNED_AUTO_RESOLVE diagnostic, got: {l3_json}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// ===========================================================================
// 3. Pillar 6.2 & 6.4 CLI Wiring (`oven attack --pillar equiv|sym|zk` & `audit-axioms`)
// ===========================================================================

#[test]
fn attack_pillar_equiv_distinguishes_and_verifies_equivalence_cli_and_wasm() {
    let dir = temp_dir("attack_equiv");

    let equiv_src = r#"level L1

protocol SecureEncDiff:
  round 1:
    Alice:
      k <-$ Z_q
      r <-$ Z_q
      ct = senc(diff((m0, r), (m1, r)), k)
    Alice -> Bob: ct
"#;
    let equiv_path = dir.join("equiv.oven");
    fs::write(&equiv_path, equiv_src).expect("write equiv.oven");

    let eq_out = run_oven(&[
        "attack",
        equiv_path.to_str().unwrap(),
        "--pillar",
        "equiv",
        "--format",
        "json",
    ]);
    assert_eq!(
        eq_out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&eq_out.stdout),
        String::from_utf8_lossy(&eq_out.stderr)
    );
    let eq_json: serde_json::Value = serde_json::from_slice(&eq_out.stdout).expect("parse json");
    assert_eq!(eq_json["ok"], true);
    assert_eq!(eq_json["trace_equiv"][0]["status"], "equivalent");

    // Also test WASM `trace_equiv` on the exact same protocol
    let wasm_eq: serde_json::Value =
        serde_json::from_str(&proofoven_wasm::trace_equiv(equiv_src)).expect("wasm json");
    assert_eq!(wasm_eq["ok"], true);
    assert_eq!(wasm_eq["all_equivalent"], true);
    assert_eq!(wasm_eq["entries"][0]["status"], "equivalent");

    // Distinguishable protocol: hashes `diff(m0, m1)` on public values so attacker compares `H(m0) == tag`
    let leak_src = r#"level L1

protocol BrokenHashDiff:
  round 1:
    Alice:
      tag = H(diff(m0, m1))
    Alice -> Bob: tag
"#;
    let leak_path = dir.join("leaky.oven");
    fs::write(&leak_path, leak_src).expect("write leaky.oven");

    let leak_out = run_oven(&[
        "attack",
        leak_path.to_str().unwrap(),
        "--pillar",
        "equiv",
        "--format",
        "json",
    ]);
    assert_eq!(
        leak_out.status.code(),
        Some(5),
        "distinguishable protocol must exit 5:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&leak_out.stdout),
        String::from_utf8_lossy(&leak_out.stderr)
    );
    let leak_json: serde_json::Value =
        serde_json::from_slice(&leak_out.stdout).expect("parse json");
    assert_eq!(leak_json["ok"], false);
    assert_eq!(leak_json["trace_equiv"][0]["status"], "distinguished");
    assert_eq!(
        leak_json["trace_equiv"][0]["verdict"]["Distinguished"]["reexecuted_verified"],
        true
    );

    let wasm_leak: serde_json::Value =
        serde_json::from_str(&proofoven_wasm::trace_equiv(leak_src)).expect("wasm json");
    assert_eq!(wasm_leak["ok"], true);
    assert_eq!(wasm_leak["all_equivalent"], false);
    assert_eq!(wasm_leak["entries"][0]["status"], "distinguished");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn attack_pillar_sym_all_pillar64c_engines_and_zk_ac4_and_audit_axioms_152() {
    // 1) Pillar 6.4c symmetric engines via `--pillar sym --sym-mode all`
    let sym_out = run_oven(&[
        "attack",
        "--pillar",
        "sym",
        "--sym-mode",
        "all",
        "--format",
        "json",
    ]);
    assert_eq!(
        sym_out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&sym_out.stdout),
        String::from_utf8_lossy(&sym_out.stderr)
    );
    let sym_json: serde_json::Value = serde_json::from_slice(&sym_out.stdout).expect("parse json");
    assert_eq!(sym_json["ok"], true);
    assert_eq!(sym_json["sym_mode"], "all");
    let eng = &sym_json["sym_engines"];
    assert_eq!(eng["impossible_diffs"].as_array().unwrap().len(), 2);
    assert_eq!(eng["impossible_diffs"][0]["impossible_found"], true);
    assert_eq!(eng["impossible_diffs"][0]["lrat_verified"], true);
    assert_eq!(eng["boomerangs"].as_array().unwrap().len(), 2);
    // DS:EXT-GW5-78: 1-round S-box BCT check verifies S-box table only, not a full multi-round quartet.
    assert_eq!(eng["boomerangs"][0]["verified"], false);
    assert!(
        eng["boomerangs"][0]["summary"]
            .as_str()
            .unwrap_or("")
            .contains("sbox_verified=true"),
        "boomerang summary: {}",
        eng["boomerangs"][0]["summary"]
    );
    assert_eq!(eng["rotational_xors"].as_array().unwrap().len(), 2);
    assert_eq!(eng["rotational_xors"][0]["verified"], true);
    assert_eq!(eng["division_properties"].as_array().unwrap().len(), 2);
    assert_eq!(eng["division_properties"][0]["verified"], true);
    assert_eq!(eng["division_properties"][0]["concrete_xor_sum_zero"], true);
    assert_eq!(eng["division_properties"][0]["lrat_verified"], false);
    assert!(
        eng["division_properties"][0]["summary"]
            .as_str()
            .unwrap_or("")
            .contains("LRAT=uncertified"),
        "division summary: {}",
        eng["division_properties"][0]["summary"]
    );

    // 2) Pillar 6.4b linear-first AC4 reporting via `--pillar zk`
    let dir = temp_dir("attack_zk_ac4");
    let zk_src = r#"level L1

zk_tx UnderConstrainedLinear(out: Field)
  private: (x: Field, y: Field)
  require:
    x + y == out

zk_tx UniqueLinear(out: Field)
  private: (a: Field, b: Field)
  require:
    a + b == out
    a - b == 1
"#;
    let zk_path = dir.join("zk_ac4.oven");
    fs::write(&zk_path, zk_src).expect("write zk_ac4.oven");

    let zk_out = run_oven(&[
        "attack",
        zk_path.to_str().unwrap(),
        "--pillar",
        "zk",
        "--format",
        "json",
    ]);
    assert_eq!(
        zk_out.status.code(),
        Some(5),
        "under-constrained ZK circuit must exit 5:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&zk_out.stdout),
        String::from_utf8_lossy(&zk_out.stderr)
    );
    let zk_json: serde_json::Value = serde_json::from_slice(&zk_out.stdout).expect("parse json");
    let ac4 = zk_json["ac4_audit"].as_array().expect("ac4_audit array");
    assert_eq!(ac4.len(), 2);
    assert_eq!(ac4[0]["target"], "UnderConstrainedLinear");
    assert_eq!(ac4[0]["status"], "under_constrained");
    assert_ne!(ac4[0]["witness_1"], ac4[0]["witness_2"]);
    assert_eq!(ac4[1]["target"], "UniqueLinear");
    assert_eq!(ac4[1]["status"], "uniquely_determined");
    assert_eq!(ac4[1]["linear_eliminated_count"], 2);

    // 3) `oven audit-axioms` live 152/152 rewrite rule bijection & clean axioms
    let audit_out = run_oven(&["audit-axioms", "--format", "json"]);
    assert_eq!(
        audit_out.status.code(),
        Some(0),
        "audit-axioms failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&audit_out.stdout),
        String::from_utf8_lossy(&audit_out.stderr)
    );
    let audit_json: serde_json::Value =
        serde_json::from_slice(&audit_out.stdout).expect("parse audit json");
    assert_eq!(audit_json["ok"], true);
    assert_eq!(audit_json["total_rewrite_rules"], 153);
    assert_eq!(audit_json["matched_rewrite_rules"], 153);
    assert_eq!(audit_json["report"]["bijection_ok"], true);
    assert_eq!(audit_json["report"]["passed"], true);

    let _ = fs::remove_dir_all(&dir);
}
