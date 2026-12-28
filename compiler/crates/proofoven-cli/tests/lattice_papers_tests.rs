use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

use proofoven_eval::{roast_file, roast_file_ast_only, EvalOptions};
use proofoven_syntax::parse;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

#[test]
fn lattice_all_9_academic_paper_and_protocol_oven_tests_pass() {
    let dir = repo_root().join("tests/lattice");
    let papers = [
        "01_merkle_hellman_cjloss.oven",
        "02_ntru_hps98_attack.oven",
        "03_regev_lwe_bai_galbraith.oven",
        "04_ajtai_micciancio_regev_sis.oven",
        "05_gpv_falcon_trapdoor_sig.oven",
        "06_ggh_nguyen_break.oven",
        "07_boneh_venkatesan_minerva_hnp.oven",
        "08_coppersmith_boneh_durfee_rsa.oven",
        "09_gama_nguyen_goldstein_mayer_rhf.oven",
    ];

    for file in papers {
        let path = dir.join(file);
        assert!(path.exists(), "missing lattice paper test file: {}", path.display());

        // Verify 100% keyboard ASCII source
        let raw = fs::read(&path).expect("read paper test file");
        assert!(
            raw.iter()
                .all(|&b| b == b'\n' || b == b'\r' || b == b'\t' || (0x20..=0x7E).contains(&b)),
            "non-ASCII byte found in {file}"
        );

        let t0 = Instant::now();
        let out = Command::new(oven_bin())
            .args(["test", "--format", "json"])
            .arg(&path)
            .output()
            .expect("run oven test");
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;

        assert!(
            out.status.success(),
            "oven test failed on {file}:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );

        let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
            panic!(
                "failed to parse oven test JSON on {file}: {e}\nraw={}",
                String::from_utf8_lossy(&out.stdout)
            )
        });
        assert_eq!(json["ok"].as_bool(), Some(true), "{file}: ok != true");
        assert_eq!(json["failed"].as_u64(), Some(0), "{file}: failed != 0");
        let passed = json["passed"].as_u64().unwrap_or(0);
        assert!(passed >= 1, "{file}: expected >= 1 passed tests, got {passed}");

        eprintln!("[PASS] {file:<44} passed={passed} wall={elapsed_ms:.1}ms");
    }
}

#[test]
fn lattice_ast_vm_wasm_and_cli_exact_parity() {
    let src = r#"
level L1
import std.lattice.Lattice

fn parity_suite() -> Tuple:
  // 1. lll_with_transform, hnf, ==, and exact membership `in`
  L = Lattice([[1, 13, 170], [0, 3, 41], [0, 0, 5]])
  (L_lll, U) = L.lll_with_transform(0.99)
  L_hnf = L.hnf()
  assert(L_lll == L)
  assert(L_hnf == L)
  assert(U * L.basis == L_lll.basis)
  assert(abs(det(U)) == 1)
  assert([1, 13, 170] in L_lll)
  assert(!([1, 0, 0] in L_lll))

  // 2. q_ary_perp construction and kernel verification
  A = [[1, 2, 3, 4], [5, 6, 7, 8]]
  Lp = Lattice.q_ary_perp(A, 17)
  assert([17, 0, 0, 0] in Lp)
  Lp_red = Lp.lll()
  assert(Lp_red == Lp)

  // 3. NTRU lattice constructor
  L_ntru = Lattice.ntru([3, 5, 7, 11], 97)
  L_ntru_red = L_ntru.lll()
  assert(L_ntru_red == L_ntru)

  // 4. Exact SVP and CVP enumeration
  L_small = Lattice([[3, 1, 0], [0, 3, 1], [1, 0, 3]])
  sv = L_small.svp()
  cv = L_small.cvp_exact([4, 2, 5])
  assert(sv in L_small)
  assert(cv in L_small)

  // 5. Discrete Gaussian lattice sampling (deterministic under --seed)
  g_sample = L_lll.sample_gaussian([2, -1, 3], 6.0)
  assert(g_sample in L)

  print("parity_ok")
  return (L_hnf.basis, U, Lp_red.det_sq(), L_ntru_red.rank, sv, cv, g_sample)

parity_suite()
"#;

    let seed_u64: u64 = 0x1234_5678_9ABC_DEF0;
    let seed_hex = "0x123456789abcdef0";

    // 1. AST-only interpreter
    let ast = parse(src).expect("parse parity snippet");
    let opts = EvalOptions {
        seed: seed_u64,
        allow_io: false,
        ..EvalOptions::default()
    };
    let ast_rep = roast_file_ast_only(&ast, opts.clone()).expect("AST eval failed");

    // 2. VM bytecode engine
    let vm_rep = roast_file(&ast, opts).expect("VM eval failed");
    assert_eq!(
        vm_rep.last_value, ast_rep.last_value,
        "VM vs AST last_value mismatch"
    );
    assert_eq!(vm_rep.prints, ast_rep.prints, "VM vs AST prints mismatch");
    assert_eq!(
        vm_rep.warnings, ast_rep.warnings,
        "VM vs AST warnings mismatch"
    );

    let expected_display = vm_rep.last_value.to_display_string();

    // 3. WASM entrypoint (`proofoven_wasm::roast`)
    let wasm_raw = proofoven_wasm::roast(src, seed_hex, "");
    let wasm_json: serde_json::Value =
        serde_json::from_str(&wasm_raw).expect("parse wasm roast JSON");
    assert_eq!(
        wasm_json["ok"].as_bool(),
        Some(true),
        "WASM roast failed: {wasm_raw}"
    );
    assert_eq!(
        wasm_json["outputs"].as_str(),
        Some(expected_display.as_str()),
        "WASM vs VM/AST outputs mismatch"
    );
    let wasm_logs: Vec<String> = wasm_json["logs"]
        .as_array()
        .expect("wasm logs array")
        .iter()
        .map(|v| v.as_str().unwrap_or("").to_string())
        .collect();
    assert_eq!(wasm_logs, vm_rep.prints, "WASM vs VM/AST prints mismatch");

    // 4. Native CLI (`oven roast --format json --seed ...`)
    let tmp = std::env::temp_dir().join("proofoven_lattice_parity_test.oven");
    fs::write(&tmp, src).expect("write temp parity file");
    let cli_out = Command::new(oven_bin())
        .args(["roast", "--format", "json", "--seed", seed_hex])
        .arg(&tmp)
        .output()
        .expect("run oven roast");
    let _ = fs::remove_file(&tmp);

    assert!(
        cli_out.status.success(),
        "oven roast failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&cli_out.stdout),
        String::from_utf8_lossy(&cli_out.stderr)
    );
    let cli_json: serde_json::Value =
        serde_json::from_slice(&cli_out.stdout).expect("parse cli roast JSON");
    assert_eq!(cli_json["ok"].as_bool(), Some(true));
    assert_eq!(
        cli_json["last_value"].as_str(),
        Some(expected_display.as_str()),
        "CLI vs VM/AST/WASM last_value mismatch"
    );
    let cli_prints: Vec<String> = cli_json["prints"]
        .as_array()
        .expect("cli prints array")
        .iter()
        .map(|v| v.as_str().unwrap_or("").to_string())
        .collect();
    assert_eq!(cli_prints, vm_rep.prints, "CLI vs VM/AST prints mismatch");

    // 5. Verify deterministic reproducibility across two identical-seed WASM runs
    let wasm_raw_2 = proofoven_wasm::roast(src, seed_hex, "");
    let wasm_json_2: serde_json::Value =
        serde_json::from_str(&wasm_raw_2).expect("parse second wasm roast JSON");
    assert_eq!(
        wasm_json_2["outputs"], wasm_json["outputs"],
        "identical --seed must produce byte-for-byte identical Gaussian sampling outputs"
    );
}

#[test]
fn lattice_constant_time_cli_lint_flags_secret_lll() {
    let tmp_dir = std::env::temp_dir().join("proofoven_lattice_ct_lint_test");
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir).unwrap();

    // 1. Variable-time Lattice(B).lll() on Secret(Matrix) inside @constant_time MUST fail with E_TYPE_SECRET_VARTIME_OP
    let bad_path = tmp_dir.join("bad_ct_lattice.oven");
    fs::write(
        &bad_path,
        r#"
level L1
import std.lattice.Lattice

@constant_time
fn leaky_reduce(B: Secret(Matrix)) -> Lattice:
  return Lattice(B).lll()
"#,
    )
    .unwrap();

    let bad_out = Command::new(oven_bin())
        .args(["check", "--format", "json"])
        .arg(&bad_path)
        .output()
        .expect("run oven check on leaky_reduce");

    assert!(
        !bad_out.status.success(),
        "expected oven check to fail on @constant_time Lattice(B).lll() with Secret(Matrix)"
    );
    let bad_stdout = String::from_utf8_lossy(&bad_out.stdout);
    let bad_json: serde_json::Value = serde_json::from_slice(&bad_out.stdout).unwrap_or_else(|e| {
        panic!("failed to parse oven check JSON: {e}\nstdout={bad_stdout}")
    });
    let diags = bad_json["diagnostics"]
        .as_array()
        .expect("diagnostics array in oven check JSON");
    assert!(
        diags
            .iter()
            .any(|d| d["code"].as_str() == Some("E_TYPE_SECRET_VARTIME_OP")),
        "expected E_TYPE_SECRET_VARTIME_OP in oven check JSON diagnostics, got:\n{bad_stdout}"
    );

    // 2. Public / explicitly declassified matrix inside @constant_time passes cleanly
    let ok_path = tmp_dir.join("ok_ct_lattice.oven");
    fs::write(
        &ok_path,
        r#"
level L1
import std.lattice.Lattice

@constant_time
fn public_reduce(B: Matrix) -> Lattice:
  return Lattice(B).lll()
"#,
    )
    .unwrap();

    let ok_out = Command::new(oven_bin())
        .args(["check", "--format", "json"])
        .arg(&ok_path)
        .output()
        .expect("run oven check on public_reduce");

    assert!(
        ok_out.status.success(),
        "expected public Lattice(B).lll() in @constant_time to pass:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&ok_out.stdout),
        String::from_utf8_lossy(&ok_out.stderr)
    );

    let _ = fs::remove_dir_all(&tmp_dir);
}
