use std::path::{Path, PathBuf};
use std::process::Command;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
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

fn run_oven(args: &[&str]) -> std::process::Output {
    Command::new(oven_bin())
        .current_dir(repo_root())
        .args(args)
        .output()
        .expect("failed to execute oven binary")
}

const ALL_19_OVEN_FILES: &[&str] = &[
    "tests/phase01/syntax/01_blocks_keywords_precedence.oven",
    "tests/phase01/syntax/02_control_flow_turing.oven",
    "tests/phase01/syntax/03_closures_and_comprehensions.oven",
    "tests/phase01/syntax/04_protocols_logging_stubs.oven",
    "tests/phase01/syntax/05_zk_tx_bench_tests.oven",
    "tests/phase01/syntax/06_large_theorem_syntax.oven",
    "tests/phase01/algorithms/caesar.oven",
    "tests/phase01/algorithms/vigenere.oven",
    "tests/phase01/algorithms/feistel.oven",
    "tests/phase01/algorithms/aes128.oven",
    "tests/phase01/algorithms/math_crt_ec.oven",
    "tests/phase01/algorithms/schnorr_and_ot.oven",
    "tests/phase01/algorithms/psi_ca.oven",
    "tests/phase01/large_cases/lc01_cipher_lab.oven",
    "tests/phase01/large_cases/lc02_psi_suite.oven",
    "tests/phase01/large_cases/lc03_mpc_zk_showcase.oven",
    "tests/phase01/large_cases/lc04_stress_1500loc.oven",
    "benchmarks/symmetric/aes128_and_classics.oven",
    "benchmarks/psi/psi_ca.oven",
    "benchmarks/psi/psi_sum.oven",
    "benchmarks/psi/psi_ecdh.oven",
];

#[test]
fn tandem_all_19_oven_files_compile_and_format_idempotently() {
    for rel in ALL_19_OVEN_FILES {
        let out = run_oven(&["compile", rel, "--format", "json"]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        let json: serde_json::Value =
            serde_json::from_str(&stdout).unwrap_or_else(|e| panic!("invalid JSON for {rel}: {e}\n{stdout}"));
        if *rel == "tests/phase01/large_cases/lc02_psi_suite.oven" {
            // R2-CMP-06: lc02_psi_suite.oven carries an intentional Stage 1 Severity::Error
            // (E_ADEQ_PROTOCOL_IDENTITY_MISMATCH), so `oven compile` must fail closed.
            assert!(
                !out.status.success(),
                "expected oven compile to fail closed on {rel} (R2-CMP-06):\nstdout: {stdout}\nstderr: {stderr}"
            );
            assert_eq!(json["ok"], false, "expected ok=false for {rel}: {stdout}");
        } else {
            assert!(
                out.status.success(),
                "oven compile failed on {rel}:\nstdout: {stdout}\nstderr: {stderr}"
            );
            assert_eq!(json["ok"], true, "expected ok=true for {rel}: {stdout}");
        }
        assert!(
            json["blake3_digest"].as_str().is_some_and(|s| s.len() == 64),
            "missing blake3_digest for {rel}"
        );
        assert!(
            json["proof_pure_digest"].as_str().is_some_and(|s| s.len() == 64),
            "missing proof_pure_digest for {rel}"
        );

        let src = std::fs::read_to_string(repo_root().join(rel)).unwrap();
        let f1 = proofoven_syntax::format_source(&src)
            .unwrap_or_else(|e| panic!("format_source failed on {rel}: {e:?}"));
        let f2 = proofoven_syntax::format_source(&f1)
            .unwrap_or_else(|e| panic!("second format_source failed on {rel}: {e:?}"));
        assert_eq!(f1, f2, "formatter not idempotent on {rel}");
    }
}

#[test]
fn tandem_syntax_and_algorithm_executable_tests_pass() {
    let fast_test_files = [
        "tests/phase01/syntax/01_blocks_keywords_precedence.oven",
        "tests/phase01/syntax/02_control_flow_turing.oven",
        "tests/phase01/syntax/03_closures_and_comprehensions.oven",
        "tests/phase01/syntax/04_protocols_logging_stubs.oven",
        "tests/phase01/syntax/05_zk_tx_bench_tests.oven",
        "tests/phase01/algorithms/aes128.oven",
        "tests/phase01/algorithms/feistel.oven",
        "tests/phase01/algorithms/math_crt_ec.oven",
        "tests/phase01/algorithms/schnorr_and_ot.oven",
        "tests/phase01/algorithms/psi_ca.oven",
        "tests/phase01/large_cases/lc03_mpc_zk_showcase.oven",
        "benchmarks/symmetric/aes128_and_classics.oven",
    ];
    for rel in fast_test_files {
        let out = run_oven(&["test", rel, "--format", "plain"]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "oven test failed on {rel}:\nstdout: {stdout}\nstderr: {stderr}"
        );
    }
}

#[test]
fn tandem_bake_verdicts_across_broken_underbaked_and_baked() {
    // Bare algorithm files without security claims: `oven bake` returns NoClaims (exit 0),
    // while `oven attack` performs claim-free cryptanalysis and returns BURNT (exit 5).
    for bare_broken in [
        "tests/phase01/algorithms/caesar.oven",
        "tests/phase01/algorithms/vigenere.oven",
        "tests/phase01/algorithms/feistel.oven",
    ] {
        let out = run_oven(&["bake", bare_broken, "--format", "plain"]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert_eq!(
            out.status.code(),
            Some(0),
            "expected NO CLAIMS (exit 0) on bare {bare_broken}, got {:?}:\n{stdout}",
            out.status.code()
        );
        assert!(
            stdout.contains("NO CLAIMS"),
            "expected NO CLAIMS card on {bare_broken}:\n{stdout}"
        );
        assert!(
            stdout.contains("W_BAKE_NO_CLAIMS"),
            "expected W_BAKE_NO_CLAIMS on {bare_broken}:\n{stdout}"
        );
    }

    for broken_atk in [
        "tests/phase01/algorithms/caesar.oven",
        "tests/phase01/algorithms/vigenere.oven",
        "benchmarks/v2/correctness_suite/cases/broken/b03_feistel_2r_cpa.oven",
    ] {
        let out = run_oven(&["attack", broken_atk, "--format", "plain"]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert_eq!(
            out.status.code(),
            Some(5),
            "expected BURNT (exit 5) on `oven attack {broken_atk}`, got {:?}:\n{stdout}",
            out.status.code()
        );
        assert!(stdout.contains("BURNT"), "expected BURNT card on {broken_atk}:\n{stdout}");
        assert!(stdout.contains("Repair Recipe"), "expected Repair Recipe on {broken_atk}:\n{stdout}");
    }

    let underbaked = run_oven(&["bake", "tests/phase01/large_cases/lc02_psi_suite.oven", "--format", "plain"]);
    let ub_out = String::from_utf8_lossy(&underbaked.stdout);
    assert_eq!(
        underbaked.status.code(),
        Some(3),
        "expected UNDERBAKED (exit 3) on lc02_psi_suite.oven:\n{ub_out}"
    );
    assert!(ub_out.contains("E_ADEQ_PROTOCOL_IDENTITY_MISMATCH"));

    // Bare AES-128 file has no security claims -> NoClaims (exit 0) + no attack found.
    {
        let clean = "tests/phase01/algorithms/aes128.oven";
        let out = run_oven(&["bake", clean, "--format", "plain"]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert_eq!(
            out.status.code(),
            Some(0),
            "expected a clean bake (exit 0) on {clean}:\n{stdout}"
        );
        assert!(
            stdout.contains("FINDINGS DETECTED WITHIN MODEL")
                || stdout.contains("NO ATTACK FOUND WITHIN MODEL"),
            "expected honest horizon status on {clean}:\n{stdout}"
        );
        assert!(
            !stdout.contains("ATTACK FOUND & RE-EXECUTED"),
            "unexpected re-executed attack on {clean}:\n{stdout}"
        );
    }

    // Wave 1' (Spec 15 F3): PSI files use unchecked tactics (stat_tvd, hinted egg, realizes) at L3,
    // so they fail closed as UNDERBAKED (exit 3, E_PROVER_UNCHECKED_TACTIC) with zero attacks found.
    for f3_underbaked in [
        "tests/phase01/algorithms/psi_ca.oven",
        "benchmarks/psi/psi_ca.oven",
        "benchmarks/psi/psi_sum.oven",
        "benchmarks/psi/psi_ecdh.oven",
    ] {
        let out = run_oven(&["bake", f3_underbaked, "--format", "plain"]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert_eq!(
            out.status.code(),
            Some(3),
            "expected UNDERBAKED (exit 3 under Wave 1' F3) on {f3_underbaked}:\n{stdout}"
        );
        assert!(
            stdout.contains("UNDERBAKED") && stdout.contains("E_PROVER_UNCHECKED_TACTIC"),
            "expected UNDERBAKED + E_PROVER_UNCHECKED_TACTIC on {f3_underbaked}:\n{stdout}"
        );
        assert!(
            stdout.contains("FINDINGS DETECTED WITHIN MODEL")
                || stdout.contains("NO ATTACK FOUND WITHIN MODEL"),
            "expected honest horizon status on {f3_underbaked}:\n{stdout}"
        );
        assert!(
            !stdout.contains("ATTACK FOUND & RE-EXECUTED"),
            "unexpected re-executed attack on {f3_underbaked}:\n{stdout}"
        );
    }
}

#[test]
fn tandem_cook_latex_bib_drift_check_and_direct_eval() {
    let tmp_dir = std::env::temp_dir().join(format!("proofoven_tandem_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    let tmp_str = tmp_dir.to_string_lossy().to_string();

    let cook = run_oven(&[
        "cook",
        "benchmarks/psi/psi_ca.oven",
        "--to",
        "latex",
        "--bib",
        "--out",
        &tmp_str,
        "--format",
        "plain",
    ]);
    assert!(cook.status.success(), "cook failed: {}", String::from_utf8_lossy(&cook.stderr));
    assert!(tmp_dir.join("psi_ca.tex").exists());
    assert!(tmp_dir.join("psi_ca.tikz.tex").exists());
    assert!(tmp_dir.join("oven_refs.bib").exists());

    let check = run_oven(&[
        "cook",
        "benchmarks/psi/psi_ca.oven",
        "--to",
        "latex",
        "--check",
        "--out",
        &tmp_str,
        "--format",
        "plain",
    ]);
    assert!(check.status.success(), "cook --check failed: {}", String::from_utf8_lossy(&check.stderr));
    let _ = std::fs::remove_dir_all(&tmp_dir);

    // Direct eval on Caesar, Vigenere, CRT, and P256
    let e1 = run_oven(&[
        "eval",
        "tests/phase01/algorithms/caesar.oven",
        r#"Alpha26.decode(caesar_enc(Alpha26("HELLO"), 3))"#,
        "--format",
        "plain",
    ]);
    assert!(e1.status.success());
    assert!(String::from_utf8_lossy(&e1.stdout).contains("KHOOR"));

    let e2 = run_oven(&["eval", "crt([(2, 3), (3, 5), (2, 7)])", "--format", "plain"]);
    assert!(e2.status.success());
    assert!(String::from_utf8_lossy(&e2.stdout).contains("23"));

    let e3 = run_oven(&[
        "eval",
        "P256.is_on_curve(7 * P256.generator())",
        "--format",
        "plain",
    ]);
    assert!(e3.status.success());
    assert!(String::from_utf8_lossy(&e3.stdout).contains("true"));
}

#[test]
fn tandem_cross_tool_benchmark_oven_workloads_roast_and_bake() {
    for rel in [
        "benchmarks/phase01_cross_tool/proofoven/w1_classics.oven",
        "benchmarks/phase01_cross_tool/proofoven/w2_aes128_scratch.oven",
        "benchmarks/phase01_cross_tool/proofoven/w3_math_ec_shamir.oven",
        "benchmarks/phase01_cross_tool/proofoven/w4_protocols.oven",
        "benchmarks/phase01_cross_tool/proofoven/w5_stdlib_batch.oven",
    ] {
        let out = run_oven(&["roast", rel, "--format", "plain"]);
        assert!(
            out.status.success(),
            "oven roast failed on {rel}:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let bake_w4 = run_oven(&[
        "bake",
        "benchmarks/phase01_cross_tool/proofoven/w4_protocols.oven",
        "--format",
        "plain",
    ]);
    let bake_w4_out = String::from_utf8_lossy(&bake_w4.stdout);
    // R2-UX-02: w4_protocols.oven declares `protocol PSI_CA` with threat:/assuming headers
    // and 0 theorems, so `oven bake` must honestly report UNDERBAKED (exit 3), never PROOFED.
    assert_eq!(
        bake_w4.status.code(),
        Some(3),
        "expected W4 0-theorem protocol to be UNDERBAKED (exit 3):\n{bake_w4_out}"
    );
    assert!(
        bake_w4_out.contains("UNDERBAKED"),
        "expected UNDERBAKED in W4 bake output:\n{bake_w4_out}"
    );
    assert!(
        !bake_w4_out.contains("◌ PROOFED"),
        "did not expect PROOFED badge in W4 bake output:\n{bake_w4_out}"
    );
}
