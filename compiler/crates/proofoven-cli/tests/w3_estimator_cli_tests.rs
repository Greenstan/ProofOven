//! Wave W3 CLI estimator tests covering:
//! - exact scheme allowlist & strict RSA bit parsing (`AUD-EST-06`, `AUD-EST-08`),
//! - classical family curve tables, quantum Shor exit code parity, and metric-sensitive curves
//!   (`R5-EST-02`, `R5-EST-03`),
//! - checked `--synthesize-params` failure on unreachable targets (`DEEP-LAT-14`).

use std::process::{Command, Output};

fn run_oven(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_oven"))
        .args(args)
        .output()
        .expect("failed to run oven")
}

fn write_fixture(name: &str, src: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "oven_w3_estimator_cli_{}_{}",
        std::process::id(),
        name.replace('.', "_")
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(name);
    std::fs::write(&path, src).unwrap();
    path
}

#[test]
fn estimate_scheme_rejects_unknown_and_malformed_names() {
    let rejected = [
        "aes-foo",
        "aes-fake-cipher",
        "sha-0",
        "present-80",
        "sha224",
        "rsa-inf",
        "rsa-nan",
        "rsa--1024",
    ];
    for scheme in rejected {
        let plain = run_oven(&["estimate", "--scheme", scheme, "--format", "plain"]);
        assert_eq!(
            plain.status.code(),
            Some(1),
            "scheme `{scheme}` must be rejected with exit 1; stdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&plain.stdout),
            String::from_utf8_lossy(&plain.stderr)
        );
        let combined = format!(
            "{}{}",
            String::from_utf8_lossy(&plain.stdout),
            String::from_utf8_lossy(&plain.stderr)
        );
        assert!(
            !combined.contains("MEETS TARGET"),
            "rejected scheme `{scheme}` must never claim MEETS TARGET:\n{combined}"
        );

        let json = run_oven(&["estimate", "--scheme", scheme, "--format", "json"]);
        assert_eq!(
            json.status.code(),
            Some(1),
            "scheme `{scheme}` JSON mode must exit 1"
        );
    }
}

#[test]
fn estimate_scheme_accepts_known_symmetric_rsa_curve_and_pqc_schemes() {
    for scheme in [
        "aes-128",
        "aes-192",
        "aes-256",
        "sha-256",
        "sha-512",
        "rsa-2048",
        "p256",
        "p384",
        "p521",
        "ristretto255",
        "ml-kem-768",
    ] {
        let out = run_oven(&["estimate", "--scheme", scheme, "--format", "json"]);
        assert!(
            matches!(out.status.code(), Some(0) | Some(4)),
            "known scheme `{scheme}` must be accepted (exit 0 or 4); got {:?}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        );
        let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
            panic!(
                "invalid JSON for `{scheme}`: {e}\nstdout:\n{}",
                String::from_utf8_lossy(&out.stdout)
            )
        });
        assert_eq!(
            v["ok"].as_bool(),
            Some(out.status.code() == Some(0)),
            "JSON `ok` must match exit code for `{scheme}`"
        );
        assert!(
            v["estimate"]["classical_bits"].as_f64().unwrap_or(0.0) > 0.0,
            "expected positive classical bits for `{scheme}`: {v}"
        );
    }
}

#[test]
fn estimate_scheme_rejects_non_symmetric_catalog_primitives() {
    // Under RT-W14-34, broken catalog primitives (`caesar`, `crc32`) score 0.0 b / Broken (exit 4)
    // rather than falling back to a symmetric estimate, while unmodeled non-symmetric primitives
    // (`shamir`, `elgamal`) are rejected with exit 1.
    for scheme in ["caesar", "crc32"] {
        let out = run_oven(&["estimate", "--scheme", scheme, "--format", "json"]);
        assert_eq!(
            out.status.code(),
            Some(4),
            "broken catalog primitive `{scheme}` must score 0.0 b Broken (exit 4):\n{}",
            String::from_utf8_lossy(&out.stdout)
        );
        let v: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
        assert_eq!(v["ok"], false, "{scheme}: {v}");
        assert_eq!(v["family"], "Broken", "{scheme}: {v}");
        assert_eq!(v["estimate"]["classical_bits"].as_f64(), Some(0.0), "{scheme}: {v}");
    }
    for scheme in ["shamir", "elgamal"] {
        let out = run_oven(&["estimate", "--scheme", scheme, "--format", "json"]);
        assert_eq!(
            out.status.code(),
            Some(1),
            "non-symmetric catalog primitive `{scheme}` must not fall back to symmetric estimate:\n{}",
            String::from_utf8_lossy(&out.stdout)
        );
    }
}

#[test]
fn estimate_family_classical_families_render_non_empty_rows() {
    for (family, min_rows) in [("rsa", 5usize), ("ddh", 9), ("symmetric", 9)] {
        let plain = run_oven(&["estimate", "--family", family, "--format", "plain"]);
        assert!(
            matches!(plain.status.code(), Some(0) | Some(4)),
            "family `{family}` should succeed or report weak; got {:?}\nstderr:\n{}",
            plain.status.code(),
            String::from_utf8_lossy(&plain.stderr)
        );
        let text = String::from_utf8_lossy(&plain.stdout);
        let row_count = text
            .lines()
            .filter(|line| line.contains("✓ OK") || line.contains("⚠ BELOW"))
            .count();
        assert!(
            row_count >= min_rows,
            "expected at least {min_rows} table rows for family `{family}`, got {row_count}:\n{text}"
        );

        let json = run_oven(&["estimate", "--family", family, "--format", "json"]);
        let v: serde_json::Value = serde_json::from_slice(&json.stdout).expect("valid JSON");
        let pts = v["points"].as_array().expect("points array");
        assert!(
            pts.len() >= min_rows,
            "expected at least {min_rows} JSON points for family `{family}`, got {}",
            pts.len()
        );
        assert_eq!(v["ok"].as_bool(), Some(json.status.code() == Some(0)));
        assert_eq!(
            v["exit_code"].as_i64(),
            json.status.code().map(i64::from)
        );
    }
}

#[test]
fn estimate_family_rsa_quantum_exits_four_with_json_and_sarif_parity() {
    let json = run_oven(&[
        "estimate",
        "--family",
        "rsa",
        "--quantum",
        "--format",
        "json",
    ]);
    assert_eq!(json.status.code(), Some(4));
    let v: serde_json::Value = serde_json::from_slice(&json.stdout).expect("valid JSON");
    assert_eq!(v["ok"], false);
    assert_eq!(v["exit_code"], 4);
    let pts = v["points"].as_array().expect("points array");
    assert!(!pts.is_empty());
    assert!(pts.iter().all(|pt| pt[1].as_f64() == Some(0.0)));

    let sarif = run_oven(&[
        "estimate",
        "--family",
        "rsa",
        "--quantum",
        "--format",
        "sarif",
    ]);
    assert_eq!(sarif.status.code(), Some(4));
    let sv: serde_json::Value = serde_json::from_slice(&sarif.stdout).expect("valid SARIF");
    let results = sv["runs"][0]["results"].as_array().expect("SARIF results");
    assert!(
        results
            .iter()
            .any(|r| r["ruleId"].as_str() == Some("E_COMPLEX_BELOW_TARGET")),
        "expected E_COMPLEX_BELOW_TARGET in SARIF:\n{sv}"
    );
}

#[test]
fn estimate_family_ml_kem_metric_changes_curve() {
    let br = run_oven(&[
        "estimate",
        "--family",
        "ml-kem",
        "--metric",
        "br-fixed",
        "--format",
        "json",
    ]);
    let mw = run_oven(&[
        "estimate",
        "--family",
        "ml-kem",
        "--metric",
        "mw-workfactor",
        "--format",
        "json",
    ]);
    assert_eq!(br.status.code(), Some(0));
    assert_eq!(mw.status.code(), Some(0));
    let br_v: serde_json::Value = serde_json::from_slice(&br.stdout).expect("valid BR JSON");
    let mw_v: serde_json::Value = serde_json::from_slice(&mw.stdout).expect("valid MW JSON");
    assert_ne!(
        br_v["points"], mw_v["points"],
        "mw-workfactor curve must differ from br-fixed curve for ml-kem"
    );
}

#[test]
fn synthesize_params_unreachable_target_exits_one_without_ml_kem_1024_fallback() {
    let file_src =
        include_str!("../../proofoven-prover/tests/fixtures/wave5_estimator/my_aes128.oven");
    let path = write_fixture("unreachable_synth.oven", file_src);
    let p = path.to_str().unwrap();

    let cases: [(&str, Vec<&str>); 3] = [
        (
            "family",
            vec![
                "estimate",
                "--family",
                "ml-kem",
                "--synthesize-params",
                "--target-bits",
                "4096",
                "--format",
                "json",
            ],
        ),
        (
            "scheme",
            vec![
                "estimate",
                "--scheme",
                "ml-kem-768",
                "--synthesize-params",
                "--target-bits",
                "4096",
                "--format",
                "json",
            ],
        ),
        (
            "file",
            vec![
                "estimate",
                p,
                "--synthesize-params",
                "--target-bits",
                "4096",
                "--format",
                "json",
            ],
        ),
    ];

    for (mode, args) in cases {
        let out = run_oven(&args);
        assert_eq!(
            out.status.code(),
            Some(1),
            "`--synthesize-params --target-bits 4096` in {mode} mode must exit 1; stdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let combined = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            !combined.contains("ML-KEM-1024"),
            "unreachable target in {mode} mode must not recommend ML-KEM-1024:\n{combined}"
        );
        assert!(
            combined.contains("unreachable"),
            "expected clear unreachable error in {mode} mode:\n{combined}"
        );
    }
}

#[test]
fn m5_and_low6_cli_rejects_negative_target_substring_family_and_huge_rsa() {
    let neg_out = run_oven(&[
        "estimate",
        "--scheme",
        "aes-128",
        "--target-bits",
        "-10",
        "--format",
        "json",
    ]);
    assert!(
        matches!(neg_out.status.code(), Some(1 | 2)),
        "negative --target-bits must exit non-zero (1 or 2), got {:?}",
        neg_out.status.code()
    );

    for bad_fam in ["foo-rsa-bar", "foo-ddh-bar", "symmetric-evil"] {
        let out = run_oven(&["estimate", "--family", bad_fam, "--format", "json"]);
        assert_eq!(
            out.status.code(),
            Some(1),
            "substring family `{bad_fam}` must be rejected with exit 1:\n{}",
            String::from_utf8_lossy(&out.stdout)
        );
    }

    let huge_rsa = run_oven(&[
        "estimate",
        "--scheme",
        "rsa-1000000000000000000",
        "--target-bits",
        "128",
        "--format",
        "json",
    ]);
    assert_eq!(
        huge_rsa.status.code(),
        Some(1),
        "unphysical rsa-1e18 modulus must be rejected with exit 1"
    );
}

#[test]
fn rt_w14_34_broken_primitives_score_zero_and_neg_zero_target_rejected() {
    for broken in ["des", "md5", "sha1", "rc4", "aes-ecb"] {
        let out = run_oven(&[
            "estimate",
            "--scheme",
            broken,
            "--target-bits",
            "40",
            "--format",
            "json",
        ]);
        assert_eq!(
            out.status.code(),
            Some(4),
            "broken scheme `{broken}` must fail --target-bits 40 with exit 4; stdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let v: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid JSON");
        assert_eq!(v["ok"], false, "{broken}: {v}");
        assert_eq!(v["estimate"]["classical_bits"].as_f64(), Some(0.0), "{broken}: {v}");
        assert_eq!(v["estimate"]["meets_target"], false, "{broken}: {v}");
    }

    for scheme in ["des", "aes-128"] {
        let out = run_oven(&[
            "estimate",
            "--scheme",
            scheme,
            "--target-bits=-0.0",
            "--format",
            "json",
        ]);
        assert_eq!(
            out.status.code(),
            Some(1),
            "--target-bits=-0.0 on `{scheme}` must exit 1; stdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
}
