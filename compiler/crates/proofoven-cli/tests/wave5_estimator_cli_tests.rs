//! Wave 5 CLI regression: conditional estimates are reported honestly as
//! `conditional on <list>`, never an unconditional `✓ MEETS TARGET`.

use std::process::{Command, Output};

fn run_oven(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_oven"))
        .args(args)
        .output()
        .expect("failed to run oven")
}

fn write_fixture(name: &str, src: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "oven_wave5_estimator_cli_{}_{}",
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
fn estimate_prints_conditional_on_instead_of_meets_target_for_user_primitive() {
    let src = include_str!("../../proofoven-prover/tests/fixtures/wave5_estimator/my_aes128.oven");
    let path = write_fixture("my_aes128.oven", src);
    let p = path.to_str().unwrap();

    let plain = run_oven(&["estimate", p, "--format", "plain"]);
    assert_eq!(plain.status.code(), Some(0));
    let text = String::from_utf8_lossy(&plain.stdout);
    assert!(
        text.contains("conditional on MyAES128"),
        "expected conditional wording:\n{text}"
    );
    assert!(
        !text.contains("✓ MEETS TARGET"),
        "conditional estimate must not claim unconditional ✓ MEETS TARGET:\n{text}"
    );

    let json = run_oven(&["estimate", p, "--format", "json"]);
    assert_eq!(json.status.code(), Some(0));
    let v: serde_json::Value = serde_json::from_slice(&json.stdout).expect("valid JSON");
    let cond = v["estimates"][0]["conditional_on"]
        .as_array()
        .expect("conditional_on array");
    assert!(cond.iter().any(|c| c.as_str().is_some_and(|s| s.contains("MyAES128"))));
}

#[test]
fn estimate_caps_aes128_with_bits16_key_at_16_classical_and_8_quantum() {
    let src = include_str!("../../proofoven-prover/tests/fixtures/wave5_estimator/aes128_bits16.oven");
    let path = write_fixture("aes128_bits16.oven", src);
    let p = path.to_str().unwrap();

    let json = run_oven(&["estimate", p, "--format", "json"]);
    assert_eq!(json.status.code(), Some(4), "must fail 128-bit target");
    let v: serde_json::Value = serde_json::from_slice(&json.stdout).expect("valid JSON");
    assert_eq!(v["estimates"][0]["overall_provable_bits"], 16.0);

    let qjson = run_oven(&["estimate", p, "--quantum", "--format", "json"]);
    assert_eq!(qjson.status.code(), Some(4));
    let qv: serde_json::Value = serde_json::from_slice(&qjson.stdout).expect("valid JSON");
    assert_eq!(qv["estimates"][0]["overall_provable_bits"], 8.0);
}
