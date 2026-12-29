#![forbid(unsafe_code)]

//! Wave 5 / Phase 11 Step 5 CLI e2e tests: function inverses tiers A+B, sbox
//! DCL-12/13, and STD-07 modulus-zero regressions.

use std::path::PathBuf;
use std::process::{Command, Output};

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("repo root must exist")
}

fn fixture(name: &str) -> String {
    repo_root()
        .join("tests/phase11_wave5/inverses")
        .join(name)
        .to_string_lossy()
        .into_owned()
}

fn run_oven(args: &[&str]) -> Output {
    Command::new(oven_bin())
        .current_dir(repo_root())
        .args(args)
        .output()
        .expect("failed to execute oven binary")
}

fn combined(out: &Output) -> String {
    format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

#[test]
fn inverse_fixtures_check_and_roast_cleanly() {
    for name in [
        "shift_inverse.oven",
        "inverse_pair.oven",
        "sbox_inverse.oven",
        "keyed_inverse.oven",
        "matrix_inverse.oven",
        "dcl12_sbox_table.oven",
    ] {
        let file = fixture(name);
        let check = run_oven(&["check", &file, "--format", "json"]);
        assert_eq!(
            check.status.code(),
            Some(0),
            "{name}: oven check failed\n{}",
            combined(&check)
        );
        let roast = run_oven(&["roast", &file]);
        assert_eq!(
            roast.status.code(),
            Some(0),
            "{name}: oven roast failed\n{}",
            combined(&roast)
        );
    }
}

#[test]
fn pke_and_unknown_inverse_targets_emit_static_errors() {
    let pke = fixture("pke_not_invertible.oven");
    let out = run_oven(&["check", &pke, "--format", "json"]);
    assert_ne!(out.status.code(), Some(0), "PKE inverse must fail check");
    let text = combined(&out);
    assert!(
        text.contains("E_NOT_INVERTIBLE") && text.contains("public-key encryption"),
        "expected E_NOT_INVERTIBLE PKE reason, got:\n{text}"
    );

    let unknown = fixture("unknown_inverse.oven");
    let out = run_oven(&["check", &unknown, "--format", "json"]);
    assert_ne!(out.status.code(), Some(0), "unknown target must fail check");
    let text = combined(&out);
    assert!(
        text.contains("E_INVERSE_NOT_FOUND"),
        "expected E_INVERSE_NOT_FOUND, got:\n{text}"
    );
}

#[test]
fn noninjective_inverse_burns_with_collision_at_runtime() {
    let file = fixture("noninjective_fail.oven");
    let out = run_oven(&["roast", &file]);
    assert_ne!(out.status.code(), Some(0), "non-injective inverse must fail");
    let text = combined(&out);
    assert!(
        text.contains("E_NOT_INVERTIBLE") && text.contains("not injective"),
        "expected collision E_NOT_INVERTIBLE, got:\n{text}"
    );
}

#[test]
fn dcl12_dcl13_and_std07_regressions_via_cli() {
    let badtbl = fixture("dcl12_badtbl.oven");
    let out = run_oven(&["roast", &badtbl]);
    assert_ne!(out.status.code(), Some(0));
    let text = combined(&out);
    assert!(
        text.contains("table entry 1") && text.contains("must be an integer"),
        "expected non-integer sbox table error, got:\n{text}"
    );

    let extra_params = fixture("invalid/dcl13_extra_params.oven");
    let out = run_oven(&["check", &extra_params, "--format", "json"]);
    assert_ne!(out.status.code(), Some(0));
    let text = combined(&out);
    assert!(
        text.contains("E_SYN_UNEXPECTED_TOKEN") || text.contains("exactly one parameter"),
        "expected sbox extra-parameter parse error, got:\n{text}"
    );

    let extra_args = fixture("dcl13_extra_args.oven");
    let out = run_oven(&["roast", &extra_args]);
    assert_ne!(out.status.code(), Some(0));
    let text = combined(&out);
    assert!(
        text.contains("expects exactly 1 argument"),
        "expected sbox call arity error, got:\n{text}"
    );

    let zero_mod = fixture("std07_zero_mod.oven");
    let out = run_oven(&["roast", &zero_mod]);
    assert_ne!(out.status.code(), Some(0));
    let text = combined(&out);
    assert!(
        text.contains("modulus must be positive"),
        "expected clean modulus-zero error, got:\n{text}"
    );
}
