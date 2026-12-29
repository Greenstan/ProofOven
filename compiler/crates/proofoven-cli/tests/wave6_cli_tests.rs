#![forbid(unsafe_code)]

//! Wave 6 / Phase 11 Step 6 CLI e2e tests: `--show-derived`, Tier C fixtures,
//! and static E_NOT_INVERTIBLE diagnostics.

use serde_json::Value;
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

fn fixture(rel: &str) -> String {
    repo_root()
        .join("tests/phase11_wave6")
        .join(rel)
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

fn parse_json(out: &Output) -> Value {
    let stdout = String::from_utf8_lossy(&out.stdout);
    serde_json::from_str(&stdout).unwrap_or_else(|e| {
        panic!(
            "expected JSON ({e})\nstatus={:?}\nstdout:\n{stdout}\nstderr:\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        )
    })
}

#[test]
fn positive_wave6_fixtures_pass_oven_test() {
    for rel in [
        "prereqs/evl09_divmod.oven",
        "prereqs/evl10_slicing.oven",
        "prereqs/evl15_shifts.oven",
        "prereqs/evl16_lazy_ranges.oven",
        "prereqs/std10_helpers.oven",
        "prereqs/std11_gf.oven",
        "prereqs/g08_reversed.oven",
        "inverses/caesar_tierc.oven",
        "inverses/vigenere_tierc.oven",
        "inverses/affine_tierc.oven",
        "inverses/feistel_tierc.oven",
        "inverses/shift_rows_mixcols.oven",
        "inverses/toy_spn_tierc.oven",
        "inverses/aes128_tierc.oven",
        "inverses/caesar_scheme_alias.oven",
        "golden/show_derived.oven",
    ] {
        let file = fixture(rel);
        let out = run_oven(&["test", &file, "--format", "json"]);
        assert_eq!(
            out.status.code(),
            Some(0),
            "{rel}: oven test failed\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let j = parse_json(&out);
        assert_eq!(j["ok"], true, "{rel}: {j}");
        assert_eq!(j["failed"], 0, "{rel}: {j}");
    }
}

#[test]
fn negative_wave6_fixtures_report_static_not_invertible_with_span() {
    for (rel, needle) in [
        ("inverses/negative_plain_int.oven", "Z(n)"),
        ("inverses/negative_hash.oven", "SHA256"),
    ] {
        let file = fixture(rel);
        let out = run_oven(&["check", &file, "--format", "json"]);
        assert_ne!(out.status.code(), Some(0), "{rel} must fail check");
        let j = parse_json(&out);
        let diags = j["diagnostics"].as_array().expect("diagnostics");
        let d = diags
            .iter()
            .find(|d| d["code"] == "E_NOT_INVERTIBLE")
            .unwrap_or_else(|| panic!("{rel}: expected E_NOT_INVERTIBLE, got {diags:?}"));
        let msg = d["message"].as_str().unwrap_or("");
        assert!(msg.contains("line"), "{rel}: span missing in message: {msg}");
        assert!(msg.contains(needle), "{rel}: expected `{needle}` in: {msg}");
    }
}

#[test]
fn show_derived_golden_json_and_text() {
    let file = fixture("golden/show_derived.oven");
    let out = run_oven(&["compile", &file, "--show-derived", "--format", "json"]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "compile failed:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let j = parse_json(&out);
    let derived = j["derived"].as_array().expect("derived array");
    let item = derived
        .iter()
        .find(|d| d["target"] == "caesar_enc")
        .unwrap_or_else(|| panic!("missing caesar_enc derived source: {derived:?}"));
    let expected = "fn caesar_enc_inv(pt: Z_26[*], k: Z_26) -> Z_26[*]:\n  pt = [ shift_add^-1(c, k) | c in pt ]\n  return pt\n";
    assert_eq!(item["wrt"], "pt");
    assert_eq!(item["source"], expected);

    let text_out = run_oven(&["compile", &file, "--show-derived"]);
    assert_eq!(text_out.status.code(), Some(0));
    let text = String::from_utf8_lossy(&text_out.stdout);
    assert!(text.contains("Derived Inverses (Tier C)"), "{text}");
    assert!(text.contains("fn caesar_enc_inv"), "{text}");
    assert!(text.contains("shift_add^-1(c, k)"), "{text}");
}

#[test]
fn show_derived_scheme_alias_prints_decrypt_source() {
    let file = fixture("inverses/caesar_scheme_alias.oven");
    let out = run_oven(&["compile", &file, "--show-derived", "--format", "json"]);
    assert_eq!(out.status.code(), Some(0));
    let j = parse_json(&out);
    let derived = j["derived"].as_array().expect("derived array");
    let item = derived
        .iter()
        .find(|d| d["target"] == "Caesar.decrypt")
        .unwrap_or_else(|| panic!("missing derived decrypt alias: {derived:?}"));
    let src = item["source"].as_str().unwrap();
    assert!(src.starts_with("fn decrypt("), "{src}");
    assert!(src.contains("c - k"), "{src}");
}
