#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn oven_bin() -> &'static str {
    env!("CARGO_BIN_EXE_oven")
}

fn temp_dir(prefix: &str) -> PathBuf {
    let n = COUNTER.fetch_add(1, Ordering::SeqCst);
    let dir = std::env::temp_dir().join(format!(
        "proofoven_phase3a_{prefix}_{}_{}",
        std::process::id(),
        n
    ));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn cli_diff_reports_semantic_crypto_deltas() {
    let dir = temp_dir("diff");
    let v1 = dir.join("v1.oven");
    let v2 = dir.join("v2.oven");

    fs::write(
        &v1,
        r#"level L1
const ROUNDS = 4

fn helper_old(x):
  return x + 1

protocol Handshake(lambda)
  requires Schnorr
  assuming DDH
  threat semi-honest
:
  round 1:
    Alice: m = 1
    Alice -> Bob: m
"#,
    )
    .unwrap();

    fs::write(
        &v2,
        r#"level L2
const ROUNDS = 8

fn helper_new(x):
  return x + 2

protocol Handshake(lambda)
  requires Schnorr, ElGamal
  assuming DDH, ML_KEM
  threat malicious
  oracles H: ROM("hs")
:
  round 1:
    Alice: m = 1
    Alice -> Bob: m
  round 2:
    Bob: ack = 2
    Bob -> Alice: ack
"#,
    )
    .unwrap();

    let out_json = Command::new(oven_bin())
        .args(["diff", "--format", "json"])
        .arg(&v1)
        .arg(&v2)
        .output()
        .expect("run oven diff json");
    assert!(
        out_json.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_json.stderr)
    );
    let val: serde_json::Value =
        serde_json::from_slice(&out_json.stdout).expect("valid diff json");
    assert_eq!(val["ok"], true);
    assert_eq!(val["has_changes"], true);
    assert_eq!(val["level"]["v1"], "L1");
    assert_eq!(val["level"]["v2"], "L2");
    assert_eq!(val["level"]["changed"], true);

    let added = val["declarations"]["added"].as_array().unwrap();
    let removed = val["declarations"]["removed"].as_array().unwrap();
    assert!(added.iter().any(|d| d["name"] == "helper_new"));
    assert!(removed.iter().any(|d| d["name"] == "helper_old"));

    let pdiffs = val["protocol_diffs"].as_array().unwrap();
    assert_eq!(pdiffs.len(), 1);
    assert_eq!(pdiffs[0]["name"], "Handshake");
    assert_eq!(pdiffs[0]["threat_v1"], "semi-honest");
    assert_eq!(pdiffs[0]["threat_v2"], "malicious");
    assert!(pdiffs[0]["oracles_added"]
        .as_array()
        .unwrap()
        .iter()
        .any(|x| x == "H"));
    assert!(pdiffs[0]["assuming_added"]
        .as_array()
        .unwrap()
        .iter()
        .any(|x| x == "ML_KEM"));
    assert!(pdiffs[0]["requires_added"]
        .as_array()
        .unwrap()
        .iter()
        .any(|x| x == "ElGamal"));

    // Plain output sanity check
    let out_plain = Command::new(oven_bin())
        .args(["diff", "--format", "plain"])
        .arg(&v1)
        .arg(&v2)
        .output()
        .expect("run oven diff plain");
    assert!(out_plain.status.success());
    let plain = String::from_utf8_lossy(&out_plain.stdout);
    assert!(plain.contains("L1 -> L2"));
    assert!(plain.contains("Handshake"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_estimate_pqc_synthesize_and_braille_plot() {
    let out_json = Command::new(oven_bin())
        .args([
            "estimate",
            "--scheme",
            "ml-kem-768",
            "--synthesize-params",
            "--plot",
            "--format",
            "json",
        ])
        .output()
        .expect("run oven estimate ml-kem-768");
    assert!(
        out_json.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_json.stderr)
    );
    let val: serde_json::Value =
        serde_json::from_slice(&out_json.stdout).expect("valid estimate json");
    assert_eq!(val["ok"], true);
    assert!(val["estimate"]["classical_bits"].as_f64().unwrap() >= 128.0);
    assert!(val["synthesized_params"]["suggested_params"]
        .as_str()
        .is_some());
    let plot_str = val["plot"].as_str().expect("braille plot present");
    assert!(
        plot_str.chars().any(|c| ('\u{2800}'..='\u{28FF}').contains(&c)),
        "expected Unicode Braille characters in plot:\n{plot_str}"
    );

    // Classical fallback check (p256)
    let out_p256 = Command::new(oven_bin())
        .args(["estimate", "--scheme", "p256", "--format", "json"])
        .output()
        .expect("run oven estimate p256");
    assert!(out_p256.status.success());
    let p256_val: serde_json::Value = serde_json::from_slice(&out_p256.stdout).unwrap();
    assert_eq!(p256_val["ok"], true);
    assert!(p256_val["estimate"]["classical_bits"].as_f64().unwrap() >= 120.0);
}

#[test]
fn cli_attack_sym_certify_lrat_and_nt_audit() {
    let out_sym = Command::new(oven_bin())
        .args([
            "attack",
            "--pillar",
            "sym",
            "--certify-lrat",
            "--format",
            "json",
        ])
        .output()
        .expect("run oven attack --pillar sym --certify-lrat");
    assert!(
        out_sym.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_sym.stderr)
    );
    let val: serde_json::Value =
        serde_json::from_slice(&out_sym.stdout).expect("valid attack json");
    assert_eq!(val["ok"], true);
    assert_eq!(val["symmetric"]["sbox"]["name"], "AES");
    assert_eq!(val["symmetric"]["sbox"]["max_ddt"], 4);
    assert_eq!(val["symmetric"]["lrat_cert"]["min_active_sboxes"], 25);
    assert!(val["symmetric"]["heatmap"]
        .as_str()
        .unwrap()
        .contains("R01 |"));

    let out_nt = Command::new(oven_bin())
        .args(["attack", "--pillar", "nt", "--format", "json"])
        .output()
        .expect("run oven attack --pillar nt");
    assert!(out_nt.status.success());
    let nt_val: serde_json::Value = serde_json::from_slice(&out_nt.stdout).unwrap();
    assert_eq!(nt_val["number_theory"]["wiener_detector_active"], true);
    assert_eq!(nt_val["number_theory"]["hastad_detector_active"], true);
    assert_eq!(nt_val["number_theory"]["bsgs_detector_active"], true);
}

#[test]
fn cli_cook_latex_bib_writes_companion_bibtex_and_covers_primitives() {
    let dir = temp_dir("cook_bib");
    let src = dir.join("pqc_suite.oven");
    let out_dir = dir.join("latex_out");

    let oven_code = r#"level L2
// Primitives: AES ML-KEM ML-DSA SHA3 ChaCha20 Schnorr ElGamal Shamir Bulletproofs PSI_CA Ristretto255 P256 BLS12_381
assumption Bulletproofs:
  game Real:
    return 0
  game Ideal:
    return 0

protocol HybridKem(lambda)
  requires Schnorr, ElGamal, Shamir, Bulletproofs
  assuming DDH, ML_KEM, ML_DSA
:
  round 1:
    Alice: k = 1
    Alice -> Bob: k
"#;
    fs::write(&src, oven_code).unwrap();

    // Direct library check for proofoven_latex::generate_bibtex
    let ast = proofoven_syntax::parse(oven_code).expect("parse sample");
    let bib_direct = proofoven_latex::generate_bibtex(&ast);
    for key in [
        "nist2001fips197",
        "nist2024fips203",
        "nist2024fips204",
        "nist2015fips202",
        "nir2018rfc8439",
        "schnorr1991efficient",
        "elgamal1985public",
        "shamir1979share",
        "bunz2018bulletproofs",
        "psi_ca_protocol",
        "devalence2023ristretto255",
        "nist2023sp800186",
        "barreto2002constructing",
    ] {
        assert!(
            bib_direct.contains(key),
            "missing BibTeX key `{key}` in:\n{bib_direct}"
        );
    }

    // CLI check: `oven cook --to latex --bib --out <dir> --format json`
    let out = Command::new(oven_bin())
        .args(["cook", "--to", "latex", "--bib", "--format", "json", "--out"])
        .arg(&out_dir)
        .arg(&src)
        .output()
        .expect("run oven cook --to latex --bib");
    assert!(
        out.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let val: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid cook json");
    assert_eq!(val["ok"], true);
    let bib_path = val["bib_path"].as_str().expect("bib_path in JSON receipt");
    assert!(bib_path.ends_with("oven_refs.bib"));
    let written_bib = fs::read_to_string(bib_path).expect("read oven_refs.bib");
    assert!(written_bib.contains("@misc{nist2024fips204"));
    assert!(written_bib.contains("@inproceedings{bunz2018bulletproofs"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_roast_seed_os_uses_os_entropy() {
    let dir = temp_dir("seed_os");
    let src = dir.join("rng.oven");
    fs::write(
        &src,
        r#"
level L0;
let r <-$ Bits(64);
print(r);
"#,
    )
    .unwrap();

    let out1 = Command::new(oven_bin())
        .args(["roast", "--seed", "os", "--format", "json"])
        .arg(&src)
        .output()
        .expect("run oven roast --seed os (1)");
    assert!(
        out1.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out1.stderr)
    );
    let v1: serde_json::Value = serde_json::from_slice(&out1.stdout).unwrap();
    assert_eq!(v1["ok"], true);
    assert_eq!(v1["seed_source"], "os");

    let out2 = Command::new(oven_bin())
        .args(["roast", "--seed", "random", "--format", "json"])
        .arg(&src)
        .output()
        .expect("run oven roast --seed random (2)");
    assert!(out2.status.success());
    let v2: serde_json::Value = serde_json::from_slice(&out2.stdout).unwrap();
    assert_eq!(v2["ok"], true);
    assert_eq!(v2["seed_source"], "os");
    assert_ne!(v1["seed"], v2["seed"], "two OS-entropy runs should differ");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli_trace_break_on_round_filters_and_reports_hits() {
    let dir = temp_dir("trace_bp");
    let src = dir.join("proto_trace.oven");
    fs::write(
        &src,
        r#"level L0

protocol PingPong(n):
  round 1:
    Alice: m = n + 1
    Alice -> Bob: m
  round 2:
    Bob: ack = m + 1
    Bob -> Alice: ack
    Alice: output ack

res = PingPong(n = 41)(Alice.x = 1)
"#,
    )
    .unwrap();

    let out_json = Command::new(oven_bin())
        .args(["trace", "--break-on", "round:1", "--format", "json"])
        .arg(&src)
        .output()
        .expect("run oven trace --break-on round:1");
    assert!(
        out_json.status.success(),
        "stderr: {}",
        String::from_utf8_lossy(&out_json.stderr)
    );
    let val: serde_json::Value =
        serde_json::from_slice(&out_json.stdout).expect("valid trace json");
    assert_eq!(val["ok"], true);
    assert_eq!(val["break_on"], "round:1");
    let hits = val["breakpoint_hits"]
        .as_array()
        .expect("breakpoint_hits array");
    assert!(!hits.is_empty(), "expected at least 1 round:1 hit: {val}");
    assert!(hits.iter().all(|ev| ev["round"] == 1));

    // Plain output sanity check
    let out_plain = Command::new(oven_bin())
        .args(["trace", "--break-on", "round:1", "--format", "plain"])
        .arg(&src)
        .output()
        .expect("run oven trace --break-on round:1 plain");
    assert!(out_plain.status.success());
    let plain = String::from_utf8_lossy(&out_plain.stdout);
    assert!(plain.contains("Breakpoint Hits"));

    let _ = fs::remove_dir_all(&dir);
}
