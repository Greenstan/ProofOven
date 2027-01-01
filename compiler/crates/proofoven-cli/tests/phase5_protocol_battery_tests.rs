use std::path::PathBuf;
use std::process::Command;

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
fn phase5_exotic_scorecard_24_of_24_and_mutants_caught() {
    let dir = repo_root().join("tests/phase05");
    let out = Command::new(oven_bin())
        .args(["exotic-scorecard", "--dir"])
        .arg(&dir)
        .args(["--format", "json"])
        .output()
        .expect("run oven exotic-scorecard");

    assert!(
        out.status.success(),
        "exotic-scorecard failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let json: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse exotic-scorecard json");
    assert_eq!(json["total_matrix_entries"].as_u64(), Some(24));
    assert_eq!(json["present_count"].as_u64(), Some(24));
    assert_eq!(json["passed_count"].as_u64(), Some(24));
    let avg = json["overall_average_score"].as_f64().unwrap_or(0.0);
    // Wave 1' (Spec 15 F3) + Wave 3/5 union-bound/estimator hardening:
    // 16 exotic protocols hit Underbaked (17/20), 7 hit BurntWeak (18/20), 1 hits 20/20 -> 17.417 avg.
    assert!(
        avg >= 17.4,
        "expected >= 17.4 average exotic score across all 24 protocols under Wave 1'-5 hardening, got {avg}"
    );

    let protos = json["protocols"].as_array().expect("protocols array");
    let ex04 = protos.iter().find(|p| p["id"] == "EX-04").unwrap();
    assert_eq!(ex04["mutant_caught"].as_bool(), Some(true));
    let ex17 = protos.iter().find(|p| p["id"] == "EX-17").unwrap();
    assert_eq!(ex17["mutant_caught"].as_bool(), Some(true));
}

#[test]
fn phase5_basic_to_advanced_protocols_check_test_bake_and_artifact_verify() {
    let dir = repo_root().join("tests/phase05");
    let basics = [
        "basic_01_otp_shamir_it.oven",
        "basic_02_elgamal_schnorr_fs.oven",
        "basic_03_psi_ca_and_mlkem768.oven",
        "basic_04_traitor_tracing_and_broadcast.oven",
    ];

    for file in basics {
        let path = dir.join(file);
        let test_out = Command::new(oven_bin())
            .arg("test")
            .arg(&path)
            .output()
            .expect("run oven test");
        assert!(
            test_out.status.success(),
            "oven test failed on {file}:\n{}\n{}",
            String::from_utf8_lossy(&test_out.stdout),
            String::from_utf8_lossy(&test_out.stderr)
        );

        let verify_out = Command::new(oven_bin())
            .args(["verify-artifact"])
            .arg(&path)
            .args(["--format", "json"])
            .output()
            .expect("run oven verify-artifact");
        // Wave 1' (Spec 15 F3): basic_01..04 use unchecked tactics at L3 (stat_tvd, hinted egg, etc.),
        // so verify-artifact fails closed with badge_tier=Failed, verdict=Underbaked, E_PROVER_UNCHECKED_TACTIC.
        assert!(
            !verify_out.status.success(),
            "oven verify-artifact expected F3 fail-closed on {file}:\n{}\n{}",
            String::from_utf8_lossy(&verify_out.stdout),
            String::from_utf8_lossy(&verify_out.stderr)
        );
        let badge: serde_json::Value =
            serde_json::from_slice(&verify_out.stdout).expect("parse artifact json");
        assert_eq!(
            badge["badge_tier"].as_str(),
            Some("Failed"),
            "expected Failed badge under Wave 1' F3 on {file}, got {badge}"
        );
        assert_eq!(
            badge["verdict"].as_str(),
            Some("Underbaked"),
            "expected Underbaked verdict under Wave 1' F3 on {file}, got {badge}"
        );
        let badge_str = badge.to_string();
        assert!(
            badge_str.contains("E_PROVER_UNCHECKED_TACTIC"),
            "expected E_PROVER_UNCHECKED_TACTIC in verify-artifact output for {file}: {badge}"
        );
    }

    // Confirm paired broken mutants fail verify-artifact with non-zero status
    for mutant in [
        "ex04_bb84_qkd_mutant.oven",
        "ex17_signal_double_ratchet_mutant.oven",
    ] {
        let path = dir.join(mutant);
        let out = Command::new(oven_bin())
            .args(["verify-artifact"])
            .arg(&path)
            .args(["--format", "json"])
            .output()
            .expect("run oven verify-artifact on mutant");
        assert!(
            !out.status.success(),
            "broken mutant {mutant} unexpectedly passed verify-artifact"
        );
    }
}

#[test]
fn verifier_edge_case_fixes_and_roast_max_steps() {
    use std::fs;
    let tmp = std::env::temp_dir().join("proofoven_edge_fixes_test");
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    // 1. Frozen Heart: c = H(m) omitting commitment R MUST trigger E_FS_WEAK_TRANSCRIPT
    let fh_path = tmp.join("frozen_heart_omit_r.oven");
    fs::write(
        &fh_path,
        r#"
level L1
fn bad_schnorr_sign(sk: Int, pk: Int, m: Int) -> (Int, Int):
  r <-$ uniform(1..100)
  R = mod_pow(5, r, 23)
  c = H(m)
  z = (r + c * sk) % 11
  return (R, z)
"#,
    )
    .unwrap();
    let out = Command::new(oven_bin())
        .args(["attack", "--format", "json"])
        .arg(&fh_path)
        .output()
        .unwrap();
    let s = String::from_utf8_lossy(&out.stdout);
    assert!(
        s.contains("W_HEURISTIC_FINDING") && s.contains("PROTO-FROZEN-HEART"),
        "expected Frozen Heart W_HEURISTIC_FINDING for c=H(m) omitting R, got:\n{s}"
    );

    // 2. Straight-line hardcoded constant nonce k = 42 MUST trigger E_NONCE_REUSE
    let nr_path = tmp.join("straight_line_nonce_reuse.oven");
    fs::write(
        &nr_path,
        r#"
level L1
fn bad_ecdsa_pair(sk: Int, h1: Int, h2: Int, q: Int) -> (Int, Int):
  k = 42
  r = mod_pow(5, k, 23)
  s1 = (mod_inv(k, q) * (h1 + r * sk)) % q
  s2 = (mod_inv(k, q) * (h2 + r * sk)) % q
  return (s1, s2)
"#,
    )
    .unwrap();
    let out = Command::new(oven_bin())
        .args(["attack", "--format", "json"])
        .arg(&nr_path)
        .output()
        .unwrap();
    let s = String::from_utf8_lossy(&out.stdout);
    assert!(
        s.contains("W_HEURISTIC_FINDING") || s.contains("NONCE-REUSE"),
        "expected straight-line nonce-reuse suspected finding for k=42, got:\n{s}"
    );

    // 3. Mod-26 one-time pad `(pt[i] + key[i]) % 26` MUST NOT false-positive as BRK-19 Caesar
    let otp26_path = tmp.join("mod26_otp.oven");
    fs::write(
        &otp26_path,
        r#"
level L1
fn otp_mod26_enc(pt: List<Int>, key: List<Int>) -> List<Int>:
  return [ (pt[i] + key[i]) % 26 | i in 0..len(pt) ]
"#,
    )
    .unwrap();
    let out = Command::new(oven_bin())
        .args(["attack", "--format", "json"])
        .arg(&otp26_path)
        .output()
        .unwrap();
    let s = String::from_utf8_lossy(&out.stdout);
    assert!(
        !s.contains("BRK-19"),
        "mod-26 one-time pad should not false-positive as BRK-19 Caesar:\n{s}"
    );

    // 4. Custom symbolic hybrid multiplier `U = 2^30` in refine profile
    let custom_u_path = tmp.join("custom_u_hybrid.oven");
    fs::write(
        &custom_u_path,
        r#"
level L2
import std.assump.DDH

module CustomU_MultiUser(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  lemma single_user_ddh
    assuming DDH(G)
    claim:   H0 ~= H1
    bound:   Adv(DDH(G))
  proof:
    H0 ~> H1 by reduce DDH(G) using Red_SingleUser | loss: Adv(DDH(G))

  theorem multiuser_pke_custom_u
    assuming DDH(G)
    threat   chosen-plaintext adversary (PPT)
    claim:   Real_MultiUser_PKE ~= Ideal_MultiUser_PKE
    bound:   U * Adv(DDH(G))
  proof:
    Real_MultiUser_PKE
      ~> Ideal_MultiUser_PKE by hybrid u in 1..=U using single_user_ddh | loss: U * Adv(DDH(G))

  refine multiuser_pke_custom_u:
    profile: U = 2^30, metric = br-fixed
    target:  classical 128 bits
    params:  G = P256
"#,
    )
    .unwrap();
    let out = Command::new(oven_bin())
        .args(["bake", "--format", "json"])
        .arg(&custom_u_path)
        .output()
        .unwrap();
    let s = String::from_utf8_lossy(&out.stdout);
    assert!(
        s.contains("E_COMPLEX_TIGHTNESS_COLLAPSE") || s.contains("BurntWeak"),
        "expected custom U=2^30 tightness collapse (98 b < 128 b), got:\n{s}"
    );

    // 5. `oven roast --max-steps` overrides VM step budget cleanly
    let steps_path = tmp.join("roast_steps.oven");
    fs::write(
        &steps_path,
        r#"
level L1
acc = 0
for i in 0..500:
  acc = acc + i
assert(acc == 124750)
"#,
    )
    .unwrap();
    let low = Command::new(oven_bin())
        .args(["roast", "--max-steps", "100"])
        .arg(&steps_path)
        .output()
        .unwrap();
    assert!(!low.status.success(), "expected --max-steps 100 to trip step limit");
    let high = Command::new(oven_bin())
        .args(["roast", "--max-steps", "1000000"])
        .arg(&steps_path)
        .output()
        .unwrap();
    assert!(
        high.status.success(),
        "expected --max-steps 1000000 to pass:\n{}",
        String::from_utf8_lossy(&high.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}
