#![forbid(unsafe_code)]

use num_bigint::BigInt;
use proofoven_cryptanalysis::smt_z3::{run_z3_smt2_with_binary, SmtOutcome};
use proofoven_cryptanalysis::symmetric_trails::{
    analyze_boomerang_bct, analyze_sbox, certify_aes_4round_active_sboxes,
    find_impossible_differential, search_division_property, search_rotational_xor_arx,
    BoomerangCipher, DivisionCipher, ImpossibleDiffCipher, RxArxCipher, PRESENT_SBOX,
};
use proofoven_cryptanalysis::zk_detectors::{
    verify_boolean_gadget_uniqueness, BooleanGadgetResult, ConcurrentRosDetector,
    UnderConstrainedCircuitDetector,
};
use proofoven_ir::{lower_and_check, TypedIr};
use proofoven_syntax::{parse, parse_expr, Expr, SourceFile};
use std::path::PathBuf;
use std::time::{Duration, Instant};

fn parse_and_lower(src: &str) -> (SourceFile, TypedIr) {
    let ast = parse(src).unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let compiled = lower_and_check(ast.clone());
    (ast, compiled.ir)
}

fn eq_expr(src: &str) -> Expr {
    parse_expr(src).unwrap_or_else(|e| panic!("parse_expr failed for `{src}`: {e:?}")).node
}

// ============================================================================
// 1. ZK Detectors: Tier-3 BV-LRAT Overflow, Primes, Name-Heuristics, Branches
// ============================================================================

#[test]
fn zk_tier3_bv_lrat_rejects_mod_65536_and_mod_13_overflow() {
    // DEEP-SLV-04: 17 * (3855 * (b0 * b0)) + 2 * (b0 * b0) + 3 == 65537 * b0^2 + 3 == 3 (mod 65537)
    // Under-constrained over F_65537 (both b0=0 and b0=1 give out=3),
    // yet unique mod 2^16 = 65536! Tier 3 MUST NOT issue UniqueLratCertified.
    let p65537 = BigInt::from(65_537u64);
    let eqs_wrap = vec![
        eq_expr("b0 * (b0 - 1) == 0"),
        eq_expr("17 * (3855 * (b0 * b0)) + 2 * (b0 * b0) + 3 == out"),
    ];
    let res_wrap = verify_boolean_gadget_uniqueness(
        &["out".to_string()],
        &["b0".to_string()],
        &eqs_wrap,
        &p65537,
    );
    assert!(
        !matches!(res_wrap, BooleanGadgetResult::UniqueLratCertified { .. }),
        "mod-65536 wrapping gadget must never receive UniqueLratCertified over F_65537, got: {res_wrap:?}"
    );

    // Classic FieldToBits mod 13: span 15 >= 13, so must not be certified unique.
    let p13 = BigInt::from(13u64);
    let eqs_bits4 = vec![
        eq_expr("b0 * (b0 - 1) == 0"),
        eq_expr("b1 * (b1 - 1) == 0"),
        eq_expr("b2 * (b2 - 1) == 0"),
        eq_expr("b3 * (b3 - 1) == 0"),
        eq_expr("b0 + 2 * b1 + 4 * b2 + 8 * b3 == x"),
    ];
    let res_bits4 = verify_boolean_gadget_uniqueness(
        &["x".to_string()],
        &["b0", "b1", "b2", "b3"]
            .into_iter()
            .map(String::from)
            .collect::<Vec<_>>(),
        &eqs_bits4,
        &p13,
    );
    assert_eq!(res_bits4, BooleanGadgetResult::NotApplicable);

    // Positive control: 3-bit decomposition mod 13 has span 7 < 13 => LRAT certified unique.
    let eqs_bits3 = vec![
        eq_expr("b0 * (b0 - 1) == 0"),
        eq_expr("b1 * (b1 - 1) == 0"),
        eq_expr("b2 * (b2 - 1) == 0"),
        eq_expr("b0 + 2 * b1 + 4 * b2 == x"),
    ];
    let res_bits3 = verify_boolean_gadget_uniqueness(
        &["x".to_string()],
        &["b0", "b1", "b2"]
            .into_iter()
            .map(String::from)
            .collect::<Vec<_>>(),
        &eqs_bits3,
        &p13,
    );
    assert!(
        matches!(
            res_bits3,
            BooleanGadgetResult::UniqueLratCertified { verified: true, .. }
        ),
        "3-bit decomposition over F_13 should certify unique, got: {res_bits3:?}"
    );

    // Signed difference `b0 - b1 == x` has span 2 < 65537 => finds concrete dual witnesses.
    let eqs_diff = vec![
        eq_expr("b0 * (b0 - 1) == 0"),
        eq_expr("b1 * (b1 - 1) == 0"),
        eq_expr("b0 - b1 == x"),
    ];
    let res_diff = verify_boolean_gadget_uniqueness(
        &["x".to_string()],
        &["b0".to_string(), "b1".to_string()],
        &eqs_diff,
        &p65537,
    );
    assert!(
        matches!(res_diff, BooleanGadgetResult::DualWitnessFound { .. }),
        "b0 - b1 == x must yield DualWitnessFound, got: {res_diff:?}"
    );
}

#[test]
fn zk_prime_handling_gf2_bn254_and_composite_rejection() {
    // GF(2) must be accepted (no false UNSAT on `2 * w == 0`).
    let gf2_src = r#"
zk_tx Gf2Circuit(x: Field)
  private: (w: Field)
  state:
    prime = 2
  require:
    2 * w == 0
    w == x
"#;
    let (ast, ir) = parse_and_lower(gf2_src);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings.iter().all(|f| f.severity != "error"),
        "valid GF(2) circuit must have 0 errors, got: {findings:?}"
    );

    // BN254 prime must be accepted (no false UNSAT on `65537 * w == x`).
    let bn254_src = r#"
zk_tx Bn254Circuit(x: Field)
  private: (w: Field)
  state:
    prime = 21888242871839275222246405745257275088548364400416034343698204186575808495617
  require:
    65537 * w == x
"#;
    let (ast, ir) = parse_and_lower(bn254_src);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings.iter().all(|f| f.severity != "error"),
        "valid BN254 circuit must have 0 errors, got: {findings:?}"
    );

    // Composite modulus must fail closed with E_ZK_INVALID_MODULUS (never panic or fall back to 65537).
    let comp_src = r#"
zk_tx CompMod(x: Field)
  private: (w: Field, z: Field)
  state:
    prime = 15
  require:
    3 * w * w == z
    3 * w * z == x
"#;
    let (ast, ir) = parse_and_lower(comp_src);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings.iter().any(|f| f.code == "E_ZK_INVALID_MODULUS"),
        "composite modulus must emit E_ZK_INVALID_MODULUS, got: {findings:?}"
    );
}

#[test]
fn zk_no_name_heuristic_bypasses_or_false_positives() {
    // 1. Renamed priv_* -> aux_* in @circuit fn must NOT hide unconstrained witnesses.
    let rename_priv = r#"
@circuit
fn check_val(pub_out: Field, aux_a: Field, aux_b: Field):
  assert(pub_out + 1 == aux_a)
"#;
    let (ast, ir) = parse_and_lower(rename_priv);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "E_ZK_UNCONSTRAINED_WITNESS" && f.witness_var == "aux_b"),
        "renaming priv_b -> aux_b must not bypass detection: {findings:?}"
    );
    assert!(findings
        .iter()
        .any(|f| f.code == "E_ZK_UNDERDETERMINED_SYSTEM"));

    // 2. Renamed amount -> qty must still emit W_ZK_MISSING_RANGE_CHECK.
    let rename_amt = r#"
zk_tx Transfer(total: Field)
  private: (qty: Field)
  require:
    total == qty + 1
"#;
    let (ast, ir) = parse_and_lower(rename_amt);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "W_ZK_MISSING_RANGE_CHECK" && f.witness_var == "qty"),
        "renaming amount -> qty must not silence range warning: {findings:?}"
    );

    // 3. Vacuous `w >= 0` must NOT silence E_ZK_QUADRATIC_MULTIROOT.
    let vacuous = r#"
zk_tx QuadVacuousRange(x: Field)
  private: (w: Field)
  require:
    w * w == x
    w >= 0
"#;
    let (ast, ir) = parse_and_lower(vacuous);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "E_ZK_QUADRATIC_MULTIROOT" && f.witness_var == "w"),
        "vacuous w >= 0 must not suppress quadratic multi-root error: {findings:?}"
    );

    // 4. Dummy user-defined `fn range_check -> true` must NOT silence errors.
    let dummy_range = r#"
fn range_check(v: Field) -> Bool:
  return true

zk_tx DummyRangeBypass(x: Field)
  private: (amount: Field)
  require:
    amount * amount == x
    range_check(amount)
"#;
    let (ast, ir) = parse_and_lower(dummy_range);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "E_ZK_QUADRATIC_MULTIROOT" && f.witness_var == "amount"),
        "dummy range_check must not suppress quadratic multi-root error: {findings:?}"
    );

    // 5. Real half-field root guard pins a unique square root (zero FP).
    let pinned = r#"
zk_tx QuadPinned(x: Field)
  private: (w: Field)
  require:
    w * w == x
    0 <= w
    w <= 32768
"#;
    let (ast, ir) = parse_and_lower(pinned);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        !findings.iter().any(|f| f.code == "E_ZK_QUADRATIC_MULTIROOT"),
        "real half-field guard must prevent false positive: {findings:?}"
    );

    // 6. Plain non-circuit `fn zk_helper_add` must NOT false-fire.
    let helper = r#"
fn zk_helper_add(a: Field, b: Field) -> Field:
  return a + b
"#;
    let (ast, ir) = parse_and_lower(helper);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings.is_empty(),
        "plain helper fn zk_* without @circuit must not emit findings: {findings:?}"
    );
}

#[test]
fn zk_tautology_public_only_and_if_else_branches() {
    // DEEP-SLV-12: `salt == salt` must not count as constraining `salt` or raising DOF.
    let taut = r#"
zk_tx TautologyBypass(digest: Field)
  private: (x: Field, salt: Field)
  require:
    digest == Poseidon2(x)
    salt == salt
"#;
    let (ast, ir) = parse_and_lower(taut);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "E_ZK_UNCONSTRAINED_WITNESS" && f.witness_var == "salt"),
        "salt == salt must not count as constraining salt: {findings:?}"
    );
    assert!(findings
        .iter()
        .any(|f| f.code == "E_ZK_UNDERDETERMINED_SYSTEM"));

    // AUD-CA-04: public-only `pub_tag == Poseidon2(pub_prod)` must not mask private DOF.
    let pub_only = r#"
zk_tx UnderconstrainedBilinear(pub_prod: Field, pub_tag: Field)
  private: (wit_x: Field, wit_y: Field)
  require:
    wit_x * wit_y == pub_prod
    pub_tag == Poseidon2(pub_prod)
"#;
    let (ast, ir) = parse_and_lower(pub_only);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "E_ZK_UNDERDETERMINED_SYSTEM"),
        "public-only hash equation must not hide private bilinear under-determination: {findings:?}"
    );

    // AUD-CA-02: satisfiable if/else selector circuit must NOT trigger false inconsistency.
    let selector = r#"
@circuit
fn selector_circuit(pub_sel: Field, pub_out: Field, priv_w: Field):
  if pub_sel == 0:
    assert(pub_out == 5)
    assert(priv_w == 5)
  else:
    assert(pub_out == 15)
    assert(priv_w == 15)
"#;
    let (ast, ir) = parse_and_lower(selector);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        !findings
            .iter()
            .any(|f| f.code == "E_ZK_OVERCONSTRAINED_INCONSISTENT"),
        "satisfiable if/else branches must not be flattened conjunctively: {findings:?}"
    );

    // One-sided `if` without `else` leaves `priv_w` unconstrained on the else path.
    let one_sided = r#"
@circuit
fn one_sided_branch(pub_sel: Field, priv_w: Field):
  if pub_sel == 0:
    assert(priv_w == 5)
"#;
    let (ast, ir) = parse_and_lower(one_sided);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "E_ZK_UNCONSTRAINED_WITNESS" && f.witness_var == "priv_w"),
        "one-sided branch must leave priv_w unconstrained: {findings:?}"
    );
}

#[test]
fn concurrent_ros_dataflow_and_non_interactive_fs() {
    // DEEP-SLV-11 / DEEP-AUX-10: dead unused H("tag", g, pk) must NOT silence ROS.
    let dead_hash = r#"
@max_concurrency(64)
protocol SchnorrDeadHash(g: Field, sk: Field, pk: Field):
  round 1:
    Prover:
      r <-$ Z_q
      A = g ^ r
      unused = H("tag", g, pk)
    Prover -> Verifier: A
  round 2:
    Verifier:
      c <-$ Z_q
    Verifier -> Prover: c
  round 3:
    Prover:
      z = r + c * sk
    Prover -> Verifier: z
"#;
    let (ast, ir) = parse_and_lower(dead_hash);
    let findings = ConcurrentRosDetector::new().analyze(&ast, &ir);
    assert_eq!(
        findings.len(),
        1,
        "dead unused hash must not silence E_PROTO_CONCURRENT_ROS: {findings:?}"
    );
    assert_eq!(findings[0].code, "E_PROTO_CONCURRENT_ROS");

    // Dead `dummy = H(sid)` must NOT silence concurrent blind Schnorr.
    let dead_sid = r#"
@concurrent
protocol BlindSchnorrBypass
  threat malicious concurrent (PPT)
:
  parties: [Signer, User]
  round 1:
    Signer:
      r <-$ Z_q
      R = g ^ r
      dummy = H(sid)
    Signer -> User: R
  round 2:
    User:
      c <-$ Z_q
    User -> Signer: c
  round 3:
    Signer:
      z = r + c * sk
    Signer -> User: z
"#;
    let (ast, ir) = parse_and_lower(dead_sid);
    let findings = ConcurrentRosDetector::new().analyze(&ast, &ir);
    assert_eq!(
        findings.len(),
        1,
        "dead H(sid) must not silence E_PROTO_CONCURRENT_ROS: {findings:?}"
    );

    // 1-round non-interactive Fiat-Shamir with renamed oracle must NOT false-fire.
    let safe_fs = r#"
@max_concurrency(64)
protocol SafeFS_Renamed(g: Field, sk: Field, pk: Field, id_num: Field):
  round 1:
    Prover:
      r <-$ Z_q
      A = g ^ r
      c = MyOracle(id_num, pk, A)
      z = r + c * sk
    Prover -> Verifier: (A, z)
"#;
    let (ast, ir) = parse_and_lower(safe_fs);
    let findings = ConcurrentRosDetector::new().analyze(&ast, &ir);
    assert!(
        findings.is_empty(),
        "non-interactive 1-round Fiat-Shamir must not trigger concurrent ROS: {findings:?}"
    );
}

// ============================================================================
// 2. Symmetric Trails: S-Box Output Bits, Boomerang MILP, Feistel/AES, LRAT
// ============================================================================

#[test]
fn sbox_wide_outputs_preserve_all_bits() {
    // SHIFT4: S(x) = x << 4 (4-to-8-bit linear map): max_ddt=16, max_lat=8, degree=1.
    let shift4: Vec<u8> = (0..16u8).map(|x| x << 4).collect();
    let rep_shift = analyze_sbox("SHIFT4", &shift4);
    assert!(!rep_shift.is_bijective);
    assert_eq!(rep_shift.max_ddt, 16);
    assert_eq!(rep_shift.max_lat, 8);
    assert_eq!(rep_shift.algebraic_degree_est, 1);

    // LEAK_HI4: S(x) = (x << 4) | PRESENT[x] (upper 4 bits leak plaintext verbatim!).
    let leak_hi4: Vec<u8> = (0..16u8).map(|x| (x << 4) | PRESENT_SBOX[x as usize]).collect();
    let rep_leak = analyze_sbox("LEAK_HI4", &leak_hi4);
    assert!(!rep_leak.is_bijective);
    assert_eq!(rep_leak.max_ddt, 4);
    assert_eq!(rep_leak.max_lat, 8);
    assert_eq!(rep_leak.algebraic_degree_est, 3);
}

#[test]
fn boomerang_aes_5r_and_toyspn16_soundness() {
    // Decoupled byte-level AES 5-round (2+1+2) boomerang MILP allows independent upper
    // (4->1->4, 5 active) and lower (4->1->4, 5 active) trails intersecting in 1 switch byte
    // (total weight = 10*12 + 1*(-log2(6/256)) = 125.4150, strictly below coupled 206.64).
    let aes5 = analyze_boomerang_bct(BoomerangCipher::Aes {
        upper_rounds: 2,
        lower_rounds: 2,
    })
    .expect("AES 5-round boomerang MILP");
    assert_eq!(aes5.upper_active_sboxes, 5, "upper 2r optimal: {}", aes5.summary);
    assert_eq!(aes5.switch_active_sboxes, 1, "col ∩ diag = 1 switch byte: {}", aes5.summary);
    assert_eq!(aes5.lower_active_sboxes, 5, "lower 2r optimal: {}", aes5.summary);
    let expected_aes5_w = 10.0 * 12.0 - (6.0_f64 / 256.0).log2();
    assert!(
        (aes5.total_boomerang_weight - expected_aes5_w).abs() < 1e-6,
        "expected {expected_aes5_w:.4}, got {}: {}",
        aes5.total_boomerang_weight,
        aes5.summary
    );
    assert!(aes5.summary.contains("lower-bound model"));

    // AES 3-round (1+1+1): 1 upper + 1 switch + 1 lower = 2*12 + (-log2(6/256)) = 29.4150.
    let aes3 = analyze_boomerang_bct(BoomerangCipher::Aes {
        upper_rounds: 1,
        lower_rounds: 1,
    })
    .expect("AES 3-round boomerang MILP");
    assert_eq!(aes3.upper_active_sboxes, 1);
    assert_eq!(aes3.switch_active_sboxes, 1);
    assert_eq!(aes3.lower_active_sboxes, 1);
    let expected_aes3_w = 2.0 * 12.0 - (6.0_f64 / 256.0).log2();
    assert!((aes3.total_boomerang_weight - expected_aes3_w).abs() < 1e-6);

    // ToySpn16 (PRESENT-16, 1+1=2r): round 0 charges w_ddt_sq=4.0 and switch round 1 charges w_bct=0.0,
    // giving a conservative single-trail lower bound (0.0625 <= empirical 4096/4096 = 1.0).
    let p2 = analyze_boomerang_bct(BoomerangCipher::ToySpn16 {
        name: "PRESENT-16".to_string(),
        sbox: PRESENT_SBOX.to_vec(),
        upper_rounds: 1,
        lower_rounds: 1,
    })
    .expect("PRESENT-16 boomerang");
    assert_eq!(p2.total_rounds, 2);
    assert_eq!(p2.quartet_hits, p2.quartet_trials);
    assert!(
        (p2.total_boomerang_weight - 4.0).abs() < 1e-9,
        "PRESENT-16 (1,1) single-trail weight must be w_ddt_sq(4.0)+w_bct(0.0)=4.0, got {}",
        p2.total_boomerang_weight
    );
    assert!(
        p2.predicted_boomerang_prob <= (p2.quartet_hits as f64 / p2.quartet_trials as f64) + 1e-12
    );

    // ChaCha 1r QR RX summary must explicitly flag independence-assumption overestimate.
    let chacha = search_rotational_xor_arx(RxArxCipher::ChaChaQuarterRound { rounds: 1, rot: 1 })
        .expect("ChaCha QR RX");
    assert!(
        chacha.summary.contains("deviates") && chacha.summary.contains("sigma"),
        "expected ChaCha RX summary to report empirical deviation: {}",
        chacha.summary
    );
}

#[test]
fn impossible_diff_feistel_rounds_and_division_multibyte_honesty() {
    // 2-round and 3-round Feistel MUST be discovered as impossible (not hardcoded to rounds==5).
    for rounds in [2usize, 3, 5] {
        let rep = find_impossible_differential(ImpossibleDiffCipher::Feistel {
            rounds,
            sbox: Some(PRESENT_SBOX.to_vec()),
        })
        .expect("Feistel impossible diff");
        assert!(
            rep.impossible_found,
            "Feistel {rounds}r must detect impossible differential: {}",
            rep.summary
        );
        assert!(rep.lrat_verified);
        assert_eq!(rep.concrete_hits, 0);
        assert!(rep.concrete_verified);
    }

    // 4-round Feistel `(a, 0) -> (0, a)` IS possible.
    let f4 = find_impossible_differential(ImpossibleDiffCipher::Feistel {
        rounds: 4,
        sbox: Some(PRESENT_SBOX.to_vec()),
    })
    .expect("Feistel 4r");
    assert!(!f4.impossible_found);

    // 4-bit CustomSpn cannot run concrete 8-bit MDS simulation, so concrete_verified must be false.
    let cspn = find_impossible_differential(ImpossibleDiffCipher::CustomSpn {
        name: "Tiny4".to_string(),
        rounds: 4,
        branch_number: 5,
        sbox: PRESENT_SBOX.to_vec(),
    })
    .expect("CustomSpn 4-bit");
    assert_eq!(cspn.concrete_trials, 0);
    assert!(!cspn.concrete_verified);

    // AES division with active_bytes=2 must not couple bytes over 256 plaintexts.
    let aes3_2b = search_division_property(DivisionCipher::Aes {
        rounds: 3,
        active_bytes: 2,
    })
    .expect("AES 3r 2 active bytes");
    assert_eq!(aes3_2b.concrete_multiset_size, 0);
    // DS:EXT-GW5-74: verified is only true when exhaustive concrete XOR-sum execution actually ran.
    assert!(!aes3_2b.verified);

    // AES division with active_bytes=4 supports 4-round integral distinguisher.
    let aes4_4b = search_division_property(DivisionCipher::Aes {
        rounds: 4,
        active_bytes: 4,
    })
    .expect("AES 4r 4 active bytes");
    assert_eq!(aes4_4b.max_integral_rounds, 4);
    assert!(aes4_4b.integral_distinguisher_found);

    // Real byte-level AES-4r Wide Trail CNF is far larger than the deleted 7-clause Horn chain.
    let cert = certify_aes_4round_active_sboxes();
    assert!(
        cert.cnf_clauses.len() > 100,
        "expected real byte-level ShiftRows+MixColumns+Sinz CNF (>100 clauses), got {}",
        cert.cnf_clauses.len()
    );
}

// ============================================================================
// 3. SMT-LIB 2.6 Z3 Wrapper: Exit Codes, Parsing, Timeout, Deadlock Freedom
// ============================================================================

#[cfg(unix)]
mod smt_mock_tests {
    use super::*;
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use std::sync::atomic::{AtomicU64, Ordering};

    static COUNTER: AtomicU64 = AtomicU64::new(0);

    struct MockBin {
        path: PathBuf,
    }

    impl MockBin {
        fn new(body: &str) -> Self {
            let id = COUNTER.fetch_add(1, Ordering::Relaxed);
            let pid = std::process::id();
            let path = std::env::temp_dir().join(format!("oven_mock_z3_{pid}_{id}.sh"));
            let script = format!("#!/bin/sh\n{body}\n");
            fs::write(&path, script).expect("write mock z3 script");
            let mut perms = fs::metadata(&path).expect("metadata").permissions();
            perms.set_mode(0o755);
            fs::set_permissions(&path, perms).expect("chmod");
            Self { path }
        }
    }

    impl Drop for MockBin {
        fn drop(&mut self) {
            let _ = fs::remove_file(&self.path);
        }
    }

    #[test]
    fn smt_nonzero_exit_with_stdout_fails_closed() {
        let bin = MockBin::new("echo unsat\nexit 1");
        let res = run_z3_smt2_with_binary(&bin.path, "(check-sat)\n", Duration::from_secs(2));
        assert!(
            res.is_err(),
            "non-zero exit with non-empty stdout must fail closed: {res:?}"
        );
    }

    #[test]
    fn smt_error_line_double_verdict_and_stderr_return_unknown() {
        // Kimi:RT-6-13: error lines, ambiguous verdicts, and stderr diagnostics fail closed with Err.
        let err_line = MockBin::new("printf 'sat\\n(error \"parse error\")\\n'\nexit 0");
        assert!(run_z3_smt2_with_binary(&err_line.path, "(check-sat)\n", Duration::from_secs(2)).is_err());

        let double_status = MockBin::new("printf 'sat\\nunsat\\n'\nexit 0");
        assert!(run_z3_smt2_with_binary(&double_status.path, "(check-sat)\n", Duration::from_secs(2)).is_err());

        let stderr_diag = MockBin::new("echo unsat\necho 'WARNING: incomplete' >&2\nexit 0");
        assert!(run_z3_smt2_with_binary(&stderr_diag.path, "(check-sat)\n", Duration::from_secs(2)).is_err());
    }

    #[test]
    fn smt_valid_sat_and_unsat_and_large_stdin_no_deadlock() {
        let unsat = MockBin::new("cat > /dev/null\necho unsat\nexit 0");
        let large_script = format!("; {}\n(check-sat)\n", "a".repeat(256 * 1024));
        assert_eq!(
            run_z3_smt2_with_binary(&unsat.path, &large_script, Duration::from_secs(5)),
            Ok(SmtOutcome::Unsat)
        );

        let sat = MockBin::new("cat > /dev/null\nprintf 'sat\\n((x 1))\\n'\nexit 0");
        match run_z3_smt2_with_binary(&sat.path, "(check-sat)\n", Duration::from_secs(2)) {
            Ok(SmtOutcome::Sat(out)) => assert!(out.contains("((x 1))")),
            other => panic!("expected Sat, got {other:?}"),
        }
    }

    #[test]
    fn smt_wall_clock_timeout_terminates_promptly() {
        let hang = MockBin::new("sleep 5");
        let t0 = Instant::now();
        let res = run_z3_smt2_with_binary(&hang.path, "(check-sat)\n", Duration::from_millis(150));
        let elapsed = t0.elapsed();
        assert!(
            matches!(res, Ok(SmtOutcome::Unknown(ref s)) if s.contains("timed out")),
            "expected timeout Unknown, got: {res:?}"
        );
        assert!(
            elapsed < Duration::from_secs(2),
            "timeout took too long: {elapsed:?}"
        );
    }
}

// ============================================================================
// 4. Wave W4 Red-Team Regression Tests (Bugs #3, #4, #5, #10, #15, #16, #21)
// ============================================================================

#[test]
fn w4_rt_bug3_constant_and_dynamic_if_cannot_bypass_dof_checks() {
    // Bug #3a: `if true: assert(true)` must constant-fold and NOT disable nonlinear/opaque DOF.
    let const_if = r#"
@circuit
fn nonlin_dof_const_if(pub_x: Field, priv_a: Field, priv_b: Field, priv_c: Field):
  assert(priv_a * priv_b * priv_c == pub_x)
  if true:
    assert(true)
  return true
"#;
    let (ast, ir) = parse_and_lower(const_if);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "E_ZK_UNDERDETERMINED_SYSTEM"),
        "constant `if true: assert(true)` must not suppress DOF check: {findings:?}"
    );

    // Bug #3b: trivial `if true:` must also keep Tier-1 linear rank-deficiency detection active.
    let const_if_linear = r#"
@circuit
fn linear_dof_const_if(priv_x: Field, priv_y: Field):
  assert(priv_x + priv_y == 1)
  if true:
    assert(true)
"#;
    let (ast, ir) = parse_and_lower(const_if_linear);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "E_ZK_UNDERDETERMINED_SYSTEM"),
        "constant `if true:` must not disable linear DOF check: {findings:?}"
    );

    // Bug #3c: genuine dynamic `if` with vacuous branches must NOT suppress top-level DOF check.
    let dyn_if = r#"
@circuit
fn nonlin_dof_dyn_if(pub_sel: Field, pub_x: Field, priv_a: Field, priv_b: Field, priv_c: Field):
  assert(priv_a * priv_b * priv_c == pub_x)
  if pub_sel == 0:
    assert(true)
  else:
    assert(true)
"#;
    let (ast, ir) = parse_and_lower(dyn_if);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "E_ZK_UNDERDETERMINED_SYSTEM"),
        "dynamic `if` with vacuous branches must not suppress DOF check: {findings:?}"
    );

    // Zero-FP control: exhaustive `if`/`else` genuinely constraining `priv_w` in both branches.
    let valid_if = r#"
@circuit
fn valid_branch_constraint(pub_sel: Field, pub_out: Field, priv_w: Field):
  if pub_sel == 0:
    assert(pub_out == 5)
    assert(priv_w == 5)
  else:
    assert(pub_out == 15)
    assert(priv_w == 15)
"#;
    let (ast, ir) = parse_and_lower(valid_if);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings.iter().all(|f| f.severity != "error"),
        "valid exhaustive branch constraint must have 0 errors: {findings:?}"
    );
}

#[test]
fn w4_rt_bug4_tautological_and_vacuous_if_conditions_do_not_constrain_witness() {
    // Bug #4a: `if priv_secret == priv_secret: assert(true) else: assert(true)`.
    let self_eq = r#"
@circuit
fn taut_cond_bypass(pub_x: Field, priv_a: Field, priv_secret: Field):
  assert(priv_a == pub_x)
  if priv_secret == priv_secret:
    assert(true)
  else:
    assert(true)
"#;
    let (ast, ir) = parse_and_lower(self_eq);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "E_ZK_UNCONSTRAINED_WITNESS" && f.witness_var == "priv_secret"),
        "if priv_secret == priv_secret must not silence E_ZK_UNCONSTRAINED_WITNESS: {findings:?}"
    );

    // Bug #4b: nonlinear polynomial tautology in condition.
    let poly_taut = r#"
@circuit
fn poly_taut_cond(pub_x: Field, priv_a: Field, priv_secret: Field):
  assert(priv_a == pub_x)
  if priv_secret * (priv_secret + 1) == priv_secret * priv_secret + priv_secret:
    assert(true)
  else:
    assert(true)
"#;
    let (ast, ir) = parse_and_lower(poly_taut);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "E_ZK_UNCONSTRAINED_WITNESS" && f.witness_var == "priv_secret"),
        "polynomial tautology condition must not silence E_ZK_UNCONSTRAINED_WITNESS: {findings:?}"
    );

    // Bug #4c: non-tautological condition whose branches impose no differing constraints.
    let dead_branches = r#"
@circuit
fn empty_branches_cond(pub_x: Field, priv_a: Field, priv_secret: Field):
  assert(priv_a == pub_x)
  if priv_secret == 0:
    assert(true)
  else:
    assert(true)
"#;
    let (ast, ir) = parse_and_lower(dead_branches);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "E_ZK_UNCONSTRAINED_WITNESS" && f.witness_var == "priv_secret"),
        "condition over vacuous branches must not silence E_ZK_UNCONSTRAINED_WITNESS: {findings:?}"
    );
}

#[test]
fn w4_rt_bug5_and_bug10_range_check_helper_branch_and_bound_soundness() {
    // Bug #5a: nonlinear tautology in helper `fn range_check(x)`.
    let nonlin_taut = r#"
fn range_check(x: Field) -> Bool:
  assert(x * (x + 1) == x * x + x)
  return true

zk_tx NonlinTautRange(out: Field)
  private: (w: Field, u: Field)
  require:
    out == w + 1
    range_check(w)
    range_check(u)
"#;
    let (ast, ir) = parse_and_lower(nonlin_taut);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "W_ZK_MISSING_RANGE_CHECK" && f.witness_var == "w"),
        "nonlinear tautology in range_check must not silence W_ZK_MISSING_RANGE_CHECK: {findings:?}"
    );
    assert!(
        findings
            .iter()
            .any(|f| f.code == "E_ZK_UNCONSTRAINED_WITNESS" && f.witness_var == "u"),
        "nonlinear tautology in range_check must not silence E_ZK_UNCONSTRAINED_WITNESS: {findings:?}"
    );

    // Bug #5b: vacuous lower bound `x >= 1` in helper `fn range_check(x)`.
    let lower_only = r#"
fn range_check(x: Field) -> Bool:
  assert(x >= 1)
  return true

zk_tx LowerBoundOnlyRange(out: Field)
  private: (w: Field)
  require:
    out == w + 1
    range_check(w)
"#;
    let (ast, ir) = parse_and_lower(lower_only);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "W_ZK_MISSING_RANGE_CHECK" && f.witness_var == "w"),
        "one-sided x >= 1 in range_check must not silence W_ZK_MISSING_RANGE_CHECK: {findings:?}"
    );

    // Bug #5c: partial 2-arg helper checking only arg 0 called as `range_check(0, w1)`.
    let partial_helper = r#"
fn range_check(a: Field, b: Field) -> Bool:
  assert(a < 10)
  return true

zk_tx PartialHelperBypass(out: Field)
  private: (w1: Field)
  require:
    out == w1 + 1
    range_check(0, w1)
"#;
    let (ast, ir) = parse_and_lower(partial_helper);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "W_ZK_MISSING_RANGE_CHECK" && f.witness_var == "w1"),
        "partial range_check(0, w1) must not silence W_ZK_MISSING_RANGE_CHECK on w1: {findings:?}"
    );

    // Bug #5d: quadratic multi-root must require `< p / 2` bound on that exact variable.
    let loose_quad = r#"
fn range_check(x: Field) -> Bool:
  assert(x < 50000)
  return true

zk_tx LooseQuadRange(y: Field)
  private: (w: Field)
  state:
    prime = 65537
  require:
    w * w == y
    range_check(w)
"#;
    let (ast, ir) = parse_and_lower(loose_quad);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "E_ZK_QUADRATIC_MULTIROOT" && f.witness_var == "w"),
        "upper bound 50000 >= p/2 must not silence E_ZK_QUADRATIC_MULTIROOT: {findings:?}"
    );

    // Zero-FP control: real `< p/2` helper bound on the exact checked variable.
    let tight_quad = r#"
fn range_check(x: Field) -> Bool:
  assert(x < 32768)
  return true

zk_tx TightQuadRange(y: Field)
  private: (w: Field)
  state:
    prime = 65537
  require:
    w * w == y
    range_check(w)
"#;
    let (ast, ir) = parse_and_lower(tight_quad);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        !findings.iter().any(|f| f.code == "E_ZK_QUADRATIC_MULTIROOT"),
        "real < p/2 helper bound must prevent E_ZK_QUADRATIC_MULTIROOT FP: {findings:?}"
    );

    // Bug #10a: `if false: assert(priv_a < 10)` must NOT silence W_ZK_MISSING_RANGE_CHECK.
    let dead_range = r#"
@circuit
fn dead_branch_range(pub_out: Field, priv_a: Field):
  assert(pub_out == priv_a + 1)
  if false:
    assert(priv_a < 10)
"#;
    let (ast, ir) = parse_and_lower(dead_range);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "W_ZK_MISSING_RANGE_CHECK" && f.witness_var == "priv_a"),
        "dead `if false:` range check must not silence W_ZK_MISSING_RANGE_CHECK: {findings:?}"
    );

    // Bug #10b: single/asymmetric dynamic branch must intersect (not union) range_checked_vars.
    let one_sided_range = r#"
@circuit
fn one_sided_range_fn(pub_sel: Field, pub_out: Field, priv_a: Field):
  assert(pub_out == priv_a + 1)
  if pub_sel == 0:
    assert(priv_a < 10)
  else:
    assert(true)
"#;
    let (ast, ir) = parse_and_lower(one_sided_range);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "W_ZK_MISSING_RANGE_CHECK" && f.witness_var == "priv_a"),
        "one-branch range check must not silence W_ZK_MISSING_RANGE_CHECK: {findings:?}"
    );

    // Zero-FP control: range check present on BOTH exhaustive branches.
    let both_branches_range = r#"
@circuit
fn both_branches_range_fn(pub_sel: Field, pub_out: Field, priv_a: Field):
  assert(pub_out == priv_a + 1)
  if pub_sel == 0:
    assert(priv_a < 10)
  else:
    assert(priv_a < 20)
"#;
    let (ast, ir) = parse_and_lower(both_branches_range);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        !findings
            .iter()
            .any(|f| f.code == "W_ZK_MISSING_RANGE_CHECK" && f.witness_var == "priv_a"),
        "range check on both branches must satisfy W_ZK_MISSING_RANGE_CHECK: {findings:?}"
    );

    // Bug #10c: `!explicit_prime` huge upper bound `a < 10^80` must NOT silence W_ZK_MISSING_RANGE_CHECK.
    let huge_bound = r#"
zk_tx HugeBoundRange(out: Field)
  private: (a: Field)
  require:
    out == a + 1
    a < 10^80
"#;
    let (ast, ir) = parse_and_lower(huge_bound);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings
            .iter()
            .any(|f| f.code == "W_ZK_MISSING_RANGE_CHECK" && f.witness_var == "a"),
        "huge implicit bound a < 10^80 must not silence W_ZK_MISSING_RANGE_CHECK: {findings:?}"
    );
}

#[test]
fn w4_rt_bug15_and_bug16_invalid_and_conflicting_moduli_fail_closed() {
    // Bug #15: invalid moduli (composite, 1, unparseable string) emit E_ZK_INVALID_MODULUS.
    for mod_lit in ["15", "1", "\"abc\""] {
        let src = format!(
            r#"
zk_tx BadPrime(x: Field)
  private: (w: Field)
  state:
    prime = {mod_lit}
  require:
    w == x
"#
        );
        let (ast, ir) = parse_and_lower(&src);
        let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
        assert!(
            findings.iter().any(|f| f.code == "E_ZK_INVALID_MODULUS"),
            "prime = {mod_lit} must emit E_ZK_INVALID_MODULUS, got: {findings:?}"
        );
    }

    // Bug #16a: second invalid modulus key must NOT be ignored behind a valid first key.
    let second_invalid = r#"
@prime(65537)
zk_tx SecondInvalidMod(x: Field)
  private: (w: Field)
  state:
    modulus = 15
  require:
    w == x
"#;
    let (ast, ir) = parse_and_lower(second_invalid);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings.iter().any(|f| f.code == "E_ZK_INVALID_MODULUS"),
        "composite secondary modulus must emit E_ZK_INVALID_MODULUS, got: {findings:?}"
    );

    // Bug #16b: conflicting valid modulus declarations must fail closed.
    let conflicting = r#"
@prime(17)
zk_tx ConflictingMod(x: Field)
  private: (w: Field)
  state:
    prime = 65537
  require:
    w == x
"#;
    let (ast, ir) = parse_and_lower(conflicting);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        findings.iter().any(|f| f.code == "E_ZK_INVALID_MODULUS"),
        "conflicting modulus declarations must emit E_ZK_INVALID_MODULUS, got: {findings:?}"
    );

    // Zero-FP control: matching redundant modulus declarations succeed.
    let matching = r#"
@prime(65537)
zk_tx MatchingMod(x: Field)
  private: (w: Field)
  state:
    prime = 65537
  require:
    w == x
"#;
    let (ast, ir) = parse_and_lower(matching);
    let findings = UnderConstrainedCircuitDetector::new().analyze(&ast, &ir);
    assert!(
        !findings.iter().any(|f| f.code == "E_ZK_INVALID_MODULUS"),
        "matching modulus declarations must not emit E_ZK_INVALID_MODULUS, got: {findings:?}"
    );
}

#[test]
fn w4_rt_bug21_toyspn16_boomerang_counts_all_rounds_and_aes_division_honesty() {
    // Bug #21a: ToySpn16 with upper_rounds=2, lower_rounds=1 must include round 1 (`upper_rounds - 1`).
    let spn_2_1 = analyze_boomerang_bct(BoomerangCipher::ToySpn16 {
        name: "PRESENT-16".to_string(),
        sbox: PRESENT_SBOX.to_vec(),
        upper_rounds: 2,
        lower_rounds: 1,
    })
    .expect("PRESENT-16 2+1 boomerang");
    let total_active =
        spn_2_1.upper_active_sboxes + spn_2_1.switch_active_sboxes + spn_2_1.lower_active_sboxes;
    assert!(
        spn_2_1.upper_active_sboxes >= 2,
        "2 upper rounds must count at least 2 active S-boxes (round 0 + round 1), got upper={} total={} ({})",
        spn_2_1.upper_active_sboxes,
        total_active,
        spn_2_1.summary
    );
    assert!(
        total_active >= 3,
        "3-round SPN boomerang must count >= 3 active S-boxes across all 3 rounds, got {total_active}"
    );

    // Bug #21b: AES division with active_bytes > 1 does not run concrete execution, so
    // `concrete_xor_sum_zero` MUST be false when `concrete_multiset_size == 0`.
    for (rounds, active_bytes) in [(3usize, 2usize), (4usize, 4usize)] {
        let rep = search_division_property(DivisionCipher::Aes {
            rounds,
            active_bytes,
        })
        .expect("AES multi-byte division");
        assert_eq!(rep.concrete_multiset_size, 0);
        assert!(
            !rep.concrete_xor_sum_zero,
            "AES {rounds}r active_bytes={active_bytes} must report concrete_xor_sum_zero=false when no concrete check ran"
        );
    }
}

#[test]
fn rt_w14_09_10_17_and_sec5_7_zk_and_ros_hardening() {
    // RT-W14-09 + DS:EXT-GW5-202: constant string tag `"msg"` in 3+ arg hash AND linearly
    // blinded challenge `H(sid, ...) + b` must NOT silence E_PROTO_CONCURRENT_ROS;
    // an unblinded challenge `c = H(sid, R, pk, msg)` with a genuinely sampled `sid` MUST clear it.
    let ros_src = r#"
@max_concurrency(64)
protocol BlindSchnorrStrTag(g: Field, sk: Field, pk: Field, msg: Field):
  parties: [Signer, User]
  round 1:
    Signer:
      r <-$ Z_q
      R = g ^ r
    Signer -> User: R
  round 2:
    User:
      b <-$ Z_q
      c = H("msg", R, pk, msg) + b
    User -> Signer: c
  round 3:
    Signer:
      s = r + c * sk
    Signer -> User: s

@max_concurrency(64)
protocol BlindSchnorrWithSid(g: Field, sk: Field, pk: Field, msg: Field, tag: Field):
  parties: [Signer, User]
  round 1:
    Signer:
      r <-$ Z_q
      R = g ^ r
    Signer -> User: R
  round 2:
    User:
      sid <-$ Z_q
      b <-$ Z_q
      c = H(sid, R, pk, msg) + b
    User -> Signer: c
  round 3:
    Signer:
      s = r + c * sk
    Signer -> User: s

@max_concurrency(64)
protocol SessionBoundSchnorr(g: Field, sk: Field, pk: Field, msg: Field):
  parties: [Signer, User]
  round 1:
    Signer:
      r <-$ Z_q
      R = g ^ r
    Signer -> User: R
  round 2:
    User:
      sid <-$ Z_q
      c = H(sid, R, pk, msg)
    User -> Signer: c
  round 3:
    Signer:
      s = r + c * sk
    Signer -> User: s
"#;
    let (ros_ast, ros_ir) = parse_and_lower(ros_src);
    let ros_findings = ConcurrentRosDetector::new().analyze(&ros_ast, &ros_ir);
    assert!(
        ros_findings
            .iter()
            .any(|f| f.code == "E_PROTO_CONCURRENT_ROS" && f.target == "BlindSchnorrStrTag"),
        "constant string tag must not silence E_PROTO_CONCURRENT_ROS: {ros_findings:?}"
    );
    assert!(
        ros_findings
            .iter()
            .any(|f| f.code == "E_PROTO_CONCURRENT_ROS" && f.target == "BlindSchnorrWithSid"),
        "linearly blinded `H(sid, ...) + b` remains ROS-vulnerable (DS:EXT-GW5-202): {ros_findings:?}"
    );
    assert!(
        !ros_findings.iter().any(|f| f.target == "SessionBoundSchnorr"),
        "unblinded genuinely sampled per-session sid binding must remain clean: {ros_findings:?}"
    );

    // RT-W14-10: unconstrained public variable bound `w < limit` must NOT silence W_ZK_MISSING_RANGE_CHECK;
    // explicit constant bound `w < 64` MUST remain clean.
    let range_src = r#"
level L1
zk_tx FakeRange(limit: Field, out: Field)
  private: (w: Field)
  require:
    w < limit
    out == w + 1

zk_tx ConstRange(out: Field)
  private: (w: Field)
  require:
    w < 64
    out == w + 1
"#;
    let (range_ast, range_ir) = parse_and_lower(range_src);
    let range_findings = UnderConstrainedCircuitDetector::new().analyze(&range_ast, &range_ir);
    assert!(
        range_findings
            .iter()
            .any(|f| f.code == "W_ZK_MISSING_RANGE_CHECK" && f.target == "FakeRange"),
        "unconstrained `w < limit` must still trigger W_ZK_MISSING_RANGE_CHECK: {range_findings:?}"
    );
    assert!(
        !range_findings
            .iter()
            .any(|f| f.code == "W_ZK_MISSING_RANGE_CHECK" && f.target == "ConstRange"),
        "explicit constant `w < 64` must not trigger W_ZK_MISSING_RANGE_CHECK: {range_findings:?}"
    );

    // RT-W14-17: top-level `const` bindings resolved + per-row `row_ok` in joint RREF.
    let const_src = r#"
level L1
const K = 2
zk_tx SatisfiableConst(x: Field)
  private: (w: Field)
  require:
    w == K
    x == 2
    x == w

zk_tx InconsistentConst(x: Field)
  private: (w: Field)
  require:
    w == K
    w == 3
    x == w
"#;
    let (const_ast, const_ir) = parse_and_lower(const_src);
    let const_findings = UnderConstrainedCircuitDetector::new().analyze(&const_ast, &const_ir);
    assert!(
        !const_findings
            .iter()
            .any(|f| f.target == "SatisfiableConst" && f.severity == "error"),
        "SatisfiableConst must not emit false error: {const_findings:?}"
    );
    assert!(
        const_findings.iter().any(|f| {
            f.target == "InconsistentConst" && f.code == "E_ZK_OVERCONSTRAINED_INCONSISTENT"
        }),
        "InconsistentConst must emit E_ZK_OVERCONSTRAINED_INCONSISTENT: {const_findings:?}"
    );

    // §5 #7: UNSAT boolean circuit must return Inconsistent (never UniqueLratCertified / lrat_verified=true).
    let unsat_bool_src = r#"
level L1
zk_tx UnsatBoolCert(p: Field)
  private: (w: Field)
  require:
    w * (w - 1) == 0
    w == 0
    w == 1
    p == w
"#;
    let (ub_ast, ub_ir) = parse_and_lower(unsat_bool_src);
    let (ub_findings, ub_certs) =
        UnderConstrainedCircuitDetector::new().analyze_with_certificates(&ub_ast, &ub_ir);
    assert!(
        ub_certs.is_empty(),
        "UNSAT boolean gadget must never emit an lrat_verified uniqueness certificate: {ub_certs:?}"
    );
    assert!(
        ub_findings
            .iter()
            .any(|f| f.code == "E_ZK_OVERCONSTRAINED_INCONSISTENT"),
        "UNSAT boolean gadget must emit E_ZK_OVERCONSTRAINED_INCONSISTENT: {ub_findings:?}"
    );

    // Direct API check on verify_boolean_gadget_uniqueness for UNSAT pure 1-bit circuit.
    let eq_unsat = vec![
        eq_expr("w * (w - 1) == 0"),
        eq_expr("w == 0"),
        eq_expr("w == 1"),
    ];
    let res_unsat = verify_boolean_gadget_uniqueness(
        &[],
        &["w".to_string()],
        &eq_unsat,
        &BigInt::from(65_537u64),
    );
    assert!(
        matches!(res_unsat, BooleanGadgetResult::Inconsistent { .. }),
        "expected Inconsistent on UNSAT boolean gadget, got {res_unsat:?}"
    );
}

#[test]
fn rt_w14_19_and_35_division_honesty_and_gf16inv_boomerang_weight() {
    // RT-W14-19: zero-execution division reports must NEVER fabricate concrete_xor_sum_zero=true.
    let pres = search_division_property(DivisionCipher::Present {
        rounds: 2,
        active_nibbles: 3,
    })
    .expect("PRESENT 3-nibble division");
    assert_eq!(pres.concrete_multiset_size, 0);
    assert!(!pres.concrete_xor_sum_zero);

    let ascon = search_division_property(DivisionCipher::Ascon {
        rounds: 2,
        active_columns: 2,
    })
    .expect("Ascon 2-column division");
    assert_eq!(ascon.concrete_multiset_size, 0);
    assert!(!ascon.concrete_xor_sum_zero);

    let custom = search_division_property(DivisionCipher::CustomSpn {
        name: "CustomPresent".to_string(),
        sbox: PRESENT_SBOX.to_vec(),
        rounds: 1,
        active_words: 1,
    })
    .expect("CustomSpn division");
    assert_eq!(custom.concrete_multiset_size, 0);
    assert!(!custom.concrete_xor_sum_zero);

    // RT-W14-35: GF(16) multiplicative inverse S-box (max_ddt=4, max_bct=6) on ToySpn16(1, 1)
    // must charge w_ddt_sq (4.0) on round 0 + w_bct (-log2(6/16) = 1.4150) on switch round 1 = 5.4150.
    let gf16_inv: Vec<u8> = (0..16u8)
        .map(|x| {
            if x == 0 {
                return 0;
            }
            (1..16u8)
                .find(|&y| {
                    let (mut a, mut b, mut r) = (x, y, 0u8);
                    for _ in 0..4 {
                        if (b & 1) != 0 {
                            r ^= a;
                        }
                        a <<= 1;
                        if (a & 16) != 0 {
                            a ^= 0x13;
                        }
                        b >>= 1;
                    }
                    r == 1
                })
                .unwrap()
        })
        .collect();
    let gf = analyze_boomerang_bct(BoomerangCipher::ToySpn16 {
        name: "GF16INV".to_string(),
        sbox: gf16_inv,
        upper_rounds: 1,
        lower_rounds: 1,
    })
    .expect("GF16INV boomerang");
    let expected = 4.0 - (6.0_f64 / 16.0).log2();
    assert_eq!(gf.max_bct, 6);
    assert_eq!(gf.upper_active_sboxes, 1);
    assert_eq!(gf.switch_active_sboxes, 1);
    assert_eq!(gf.lower_active_sboxes, 0);
    assert!(
        (gf.total_boomerang_weight - expected).abs() < 1e-9,
        "expected {expected:.6}, got {}: {}",
        gf.total_boomerang_weight,
        gf.summary
    );
}
