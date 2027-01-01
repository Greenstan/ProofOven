//! Wave W4 Track W4-A2 comprehensive zero-FP + zero-FN regression suite covering:
//! - `reduction_falsify`: `DEEP-AUX-01` (`w4_01`), `AUD-CA-4`/`AUD-CA-64` (`w4_08`),
//!   `AUD-CA-65` (`w4_09`), `AUD-CA-1`, hop-sum, and >1 probability violations.
//! - `witness`: `R4-CA-05` (`w4_10`), `R4-CA-06`, `EV-05`.
//! - `proto_falsify`: `DEEP-AUX-05` (`w4_02` + 128-bit XOR), `DEEP-AUX-09`, `AUD-CA-01`,
//!   `DEEP-AUX-11`, `AUD-CA-25`, `AUD-CA-26`, `R4-CA-09` mirror, `AT-07`.
//! - `classical`: `R4-CA-09` (affine `a >= 11` & raw byte `>= 230`), `AT-07`.
//! - `proofoven-ir::schemes`: `AUD-CA-3` (`W_SCHEME_SHORT_NONCE`).

use proofoven_cryptanalysis::classical::{
    break_caesar_oracle, break_substitution_oracle, distinguish_ecb_mode, distinguish_feistel_cca,
    distinguish_feistel_cpa, eval_feistel,
};
use proofoven_cryptanalysis::{
    run_l1_falsifier_with_options, witness_refutes_claim, AccessModel, AnalysisReport,
    AttackGoal, AttackOptions, AttackWitness,
};
use proofoven_ir::{lower_and_check, OvenVerdict, Severity};
use proofoven_syntax::{parse, Span};
use std::path::PathBuf;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn run_src(src: &str) -> AnalysisReport {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}"));
    let compiled = lower_and_check(ast);
    run_l1_falsifier_with_options(&compiled.ir, AttackOptions::with_seed(0x5734_4132))
}

fn run_fixture(rel: &str) -> AnalysisReport {
    let path = repo_root().join(rel);
    let src = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("read failed for {}: {e}", path.display()));
    run_src(&src)
}

fn scheme_warning_codes(src: &str) -> Vec<String> {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}"));
    let compiled = lower_and_check(ast);
    compiled
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .map(|d| d.code.clone())
        .collect()
}

// ---------------------------------------------------------------------------
// 1. reduction_falsify: DEEP-AUX-01, AUD-CA-4/64, AUD-CA-65, AUD-CA-1
// ---------------------------------------------------------------------------

#[test]
fn reduction_w4_01_no_hardcoded_red_psi_quarter_fp() {
    let rep = run_fixture("specs/17-verified-reliability/oracles/fixtures/w4/w4_01_red_psi_quarter_fp.oven");
    assert!(
        rep.witnesses.iter().all(|w| w.attack_id != "RED-PSI-QUARTER"),
        "w4_01 must not trigger hardcoded RED-PSI-QUARTER: {:?}",
        rep.witnesses
    );
    assert!(
        rep.diagnostics.iter().all(|d| d.code != "E_REDUCTION_FALSIFIED"),
        "w4_01 must not emit E_REDUCTION_FALSIFIED: {:?}",
        rep.diagnostics
    );

    // Control with prop_a2 / psi_guess names and zero loss must also stay clean.
    let renamed = r#"
level L3
game G0:
  x <-$ Bits(128)
  return x
game G1:
  x <-$ Bits(128)
  return x
theorem prop_a2_psi_guess_clean
  claim: G0 ~= G1
  bound: 0
proof:
  G0 ~> G1 by egg | loss: 0
"#;
    let rep_r = run_src(renamed);
    assert!(rep_r.witnesses.is_empty(), "unexpected witnesses: {:?}", rep_r.witnesses);
}

#[test]
fn reduction_w4_08_exact_decimal_no_1e6_rounding_fp_and_still_catches_real_violation() {
    let rep = run_fixture("specs/17-verified-reliability/oracles/fixtures/w4/w4_08_red_falsify_1e6_fp.oven");
    assert!(
        rep.diagnostics.iter().all(|d| d.code != "E_REDUCTION_FALSIFIED"),
        "bound 0.3333334 >= 1/3 must not falsify: {:?}",
        rep.diagnostics
    );

    // AUD-CA-64: 0.0000006 + 0.0000006 = 0.0000012 <= 0.00000149
    let sub_micro = r#"
level L2
theorem t_sub_micro_ok
  claim: G0 ~=_s G1
  bound: 0.00000149
proof:
  check_bound 0.0000006 + 0.0000006 <= 0.00000149
"#;
    let rep_ok = run_src(sub_micro);
    assert!(
        rep_ok.diagnostics.iter().all(|d| d.code != "E_REDUCTION_FALSIFIED"),
        "0.0000012 <= 0.00000149 must not falsify: {:?}",
        rep_ok.diagnostics
    );

    // Negative control: 1/3 > 0.3333333 must STILL be falsified.
    let broken = r#"
level L2
theorem t_round_broken
  claim: G0 ~=_s G1
  bound: 0.3333333
proof:
  G0 ~> G1 by admit("x") | loss: 1/3
"#;
    let rep_bad = run_src(broken);
    assert_eq!(rep_bad.verdict, OvenVerdict::Burnt);
    assert!(rep_bad.diagnostics.iter().any(|d| d.code == "E_REDUCTION_FALSIFIED"));
}

#[test]
fn reduction_w4_09_symbolic_cancellation_and_real_violations() {
    let rep = run_fixture("specs/17-verified-reliability/oracles/fixtures/w4/w4_09_red_falsify_qh_minus_qh.oven");
    assert!(
        rep.diagnostics.iter().all(|d| d.code != "E_REDUCTION_FALSIFIED"),
        "q_H - q_H == 0 must not falsify against bound 0: {:?}",
        rep.diagnostics
    );

    let cancel_variants = r#"
level L3
theorem t_cancel
  claim: G0 === G1
  bound: 0
proof:
  G0 ~> G1 by egg | loss: 2 - 2
  G1 ~> G2 by egg | loss: (q_H + q_V) - q_V - q_H
  G2 ~> G3 by egg | loss: 0 * Adv(DDH(G))
  G3 ~> G4 by egg | loss: q_H / 2^128 - q_H / 2^128
"#;
    let rep_c = run_src(cancel_variants);
    assert!(
        rep_c.diagnostics.iter().all(|d| d.code != "E_REDUCTION_FALSIFIED"),
        "identically zero symbolic losses must not falsify: {:?}",
        rep_c.diagnostics
    );

    // Loss > 1 must still be falsified (previously returned None!).
    let over_one = r#"
level L2
theorem t_over_one
  claim: G0 ~=_s G1
  bound: 1
proof:
  G0 ~> G1 by admit("x") | loss: 3/2
"#;
    let rep_over = run_src(over_one);
    assert_eq!(rep_over.verdict, OvenVerdict::Burnt);
    assert!(rep_over.diagnostics.iter().any(|d| d.code == "E_REDUCTION_FALSIFIED"));

    // Sequential hop-sum violation: 1/6 + 1/6 = 1/3 > 1/4.
    let hop_sum_bad = r#"
level L2
theorem t_sum_bad
  claim: G0 ~=_s G2
  bound: 1/4
proof:
  G0 ~> G1 by admit("h1") | loss: 1/6
  G1 ~> G2 by admit("h2") | loss: 1/6
"#;
    let rep_sum_bad = run_src(hop_sum_bad);
    assert_eq!(rep_sum_bad.verdict, OvenVerdict::Burnt);
    assert!(rep_sum_bad.diagnostics.iter().any(|d| d.code == "E_REDUCTION_FALSIFIED"));

    // Tight hop-sum valid: 1/6 + 1/6 = 1/3 <= 1/3.
    let hop_sum_ok = r#"
level L2
theorem t_sum_ok
  claim: G0 ~=_s G2
  bound: 1/3
proof:
  G0 ~> G1 by admit("h1") | loss: 1/6
  G1 ~> G2 by admit("h2") | loss: 1/6
"#;
    let rep_sum_ok = run_src(hop_sum_ok);
    assert!(rep_sum_ok.diagnostics.iter().all(|d| d.code != "E_REDUCTION_FALSIFIED"));

    // Separate Case branches are mutually exclusive alternatives (must not be summed).
    let case_branches_ok = r#"
level L2
theorem t_cases_ok
  claim: G0 ~=_s G2
  bound: 1/4
proof:
  case honest:
    G0 ~> G1 by admit("c1") | loss: 1/4
  case corrupt(P1):
    G0 ~> G2 by admit("c2") | loss: 1/4
"#;
    let rep_cases = run_src(case_branches_ok);
    assert!(
        rep_cases.diagnostics.iter().all(|d| d.code != "E_REDUCTION_FALSIFIED"),
        "mutually exclusive case branches must not be summed: {:?}",
        rep_cases.diagnostics
    );

    // Non-zero symbolic loss against bound 0 must still be falsified.
    let sym_nonzero = r#"
level L2
theorem t_sym_nonzero
  claim: G0 ~= G1
  bound: 0
proof:
  G0 ~> G1 by admit("ddh") | loss: Adv(DDH(G))
"#;
    let rep_sym = run_src(sym_nonzero);
    assert_eq!(rep_sym.verdict, OvenVerdict::Burnt);
    assert!(rep_sym.diagnostics.iter().any(|d| d.code == "E_REDUCTION_FALSIFIED"));

    // Real finite-domain game evaluation (AUD-CA-1): uniform Bool vs true (TVD = 1/2 > 1/8).
    let aud_ca_1_bad = r#"
level L2
game Coin:
  b <-$ Bool
  return b
game ConstTrue:
  return true
theorem coin_vs_const
  claim: Coin ~=_s ConstTrue
  bound: 1/8
proof:
  Coin ~> ConstTrue by admit("bad") | loss: 1/8
"#;
    let rep_game_bad = run_src(aud_ca_1_bad);
    assert_eq!(rep_game_bad.verdict, OvenVerdict::Burnt);
    let w = rep_game_bad
        .witnesses
        .iter()
        .find(|w| w.attack_id == "RED-FINITE-TVD")
        .expect("AUD-CA-1 finite game must emit RED-FINITE-TVD");
    assert!(w.reexecuted_verified);
    assert_eq!(w.observed_advantage, Some(0.5));

    // Tight bound 1/2 on Coin vs ConstTrue must NOT falsify.
    let aud_ca_1_ok = aud_ca_1_bad.replace("1/8", "1/2");
    let rep_game_ok = run_src(&aud_ca_1_ok);
    assert!(rep_game_ok.diagnostics.iter().all(|d| d.code != "E_REDUCTION_FALSIFIED"));
}

// ---------------------------------------------------------------------------
// 2. witness: R4-CA-05 (w4_10), R4-CA-06, EV-05
// ---------------------------------------------------------------------------

#[test]
fn witness_r4_ca_05_rename_invariance_and_r4_ca_06_matrix() {
    let rep_ind = run_fixture("specs/17-verified-reliability/oracles/fixtures/w4/w4_10_witness_rename_indcca.oven");
    let w_cca_ind = rep_ind
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-21-CCA")
        .expect("3r Feistel emits BRK-21-CCA");
    assert!(!witness_refutes_claim(
        w_cca_ind,
        "PRP(IndCcaFeistel_enc)",
        "chosen-plaintext adversary (CPA, PPT)",
        None
    ));
    assert!(!witness_refutes_claim(
        w_cca_ind,
        "PRP(CleanFeistel_enc)",
        "chosen-plaintext adversary (CPA, PPT)",
        None
    ));
    assert!(!witness_refutes_claim(
        w_cca_ind,
        "IndCcaFeistel is PRP",
        "chosen-plaintext adversary (CPA, PPT)",
        None
    ));

    // 2r Feistel CPA distinguisher (BRK-21).
    let rep_f2 = run_src(
        r#"
fn f2(l, r, F):
  for i in 0..2:
    (l, r) = (r, l xor F(r, i))
  return (l, r)
"#,
    );
    let w_f2 = rep_f2
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-21")
        .expect("2r Feistel emits BRK-21");

    // R4-CA-05: EUF_CMA(PrivacyMac) must NOT be treated as confidentiality.
    assert!(!witness_refutes_claim(w_f2, "EUF_CMA(PrivacyMac)", "PPT", None));
    assert!(!witness_refutes_claim(w_f2, "EUF_CMA(FooMac)", "PPT", None));

    // R4-CA-06: pure Distinguisher must NOT burn OW_CPA, while KeyRecovery & MessageRecovery DO.
    assert!(!witness_refutes_claim(w_f2, "Feistel2 is OW_CPA", "CPA", None));
    assert!(!witness_refutes_claim(w_f2, "OW_CPA(Feistel2)", "CPA", None));

    let mut w_kr = w_f2.clone();
    w_kr.goal = Some(AttackGoal::KeyRecovery);
    w_kr.access_model = Some(AccessModel::KnownPlaintext);
    assert!(witness_refutes_claim(&w_kr, "Feistel2 is OW_CPA", "CPA", None));

    let mut w_mr = w_f2.clone();
    w_mr.goal = Some(AttackGoal::MessageRecovery);
    w_mr.access_model = Some(AccessModel::CiphertextOnly);
    assert!(witness_refutes_claim(&w_mr, "Feistel2 is OW_CPA", "CPA", None));

    // R4-CA-06: unverified witnesses never refute.
    let mut w_unver = w_kr.clone();
    w_unver.reexecuted_verified = false;
    assert!(!witness_refutes_claim(&w_unver, "IND_CPA(Feistel2)", "CPA", None));

    // R4-CA-06: ActiveProtocol blocked under semi-honest / passive-only threat, allowed under malicious.
    let mut w_act = AttackWitness {
        attack_id: "ACT-TEST".to_string(),
        attack_class: "Forgery".to_string(),
        target_name: "proto".to_string(),
        summary: String::new(),
        reexecuted_verified: true,
        trace_steps: vec![],
        recovered_secret: None,
        observed_advantage: Some(1.0),
        claimed_bound: None,
        goal: Some(AttackGoal::Forgery),
        access_model: Some(AccessModel::ActiveProtocol),
        queries: Some(1),
        data_bytes: Some(16),
        repair_recipe: vec![],
        diagnostic: w_f2.diagnostic.clone(),
    };
    assert!(!witness_refutes_claim(&w_act, "proto realizes F", "semi-honest", None));
    assert!(witness_refutes_claim(&w_act, "proto realizes F", "malicious active", None));

    // R4-CA-06: PassiveTranscript KeyRecovery refutes IND-CPA / IND-EAV confidentiality claims.
    w_act.goal = Some(AttackGoal::KeyRecovery);
    w_act.access_model = Some(AccessModel::PassiveTranscript);
    assert!(witness_refutes_claim(&w_act, "IND-CPA(proto)", "passive", None));
    assert!(witness_refutes_claim(&w_act, "IND-EAV(proto)", "passive", None));

    // R4-CA-06: Invalid threat string must not suppress verified CiphertextOnly key recovery,
    // while still refusing ChosenCiphertext against CPA-only PRP.
    assert!(witness_refutes_claim(&w_kr, "IND-CPA(Feistel2)", "not-a-valid-threat!!", None));
    assert!(!witness_refutes_claim(w_cca_ind, "PRP(Feistel3)", "not-passive malicious cca", None));
}

// ---------------------------------------------------------------------------
// 3. proto_falsify: DEEP-AUX-05, DEEP-AUX-09, AUD-CA-01, DEEP-AUX-11, AUD-CA-25/26, R4-CA-09
// ---------------------------------------------------------------------------

#[test]
fn proto_w4_02_identity_cipher_and_xor128_detected() {
    let rep = run_fixture("specs/17-verified-reliability/oracles/fixtures/w4/w4_02_identity_cipher_bypass.oven");
    assert_eq!(rep.verdict, OvenVerdict::Burnt);
    let w = rep
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-23" && w.goal == Some(AttackGoal::MessageRecovery))
        .expect("ClearText identity cipher must produce verified BRK-23 MessageRecovery");
    assert!(w.reexecuted_verified);
    assert_eq!(w.observed_advantage, Some(1.0));
    assert!(witness_refutes_claim(w, "ClearText is IND_CPA", "chosen-plaintext adversary (PPT)", None));
    assert!(witness_refutes_claim(w, "ClearText is IND_EAV", "passive", None));
    assert!(witness_refutes_claim(w, "ClearText is OW_CPA", "CPA", None));

    // 128-bit fixed-key XOR (DEEP-AUX-05).
    let xor128 = r#"
level L1
fn enc_xor128(k: Bits(128), m: Bits(128)) -> Bits(128):
  return m xor k
"#;
    let rep_x = run_src(xor128);
    assert_eq!(rep_x.verdict, OvenVerdict::Burnt);
    let wx = rep_x
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-23")
        .expect("128-bit fixed-key XOR must produce BRK-23");
    assert!(wx.reexecuted_verified);
    assert_eq!(wx.observed_advantage, Some(1.0));
}

#[test]
fn proto_deep_aux_09_alpha_invariance_and_aud_ca_01_scheme_helper_allowlist() {
    let renamed = r#"
level L1
fn toy_enc(material: Bits(8), m: Bits(8)) -> Bits(8):
  return (m xor material) xor 0x5A
"#;
    let swapped = r#"
level L1
fn toy_enc(m: Bits(8), material: Bits(8)) -> Bits(8):
  return (m xor material) xor 0x5A
"#;
    let named_k = r#"
level L1
fn toy_enc(k: Bits(8), m: Bits(8)) -> Bits(8):
  return (m xor k) xor 0x5A
"#;
    for (label, src) in [("renamed", renamed), ("swapped", swapped), ("named_k", named_k)] {
        let rep = run_src(src);
        assert_eq!(rep.verdict, OvenVerdict::Burnt, "{label} must burn");
        assert!(
            rep.witnesses.iter().any(|w| w.attack_id == "BRK-22" && w.reexecuted_verified),
            "{label} must emit verified BRK-22: {:?}",
            rep.witnesses
        );
    }

    // AUD-CA-01: internal helper inside a secure AES-128 scheme must NOT be probed or blamed on the scheme.
    let secure_with_helper = r#"
level L1
scheme SecureAESBlock is BlockCipher:
  fn keygen() -> Byte[16]:
    k <-$ uniform(Byte[16])
    return k
  fn encrypt(pt: Byte[16], key: Byte[16]) -> Byte[16]:
    return AES128.encrypt(pt = pt, key = key)
  fn decrypt(ct: Byte[16], key: Byte[16]) -> Byte[16]:
    return AES128.decrypt(ct = ct, key = key)
  fn feistel_round_helper(l, r, F):
    return (r, l xor F(r, 0))
"#;
    let rep_s = run_src(secure_with_helper);
    assert!(
        rep_s.witnesses.is_empty(),
        "internal scheme helper must not produce witness blaming SecureAESBlock: {:?}",
        rep_s.witnesses
    );
}

#[test]
fn proto_deep_aux_11_three_tuple_ttp_detected() {
    let ttp3 = r#"
level L1
fn ttp_three(m1: Bits(128), m2: Bits(128), m3: Bits(128)):
  pad <-$ Bits(128)
  c1 = m1 xor pad
  c2 = m2 xor pad
  c3 = m3 xor pad
  return (c1, c2, c3)
"#;
    let rep = run_src(ttp3);
    assert_eq!(rep.verdict, OvenVerdict::Burnt);
    let w = rep
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-25" && w.reexecuted_verified)
        .expect("3-tuple three-time pad must emit verified BRK-25");
    assert_eq!(w.observed_advantage, Some(1.0));
}

#[test]
fn proto_aud_ca_25_26_and_r4_ca_09_affine_multipliers() {
    // AUD-CA-25: 1-round Feistel with a 500-iter dead loop must still be caught (not silently skipped).
    let loop_feistel = r#"
level L1
fn f1_loop(l, r, F):
  acc = 0
  for i in 0..500:
    acc = acc + i
  return (r, l xor F(r, 0))
"#;
    let rep_l = run_src(loop_feistel);
    assert_eq!(rep_l.verdict, OvenVerdict::Burnt);
    assert!(
        rep_l.witnesses.iter().any(|w| w.attack_id == "BRK-21"),
        "expected BRK-21 on f1_loop, got: {:?}",
        rep_l.witnesses
    );

    // AUD-CA-26: broken Vigenere guarded by abort must emit W_ATTACK_INCONCLUSIVE (not silent NO WITNESS).
    let abort_vig = r#"
level L1
fn vig_abort(pt, k):
  if len(pt) > 20:
    abort("message too long")
  return [(pt[i] + k[i % |k|]) % 26 | i in 0..|pt|]
"#;
    let rep_a = run_src(abort_vig);
    assert!(
        rep_a.diagnostics.iter().any(|d| d.code == "W_ATTACK_INCONCLUSIVE"),
        "abort-guarded Vigenere must emit W_ATTACK_INCONCLUSIVE, got: {:?}",
        rep_a.diagnostics
    );

    // R4-CA-09: affine cipher with a = 11 (>= 11) must be classified as BRK-23, not BRK-24.
    for a in [11, 15, 17, 19, 21, 23, 25] {
        let src = format!(
            r#"
level L1
fn enc_aff_{a}(m: List(Z(26))) -> List(Z(26)):
  let out = []
  for x in m:
    out = out + [({a} * x + 5) % 26]
  return out
"#
        );
        let rep = run_src(&src);
        assert!(
            rep.witnesses.iter().any(|w| w.attack_id == "BRK-23"),
            "affine multiplier a={a} must be classified as BRK-23 (not BRK-24): {:?}",
            rep.witnesses
        );
    }
}

// ---------------------------------------------------------------------------
// 4. classical: R4-CA-09 (u8 overflow) & AT-07 (measured advantage)
// ---------------------------------------------------------------------------

#[test]
fn classical_r4_ca_09_no_overflow_and_at07_measured_advantages() {
    // All 12 valid invertible affine multipliers mod 26 must be rejected by break_substitution_oracle
    // without panicking in debug mode or misclassifying a >= 11 as general substitution.
    for a in [1u16, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25] {
        let res = break_substitution_oracle(&format!("aff_{a}"), Span::default(), |pt| {
            pt.iter()
                .map(|&ch| b'A' + (((a * ((ch - b'A') as u16) + 5) % 26) as u8))
                .collect()
        });
        assert!(
            res.is_none(),
            "affine cipher a={a} must be rejected by break_substitution_oracle (handled by BRK-19/23)"
        );
    }

    // Raw bytes >= 230 must not overflow u8 in break_caesar_oracle.
    let raw_hi = break_caesar_oracle("high_bytes", Span::default(), |pt| {
        pt.iter().map(|&b| b.wrapping_add(200)).collect()
    });
    assert!(raw_hi.is_none());

    // Genuine non-affine substitution still caught with measured advantage.
    let table: [u8; 26] = [
        2, 5, 1, 8, 25, 0, 14, 3, 20, 7, 11, 19, 4, 24, 16, 9, 22, 6, 12, 23, 10, 17, 13, 18, 21, 15,
    ];
    let ws = break_substitution_oracle("gen_sub", Span::default(), |pt| {
        pt.iter().map(|&ch| b'A' + table[(ch - b'A') as usize]).collect()
    })
    .expect("general substitution must be caught");
    assert_eq!(ws.observed_advantage, Some(1.0));

    // AT-07 measured advantage consistency on Feistel/ECB.
    let rf = |x: u64, i: usize| x.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(i as u64);
    let wf1 = distinguish_feistel_cpa("f1", Span::default(), 1, |l, r| eval_feistel(l, r, 1, rf))
        .expect("1r Feistel");
    assert_eq!(wf1.observed_advantage, Some(1.0));
    let wf3 = distinguish_feistel_cca(
        "f3",
        Span::default(),
        |l, r| eval_feistel(l, r, 3, rf),
        |l, r| {
            let mut x = l;
            let mut y = r;
            for i in (0..3).rev() {
                let prev_r = x;
                let prev_l = y ^ rf(x, i);
                x = prev_l;
                y = prev_r;
            }
            (x, y)
        },
    )
    .expect("3r Feistel CCA");
    assert_eq!(wf3.observed_advantage, Some(1.0));
    let wecb = distinguish_ecb_mode("ecb", Span::default(), 16, |pt| {
        pt.iter().map(|b| b ^ 0xA5).collect()
    })
    .expect("ECB");
    assert_eq!(wecb.observed_advantage, Some(1.0));
}

// ---------------------------------------------------------------------------
// 5. schemes: AUD-CA-3 (W_SCHEME_SHORT_NONCE)
// ---------------------------------------------------------------------------

#[test]
fn schemes_aud_ca_3_short_nonce_warns_and_wide_nonce_clean() {
    let short_sample = r#"
level L1
import std.crypto.AES_GCM
scheme ShortNonceGCM is SymEnc:
  fn keygen() -> Bits(128):
    k <-$ Bits(128)
    return k
  fn encrypt(k: Bits(128), m: Bits(128)):
    n <-$ Bits(8)
    return (n, AES_GCM.encrypt(k, n, "", m))
  fn decrypt(k: Bits(128), c):
    (n, ct_tag) = c
    (ct, tag) = ct_tag
    return AES_GCM.decrypt(k, n, "", ct, tag)
"#;
    assert!(
        scheme_warning_codes(short_sample).contains(&"W_SCHEME_SHORT_NONCE".to_string()),
        "8-bit sampled GCM nonce must emit W_SCHEME_SHORT_NONCE, got: {:?}",
        scheme_warning_codes(short_sample)
    );

    let short_param = r#"
level L1
scheme ShortIvParam is SymEnc:
  fn keygen() -> Byte[16]:
    k <-$ uniform(Byte[16])
    return k
  fn encrypt(k: Byte[16], iv: Bits(1), m: Bytes) -> Bytes:
    return xor_bytes(m, k || iv)
  fn decrypt(k: Byte[16], iv: Bits(1), ct: Bytes) -> Bytes:
    return xor_bytes(ct, k || iv)
"#;
    assert!(
        scheme_warning_codes(short_param).contains(&"W_SCHEME_SHORT_NONCE".to_string()),
        "1-bit IV parameter must emit W_SCHEME_SHORT_NONCE, got: {:?}",
        scheme_warning_codes(short_param)
    );

    let wide_nonce = r#"
level L1
import std.crypto.AES_GCM
scheme WideNonceGCM is SymEnc:
  fn keygen() -> Bits(128):
    k <-$ Bits(128)
    return k
  fn encrypt(k: Bits(128), m: Bits(128)):
    n <-$ Bits(96)
    return (n, AES_GCM.encrypt(k, n, "", m))
  fn decrypt(k: Bits(128), c):
    (n, ct_tag) = c
    (ct, tag) = ct_tag
    return AES_GCM.decrypt(k, n, "", ct, tag)
"#;
    assert!(
        !scheme_warning_codes(wide_nonce).contains(&"W_SCHEME_SHORT_NONCE".to_string()),
        "96-bit GCM nonce must NOT emit W_SCHEME_SHORT_NONCE, got: {:?}",
        scheme_warning_codes(wide_nonce)
    );
}

#[test]
fn proto_falsify_scalar_return_helper_not_inconclusive_while_vigenere_abort_is() {
    // (a) A sequence-to-scalar helper (like caesar.oven's brute_force_find_key) that aborts
    // must NOT be probed as Vigenere/ECB or emit a false W_ATTACK_INCONCLUSIVE.
    let helper_src = r#"
level L1
fn scalar_helper(pt: Z_26[*], ct: Z_26[*]) -> Z_26:
  for k in 0..26:
    if len(pt) == 999:
      return k
  abort("no_key_found")
"#;
    let helper_rep = run_src(helper_src);
    assert!(
        !helper_rep
            .diagnostics
            .iter()
            .any(|d| d.code == "W_ATTACK_INCONCLUSIVE"),
        "scalar-returning helper must not emit W_ATTACK_INCONCLUSIVE: {:?}",
        helper_rep.diagnostics
    );

    // (b) A sequence-to-sequence Vigenere cipher guarded by abort on len(pt) > 20 MUST still
    // emit W_ATTACK_INCONCLUSIVE (AUD-CA-26 intact).
    let vig_abort_src = r#"
level L1
fn guarded_vig(pt: Z_26[*], key: Z_26[*]) -> Z_26[*]:
  if len(pt) > 20:
    abort("length_limit")
  return [ (pt[i] + key[i % len(key)]) % 26 | i in 0..len(pt) ]
"#;
    let vig_rep = run_src(vig_abort_src);
    assert!(
        vig_rep
            .diagnostics
            .iter()
            .any(|d| d.code == "W_ATTACK_INCONCLUSIVE"),
        "abort-guarded Vigenere cipher must still emit W_ATTACK_INCONCLUSIVE (AUD-CA-26): {:?}",
        vig_rep.diagnostics
    );
}

// ---------------------------------------------------------------------------
// 6. Wave W4 Red-Team Regression Tests (Bugs #6, #9, #11, #18, #19)
// ---------------------------------------------------------------------------

#[test]
fn rt_bug06_brk22_no_zero_absorbing_bypass_and_gf_mul_clean() {
    // (a) Weak standalone 2-arg byte cipher returning 0 on k == 0 MUST still be caught by BRK-22.
    let evil_byte = r#"
level L1
fn evil_byte(k: Byte, m: Byte) -> Byte:
  if k == 0:
    return 0
  return (((m * 3 + 7) & 0xFF) xor k) & 0xFF
"#;
    let rep_evil = run_src(evil_byte);
    assert_eq!(rep_evil.verdict, OvenVerdict::Burnt, "evil_byte must burn");
    assert!(
        rep_evil
            .witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-22" && w.reexecuted_verified),
        "evil_byte with k==0->0 must still be caught by BRK-22: {:?}",
        rep_evil.witnesses
    );

    // (b) Weak 8-bit S-box cipher with both k==0->0 and m==0->0 and identity k==1/m==1
    // MUST still be caught by BRK-22 (fails commutativity/distributivity).
    let evil_sbox = r#"
level L1
fn evil_sbox_8bit(k: Bits(8), m: Bits(8)) -> Bits(8):
  if k == 0 or m == 0:
    return 0
  if k == 1:
    return m
  if m == 1:
    return k
  return (((m * 5 + 11) & 0xFF) xor k) & 0xFF
"#;
    let rep_sbox = run_src(evil_sbox);
    assert_eq!(rep_sbox.verdict, OvenVerdict::Burnt, "evil_sbox_8bit must burn");
    assert!(
        rep_sbox
            .witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-22" && w.reexecuted_verified),
        "evil_sbox_8bit must still be caught by BRK-22: {:?}",
        rep_sbox.witnesses
    );

    // (c) Standalone GF(2^8) multiplication (matching lc01_cipher_lab.oven) must NOT false-flag.
    let gf_mul_src = r#"
level L1
fn gf_xtime(a: Byte) -> Byte:
  hi = (a >> 7) & 0x01
  return ((a << 1) & 0xff) xor (if hi == 1 then 0x1b else 0x00)
fn gf_mul(a: Byte, b: Byte) -> Byte:
  p = 0x00:8
  aa = a
  bb = b
  for _ in 0..8:
    if (bb & 0x01) == 1:
      p = p xor aa
    aa = gf_xtime(aa)
    bb = bb >> 1
  return p
"#;
    let rep_gf = run_src(gf_mul_src);
    assert!(
        rep_gf.witnesses.iter().all(|w| w.attack_id != "BRK-22"),
        "genuine GF(2^8) gf_mul must not trigger BRK-22: {:?}",
        rep_gf.witnesses
    );

    // (d) Genuine bitwise AND operator must NOT false-flag.
    let bit_and_src = r#"
level L1
fn mask_and(a: Byte, b: Byte) -> Byte:
  return a & b
"#;
    let rep_and = run_src(bit_and_src);
    assert!(
        rep_and.witnesses.iter().all(|w| w.attack_id != "BRK-22"),
        "genuine bitwise AND must not trigger BRK-22: {:?}",
        rep_and.witnesses
    );
}

#[test]
fn rt_bug09_rational_simplification_and_div_by_zero_fail_closed() {
    // (a) Division by symbolically zero denominator must fail closed (no false E_REDUCTION_FALSIFIED).
    let div_zero = r#"
level L3
theorem t_div_zero
  claim: G0 === G1
  bound: 0
proof:
  G0 ~> G1 by egg | loss: q_H / (q_H - q_H)
  G1 ~> G2 by egg | loss: (q_H - q_H) / (q_H - q_H)
"#;
    let rep_dz = run_src(div_zero);
    assert!(
        rep_dz.diagnostics.iter().all(|d| d.code != "E_REDUCTION_FALSIFIED"),
        "division by zero must fail closed without false E_REDUCTION_FALSIFIED: {:?}",
        rep_dz.diagnostics
    );

    // (b) Common scalar and polynomial factors in rational losses must cancel to 0 cleanly.
    let rat_cancel = r#"
level L3
theorem t_rat_cancel
  claim: G0 === G1
  bound: 0
proof:
  G0 ~> G1 by egg | loss: (2 * q_H) / (2 * q_H + 2) - q_H / (q_H + 1)
  G1 ~> G2 by egg | loss: ((q_H + 1) * a) / ((q_H + 1) * b) - a / b
"#;
    let rep_rc = run_src(rat_cancel);
    assert!(
        rep_rc.diagnostics.iter().all(|d| d.code != "E_REDUCTION_FALSIFIED"),
        "equivalent rational losses must cancel to 0: {:?}",
        rep_rc.diagnostics
    );

    // (c) Genuine non-zero rational loss q_H / (q_H + 1) vs bound: 0 MUST still falsify.
    let rat_nonzero = r#"
level L3
theorem t_rat_nonzero
  claim: G0 === G1
  bound: 0
proof:
  G0 ~> G1 by admit("missing") | loss: q_H / (q_H + 1)
"#;
    let rep_nz = run_src(rat_nonzero);
    assert_eq!(rep_nz.verdict, OvenVerdict::Burnt);
    assert!(
        rep_nz.diagnostics.iter().any(|d| d.code == "E_REDUCTION_FALSIFIED"),
        "non-zero rational loss q_H / (q_H + 1) vs bound 0 must falsify: {:?}",
        rep_nz.diagnostics
    );
}

#[test]
fn rt_bug11_brk21_cca_prp_cca_matrix() {
    let rep = run_fixture("specs/17-verified-reliability/oracles/fixtures/w4/w4_10_witness_rename_indcca.oven");
    let w_cca = rep
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-21-CCA")
        .expect("3r Feistel emits BRK-21-CCA");

    assert!(witness_refutes_claim(w_cca, "PRP_CCA(Feistel3)", "CCA", None));
    assert!(witness_refutes_claim(w_cca, "Feistel3 is PRP_CCA2", "chosen-ciphertext", None));
    assert!(witness_refutes_claim(w_cca, "PRPCCA(Feistel3)", "active", None));
    assert!(witness_refutes_claim(w_cca, "SYM_IND_CCA(Feistel3)", "CCA", None));
    assert!(!witness_refutes_claim(
        w_cca,
        "PRP_CCA(Feistel3)",
        "chosen-plaintext adversary (CPA, PPT)",
        None
    ));
    assert!(!witness_refutes_claim(w_cca, "PRP_CCA(Feistel3)", "CPA", None));
    assert!(!witness_refutes_claim(w_cca, "PRP_CCA(Feistel3)", "passive", None));
    assert!(!witness_refutes_claim(w_cca, "PRP(Feistel3)", "CPA", None));
}

#[test]
fn rt_bug18_dead_nonce_does_not_silence_short_nonce_warning() {
    let dead_wide_nonce = r#"
level L1
scheme DeadWideNonce is SymEnc:
  fn keygen() -> Bits(128):
    k <-$ Bits(128)
    return k
  fn encrypt(k: Bits(128), nonce: Bits(96), m: Bits(128)):
    let _dead = nonce
    r <-$ Bits(8)
    return m xor r
  fn decrypt(k: Bits(128), nonce: Bits(96), c):
    return c
"#;
    assert!(
        scheme_warning_codes(dead_wide_nonce).contains(&"W_SCHEME_SHORT_NONCE".to_string()),
        "dead `let _dead = nonce;` must NOT silence W_SCHEME_SHORT_NONCE, got: {:?}",
        scheme_warning_codes(dead_wide_nonce)
    );

    let live_wide_nonce = r#"
level L1
scheme LiveWideNonce is SymEnc:
  fn keygen() -> Bits(128):
    k <-$ Bits(128)
    return k
  fn encrypt(k: Bits(128), nonce: Bits(96), m: Bits(128)):
    r <-$ Bits(8)
    return (nonce, m xor r)
  fn decrypt(k: Bits(128), nonce: Bits(96), c):
    (n, ct) = c
    return ct
"#;
    assert!(
        !scheme_warning_codes(live_wide_nonce).contains(&"W_SCHEME_SHORT_NONCE".to_string()),
        "live 96-bit nonce flowing into ciphertext must NOT trigger W_SCHEME_SHORT_NONCE, got: {:?}",
        scheme_warning_codes(live_wide_nonce)
    );
}

#[test]
fn rt_bug19_tuple20_two_time_pad_at_indices_17_and_19() {
    let ttp20 = r#"
level L1
fn ttp_twenty(m1: Bits(128), m2: Bits(128)):
  pad <-$ Bits(128)
  c1 = m1 xor pad
  c2 = m2 xor pad
  return (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, c1, 18, c2)
"#;
    let rep = run_src(ttp20);
    assert_eq!(rep.verdict, OvenVerdict::Burnt, "20-tuple TTP at (17, 19) must burn");
    let w = rep
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-25" && w.reexecuted_verified)
        .expect("20-tuple TTP at (17, 19) must emit verified BRK-25");
    assert_eq!(w.observed_advantage, Some(1.0));
}

#[test]
fn w4_post_merge_custom_scheme_method_feistel_tuple_and_otp_precondition() {
    // Fix A: custom-named SymEnc method `caesar_enc` (no canonical `encrypt` in scheme)
    // must still be probed and emit verified BRK-19.
    let b01b = run_fixture("benchmarks/v2/correctness_suite/cases/broken/b01b_caesar_scheme_claim.oven");
    assert_eq!(b01b.verdict, OvenVerdict::Burnt, "b01b must burn via BRK-19");
    assert!(
        b01b.witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-19" && w.reexecuted_verified),
        "b01b must emit verified BRK-19, got {:?}",
        b01b.witnesses
    );

    // Fix B: `gen_vigenere_case(Nat, Nat) -> (Z_26[*], Z_26[*])` must NOT be probed as Feistel
    // or emit a false W_ATTACK_INCONCLUSIVE step-limit warning.
    let gen_src = r#"
level L1
fn gen_vigenere_case(pt_len: Nat, key_len: Nat) -> (Z_26[*], Z_26[*]):
  pt  = [ (i * 5 + 1) % 26 | i in 0..pt_len ]
  key = [ (j * 11 + 7) % 26 | j in 0..key_len ]
  return (pt, key)
"#;
    let gen_rep = run_src(gen_src);
    assert!(
        !gen_rep
            .diagnostics
            .iter()
            .any(|d| d.code == "W_ATTACK_INCONCLUSIVE"),
        "gen_vigenere_case must not emit W_ATTACK_INCONCLUSIVE: {:?}",
        gen_rep.diagnostics
    );

    // Fix C: one-time Vigenere enforcing `|key| >= |pt|` must NOT emit W_ATTACK_INCONCLUSIVE,
    // while an abort-guarded repeating Vigenere (`len(pt) > 20`) still MUST.
    let otp_src = r#"
level L1
fn vigenere_otp_enc(pt: Z_26[*], key: Z_26[*]) -> Z_26[*]:
  verify |key| >= |pt| else abort("otp_key_too_short")
  return [ (pt[i] + key[i]) % 26 | i in 0..|pt| ]
"#;
    let otp_rep = run_src(otp_src);
    assert!(
        !otp_rep
            .diagnostics
            .iter()
            .any(|d| d.code == "W_ATTACK_INCONCLUSIVE"),
        "vigenere_otp_enc with |key|>=|pt| guard must not emit W_ATTACK_INCONCLUSIVE: {:?}",
        otp_rep.diagnostics
    );

    let vig_abort_src = r#"
level L1
fn guarded_vig(pt: Z_26[*], key: Z_26[*]) -> Z_26[*]:
  if len(pt) > 20:
    abort("length_limit")
  return [ (pt[i] + key[i % len(key)]) % 26 | i in 0..len(pt) ]
"#;
    let vig_rep = run_src(vig_abort_src);
    assert!(
        vig_rep
            .diagnostics
            .iter()
            .any(|d| d.code == "W_ATTACK_INCONCLUSIVE"),
        "guarded_vig aborting on len(pt) > 20 must still emit W_ATTACK_INCONCLUSIVE: {:?}",
        vig_rep.diagnostics
    );
}

#[test]
fn rt_w14_08_length_guarded_repeating_vigenere_and_ecb_caught_while_otp_clean() {
    // Repeating period-5 Vigenere hidden behind `if len(key) < len(pt): abort(...)` MUST emit verified BRK-20.
    let dodge_vig_src = r#"
level L1
fn dodge_vig5(pt: Z_26[*], key: Z_26[*]) -> Z_26[*]:
  if len(key) < len(pt):
    abort("need key >= pt")
  return [ (pt[i] + key[i % 5]) % 26 | i in 0..len(pt) ]
"#;
    let dodge_rep = run_src(dodge_vig_src);
    assert!(
        dodge_rep
            .witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-20" && w.reexecuted_verified),
        "dodge_vig5 must emit verified BRK-20, got witnesses={:?} diags={:?}",
        dodge_rep.witnesses,
        dodge_rep.diagnostics
    );

    // Genuine OTP encryption and decryption with `|key| >= |pt|` guard MUST stay completely clean (0 FP).
    let otp_pair_src = r#"
level L1
fn vigenere_otp_enc(pt: Z_26[*], key: Z_26[*]) -> Z_26[*]:
  verify len(key) >= len(pt) else abort("otp_key_too_short")
  return [ (pt[i] + key[i]) % 26 | i in 0..len(pt) ]

fn vigenere_otp_dec(ct: Z_26[*], key: Z_26[*]) -> Z_26[*]:
  verify len(key) >= len(ct) else abort("otp_key_too_short")
  return [ (ct[i] + 26 - key[i]) % 26 | i in 0..len(ct) ]
"#;
    let otp_rep = run_src(otp_pair_src);
    assert!(otp_rep.witnesses.is_empty(), "OTP pair must have 0 witnesses: {:?}", otp_rep.witnesses);
    assert!(
        !otp_rep
            .diagnostics
            .iter()
            .any(|d| d.code == "W_ATTACK_INCONCLUSIVE"),
        "OTP pair must have 0 W_ATTACK_INCONCLUSIVE: {:?}",
        otp_rep.diagnostics
    );

    // Repeating-key ECB-style block cipher hidden behind `if len(key) < len(pt): abort(...)`
    // MUST still emit verified BRK-ECB, while genuine bytewise OTP stays clean.
    let dodge_ecb_src = r#"
level L1
fn dodge_ecb(pt: Bytes, key: Bytes) -> Bytes:
  if len(key) < len(pt):
    abort("need key >= pt")
  return [ pt[i] xor key[i % 16] | i in 0..len(pt) ]

fn genuine_byte_otp(pt: Bytes, key: Bytes) -> Bytes:
  if len(key) < len(pt):
    abort("need key >= pt")
  return [ pt[i] xor key[i] | i in 0..len(pt) ]
"#;
    let ecb_rep = run_src(dodge_ecb_src);
    assert!(
        ecb_rep
            .witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-ECB" && w.target_name == "dodge_ecb" && w.reexecuted_verified),
        "dodge_ecb must emit verified BRK-ECB, got witnesses={:?} diags={:?}",
        ecb_rep.witnesses,
        ecb_rep.diagnostics
    );
    assert!(
        !ecb_rep.witnesses.iter().any(|w| w.target_name == "genuine_byte_otp"),
        "genuine_byte_otp must not emit any witness: {:?}",
        ecb_rep.witnesses
    );
    assert!(
        !ecb_rep
            .diagnostics
            .iter()
            .any(|d| d.code == "W_ATTACK_INCONCLUSIVE"),
        "dodge_ecb + genuine_byte_otp must not emit W_ATTACK_INCONCLUSIVE: {:?}",
        ecb_rep.diagnostics
    );
}

#[test]
fn rt_w14_18_parenthesized_notions_match_bare_notions() {
    let mk = |attack_id: &str, class: &str, goal: AttackGoal, access: AccessModel| {
        AttackWitness {
            attack_id: attack_id.to_string(),
            attack_class: class.to_string(),
            target_name: "S".to_string(),
            summary: format!("synthetic {attack_id}"),
            reexecuted_verified: true,
            trace_steps: vec![],
            recovered_secret: None,
            observed_advantage: Some(1.0),
            claimed_bound: None,
            goal: Some(goal),
            access_model: Some(access),
            queries: Some(1),
            data_bytes: Some(32),
            repair_recipe: vec![],
            diagnostic: proofoven_ir::DiagnosticEnvelope::error(
                "E_CA_ATTACK_VERIFIED",
                OvenVerdict::Burnt,
                Span::new(0, 0, 1, 1),
                format!("synthetic {attack_id}"),
            ),
        }
    };
    let dist_w = mk("BRK-19", "Distinguisher", AttackGoal::Distinguisher, AccessModel::ChosenPlaintext);
    let cca_w = mk("BRK-21-CCA", "KeyRecovery", AttackGoal::KeyRecovery, AccessModel::ChosenCiphertext);

    // Pure CPA distinguisher must NOT refute OW_CPA or (OW_CPA).
    assert_eq!(
        witness_refutes_claim(&dist_w, "S is OW_CPA", "CPA", None),
        witness_refutes_claim(&dist_w, "S is (OW_CPA)", "CPA", None)
    );
    assert!(!witness_refutes_claim(&dist_w, "S is (OW_CPA)", "CPA", None));
    assert!(!witness_refutes_claim(&dist_w, "S is ((OW_CPA))", "CPA", None));

    // CCA break MUST refute both IND_CCA and (IND_CCA).
    assert_eq!(
        witness_refutes_claim(&cca_w, "S is IND_CCA", "CCA", None),
        witness_refutes_claim(&cca_w, "S is (IND_CCA)", "CCA", None)
    );
    assert!(witness_refutes_claim(&cca_w, "S is (IND_CCA)", "CCA", None));

    // Call arguments directly attached to an identifier (`IND_CPA(MyAuthEnc)`) MUST still be stripped
    // so `Auth` inside the scheme name does not trigger authentication matching.
    let auth_w = mk("BRK-FORGE", "Forgery", AttackGoal::Forgery, AccessModel::ActiveProtocol);
    assert!(!witness_refutes_claim(&auth_w, "S is IND_CPA(MyAuthEnc)", "CMA", None));
    assert!(!witness_refutes_claim(&auth_w, "S is (IND_CPA(MyAuthEnc))", "CMA", None));
}

#[test]
fn proto_affine_rejects_degenerate_zero_slope_and_still_breaks_real_affine() {
    let mod_q_src = r#"
level L1
fn mod_q(x: Int, q: Int) -> Int:
  r = x % q
  if r < 0:
    return r + q
  return r
"#;
    let ast = parse(mod_q_src).expect("parse mod_q");
    let compiled = lower_and_check(ast);
    for seed in 1..=10 {
        let rep = run_l1_falsifier_with_options(&compiled.ir, AttackOptions::with_seed(seed));
        assert!(
            rep.witnesses.iter().all(|w| !w.summary.contains("Affine cipher")),
            "mod_q falsely triggered degenerate a=0 Affine cipher witness under seed {seed}: {:?}",
            rep.witnesses
        );
    }

    let real_affine_src = r#"
level L1
fn enc_affine(pt: Int, k: Int) -> Int:
  return (3 * pt + 7) % 18446744073709551616
"#;
    let rep_bad = run_src(real_affine_src);
    assert_eq!(rep_bad.verdict, OvenVerdict::Burnt);
    assert!(
        rep_bad
            .witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-23" && w.summary.contains("Affine cipher") && w.reexecuted_verified),
        "real affine cipher must still be broken by BRK-23: {:?}",
        rep_bad.witnesses
    );
}
