use proofoven_cryptanalysis::classical::{
    break_caesar_oracle, caesar_encrypt, distinguish_ecb_mode, distinguish_feistel_cca,
    distinguish_feistel_cpa, eval_feistel,
};
use proofoven_cryptanalysis::reduction_falsify::{exact_tvd, falsify_finite_bound};
use proofoven_cryptanalysis::witness::NO_ATTACK_VERDICT_LABEL;
use proofoven_cryptanalysis::{
    attack_summary, run_l1_falsifier, witness_refutes_claim, AccessModel, AttackGoal,
};
use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_syntax::{parse, Span};

fn compile_l1(src: &str) -> proofoven_cryptanalysis::AnalysisReport {
    let ast = parse(src).unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let compiled = lower_and_check(ast);
    run_l1_falsifier(&compiled.ir)
}

fn has_code(report: &proofoven_cryptanalysis::AnalysisReport, code: &str) -> bool {
    report.diagnostics.iter().any(|d| d.code == code)
}

// ---------------------------------------------------------------------------
// 1. Classical Cryptanalysis Breakers (BRK-19, BRK-20, BRK-21, BRK-ECB)
// ---------------------------------------------------------------------------

#[test]
fn caesar_breaks_all_26_keys_and_verifies_decryption() {
    for k in 0u8..26 {
        // Oracle recovery
        let w_oracle = break_caesar_oracle("caesar_oracle", Span::default(), |pt| {
            caesar_encrypt(pt, k)
        })
        .unwrap_or_else(|| panic!("failed to break Caesar oracle for shift k={k}"));

        assert_eq!(w_oracle.attack_id, "BRK-19");
        assert_eq!(w_oracle.attack_class, "KeyRecovery");
        assert!(w_oracle.reexecuted_verified);
        assert_eq!(w_oracle.recovered_secret.as_deref(), Some(format!("shift={k}").as_str()));
        assert_eq!(w_oracle.diagnostic.code, "E_CA_ATTACK_VERIFIED");
        assert_eq!(w_oracle.diagnostic.verdict_impact, OvenVerdict::Burnt);
    }
}

#[test]
fn feistel_distinguisher_breaks_1r_2r_and_spares_3r_4r() {
    let round_fn = |x: u64, i: usize| -> u64 {
        x.wrapping_mul(0x9E37_79B9_7F4A_7C15)
            .rotate_left(((i as u32) * 11 + 7) % 64)
            ^ (i as u64).wrapping_mul(0x517C_C1B7_2722_0A95)
    };

    // 1-round: broken with Adv = 1.0
    let w1 = distinguish_feistel_cpa("feistel_1r", Span::default(), 1, |l, r| {
        eval_feistel(l, r, 1, round_fn)
    })
    .expect("1-round Feistel must be distinguished");
    assert_eq!(w1.attack_id, "BRK-21");
    assert_eq!(w1.attack_class, "Distinguisher");
    assert!(w1.reexecuted_verified);
    assert_eq!(w1.observed_advantage, Some(1.0));

    // 2-round: broken with Adv = 1.0
    let w2 = distinguish_feistel_cpa("feistel_2r", Span::default(), 2, |l, r| {
        eval_feistel(l, r, 2, round_fn)
    })
    .expect("2-round Feistel must be distinguished");
    assert_eq!(w2.attack_id, "BRK-21");
    assert_eq!(w2.attack_class, "Distinguisher");
    assert!(w2.reexecuted_verified);
    assert_eq!(w2.observed_advantage, Some(1.0));

    // 3-round & 4-round Luby-Rackoff: NO false positive!
    let w3 = distinguish_feistel_cpa("feistel_3r", Span::default(), 3, |l, r| {
        eval_feistel(l, r, 3, round_fn)
    });
    assert!(w3.is_none(), "3-round Feistel must not be false-flagged");

    let w4 = distinguish_feistel_cpa("feistel_4r", Span::default(), 4, |l, r| {
        eval_feistel(l, r, 4, round_fn)
    });
    assert!(w4.is_none(), "4-round Feistel must not be false-flagged");
}

#[test]
fn ecb_distinguisher_detects_ecb_and_spares_cbc() {
    let block_enc = |blk: &[u8]| -> Vec<u8> {
        blk.iter().enumerate().map(|(i, &b)| b.wrapping_add(13) ^ (i as u8 * 7 + 0x55)).collect()
    };

    let w_ecb = distinguish_ecb_mode("toy_ecb", Span::default(), 16, |pt| {
        pt.chunks(16).flat_map(block_enc).collect()
    })
    .expect("ECB must be detected");
    assert_eq!(w_ecb.attack_id, "BRK-ECB");
    assert!(w_ecb.reexecuted_verified);
    assert_eq!(w_ecb.observed_advantage, Some(1.0));

    // Simple CBC-like chaining should NOT be flagged as ECB.
    let w_cbc = distinguish_ecb_mode("toy_cbc", Span::default(), 16, |pt| {
        let mut prev = vec![0x33u8; 16];
        let mut out = Vec::with_capacity(pt.len());
        for blk in pt.chunks(16) {
            let xored: Vec<u8> = blk.iter().zip(&prev).map(|(&a, &b)| a ^ b).collect();
            let c = block_enc(&xored);
            prev = c.clone();
            out.extend(c);
        }
        out
    });
    assert!(w_cbc.is_none(), "CBC must not be false-flagged as ECB");
}

// ---------------------------------------------------------------------------
// 2. Protocol & ZKP Falsification on Parsed `.oven` Specs
// ---------------------------------------------------------------------------

#[test]
fn non_replay_resistant_multi_round_psica_emits_replay_burnt() {
    let src = r#"
protocol PSI_CA_NoReplay:
  state: acc = 0
  round r in 1..=delta:
    L: (C_r, pi_L) <-$ enc(X_r)
    L -> S: (r, C_r, pi_L)
    S: verify ZKP.verify("l", (r, C_r), pi_L) else abort("bad_zkp")
       acc = acc + C_r
    S -> L: (r, acc)
"#;
    let report = compile_l1(src);
    assert_eq!(report.verdict, OvenVerdict::NoClaims);
    assert!(has_code(&report, "W_HEURISTIC_FINDING"));
    let w = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "PROTO-REPLAY")
        .expect("missing PROTO-REPLAY suspected witness");
    assert!(
        !w.reexecuted_verified,
        "static suspected finding must honestly report reexecuted_verified == false"
    );
    assert_eq!(w.diagnostic.code, "W_HEURISTIC_FINDING");
    assert_eq!(w.diagnostic.severity, proofoven_ir::Severity::Warning);
    assert!(w.summary.contains("no structural round-freshness guard"));
    assert_eq!(w.attack_class, "Replay");
    assert!(!has_code(&report, "E_PROOF_SIM_FAIL"));
    assert!(!has_code(&report, "E_ZK_WITNESS_MISSING"));
}

#[test]
fn missing_zkp_vfy_psica_draft_emits_zk_witness_missing_burnt() {
    let src = r#"
protocol PSI_CA_MissingZkp:
  state: last_round = 0, acc = 0
  round r in 1..=delta:
    L: (C_r, pi_L) <-$ enc(X_r)
    L -> S: (r, C_r, pi_L)
    S: verify r == last_round + 1 else abort("replay")
       acc = acc + C_r
       last_round = r
    S -> L: (r, acc)
"#;
    let report = compile_l1(src);
    assert_eq!(report.verdict, OvenVerdict::NoClaims);
    assert!(has_code(&report, "W_HEURISTIC_FINDING"));
    assert!(!has_code(&report, "E_PROOF_SIM_FAIL"));
    assert!(!has_code(&report, "E_PROTO_REPLAY_FOUND"));
    let w = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "PROTO-MISSING-ZKP")
        .expect("missing PROTO-MISSING-ZKP suspected witness");
    assert!(!w.reexecuted_verified);
    assert_eq!(w.diagnostic.code, "W_HEURISTIC_FINDING");
    assert_eq!(w.attack_class, "Forgery");
    assert!(w.summary.contains("without a dominating cryptographic verification"));
}

#[test]
fn weak_fiat_shamir_schnorr_emits_frozen_heart_burnt() {
    let src = r#"
fn schnorr_fs_weak(sk, pk, g):
  r <-$ Z_q
  A = g^r
  c = H(A)
  z = r + c * sk
  return (A, c, z)
"#;
    let report = compile_l1(src);
    assert_eq!(report.verdict, OvenVerdict::NoClaims);
    assert!(has_code(&report, "W_HEURISTIC_FINDING"));
    let w = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "PROTO-FROZEN-HEART")
        .expect("missing PROTO-FROZEN-HEART suspected witness");
    assert!(!w.reexecuted_verified);
    assert_eq!(w.diagnostic.code, "W_HEURISTIC_FINDING");
    assert!(w.summary.contains("Weak Fiat-Shamir"));
    assert!(w.summary.contains("omits"));
}

#[test]
fn strong_fiat_shamir_schnorr_is_not_flagged() {
    let src = r#"
fn schnorr_fs_strong(sk, pk, stmt, g):
  r <-$ Z_q
  A = g^r
  c = H(pk, stmt, A)
  z = r + c * sk
  return (A, c, z)
"#;
    let report = compile_l1(src);
    assert!(!has_code(&report, "E_FS_WEAK_TRANSCRIPT"));
    assert!(report.witnesses.is_empty());
}

#[test]
fn nonce_sampled_outside_loop_and_duplicate_coins_emit_nonce_reuse_burnt() {
    let src_loop = r#"
protocol BadNonceLoop:
  state: last_round = 0
  P: r <-$ Z_q
  round i in 1..=delta:
    P: verify i == last_round + 1 else abort("replay")
       A = g^r
       last_round = i
    P -> V: A
"#;
    let report_loop = compile_l1(src_loop);
    assert_eq!(report_loop.verdict, OvenVerdict::NoClaims);
    assert!(has_code(&report_loop, "W_HEURISTIC_FINDING"));
    let w = report_loop
        .witnesses
        .iter()
        .find(|w| w.attack_id == "NONCE-REUSE")
        .expect("missing NONCE-REUSE suspected witness");
    assert!(!w.reexecuted_verified);
    assert_eq!(w.diagnostic.code, "W_HEURISTIC_FINDING");

    let src_coins = r#"
scenario "dup_coins" for DummyProto:
  inputs:
    L.coins("zkp_nonce", round = 2) = 0x0000_0001
    L.coins("zkp_nonce", round = 3) = 0x0000_0001
  parties: L, S
  step round 1
"#;
    let report_coins = compile_l1(src_coins);
    assert_eq!(report_coins.verdict, OvenVerdict::NoClaims);
    assert!(has_code(&report_coins, "W_HEURISTIC_FINDING"));
    assert!(report_coins
        .witnesses
        .iter()
        .any(|w| w.attack_id == "NONCE-REUSE" && !w.reexecuted_verified));
}

// ---------------------------------------------------------------------------
// 3. Finite-Domain Exact-Rational Reduction Falsifier (1/4 guessing bug)
// ---------------------------------------------------------------------------

#[test]
fn exact_rational_reduction_falsifier_catches_quarter_gt_zero() {
    // Real = (1/2, 1/4, 1/4, 0), Ideal = (1/4, 1/4, 1/4, 1/4) => exact TVD = 1/4.
    let dist_real = [(1u64, 2u64), (1, 4), (1, 4), (0, 1)];
    let dist_ideal = [(1u64, 4u64), (1, 4), (1, 4), (1, 4)];
    assert_eq!(exact_tvd(&dist_real, &dist_ideal), Some((1, 4)));

    let w = falsify_finite_bound(0, 1, &dist_real, &dist_ideal)
        .expect("TVD 1/4 > 0 must yield verified counterexample");
    assert!(w.reexecuted_verified);
    assert_eq!(w.attack_class, "ReductionCounterexample");
    assert_eq!(w.observed_advantage, Some(0.25));
    assert_eq!(w.claimed_bound, Some(0.0));
    assert_eq!(w.diagnostic.code, "E_REDUCTION_FALSIFIED");

    // Claiming 1/4 is NOT violated by TVD = 1/4 (strict inequality).
    assert!(falsify_finite_bound(1, 4, &dist_real, &dist_ideal).is_none());

    // Exact rational comparison catches 1/3 > 333333/1000000 with zero float error.
    let r_third = [(1u64, 3u64), (2, 3)];
    let r_zero = [(0u64, 1u64), (1, 1)];
    let w_exact = falsify_finite_bound(333_333, 1_000_000, &r_third, &r_zero)
        .expect("1/3 > 0.333333 must be caught exactly");
    assert!(w_exact.reexecuted_verified);

    // Parsed theorem triggering canonical 1/4 unconditioned guessing bug:
    let src = r#"
theorem psi_ca_prop_a2_guess
  claim: Adv_Guess(A) == 0
  bound: 0
proof:
  Real ~> H1 by bad_event(guess) | loss: 1/4
"#;
    let report = compile_l1(src);
    assert_eq!(report.verdict, OvenVerdict::Burnt);
    assert!(has_code(&report, "E_REDUCTION_FALSIFIED"));
    let wt = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "RED-PSI-QUARTER")
        .expect("expected RED-PSI-QUARTER witness");
    assert!(wt.reexecuted_verified);
    assert_eq!(wt.observed_advantage, Some(0.25));
}

// ---------------------------------------------------------------------------
// 4. Clean Hardened PSI_CA -> Zero Witnesses + Epistemic Horizon Receipt
// ---------------------------------------------------------------------------

#[test]
fn hardened_psi_ca_clean_with_epistemic_horizon_receipt() {
    let src = r#"
level L3
module PSI_CA_Suite(secparam lambda = 128, delta, m_max):
  protocol PSI_CA(ZKP: SigmaBullets)
    realizes F_PSI_CA
    requires ZKP.KnowledgeSoundness, ZKP.HVZK
    assuming DDH(G), DLOG(G)
    threat   malicious static (1-of-2, PPT)
    oracles  H: ROM("psi_ca/w")
  :
    enc = ElGamal.ThresholdExp(G, 2-of-2)
    state: last_round = 0, acc = enc.zero()

    round r in 1..=delta:
      L: (C_r, wit) <-$ enc.encrypt_batch(pk, X_r)
         pi_L       <-$ ZKP.prove("psi_ca/l", (r, C_r), wit)
      L -> S: (r, C_r, pi_L)

      S: verify r == last_round + 1                      else abort("replay")
         verify ZKP.verify("psi_ca/l", (r, C_r), pi_L)   else abort("bad_zkp_l")
         w = H(r, C_r)
         acc = enc.hom_add(acc, enc.rerand_mul(pk, C_r, w))
         last_round = r
         (d_r, pi_S) <-$ enc.partial_dec_with_proof(sk_s, acc)
      S -> L: (r, d_r, pi_S)

      L: verify ZKP.verify("psi_ca/s", (r, d_r), pi_S)   else abort("bad_zkp_s")
         output RoundCard(r, enc.combine_dlog_small(sk_l, d_r, m_max))

  theorem psi_ca_malicious_security
    requires ZKP.KnowledgeSoundness, ZKP.HVZK
    assuming DDH(G), DLOG(G)
    threat   malicious static (1-of-2, PPT) in ROM(H)
    claim:   PSI_CA realizes F_PSI_CA
    bound:   delta * Adv(DDH(G)) + 2 * Adv(DLOG(G)) + (q_H + delta)^2 / 2^lambda
  proof:
    case corrupt(L) using Sim_L:
      Real(PSI_CA)
        ~> H1           by egg (rw_ro_lazy_eager)
        ~> H2           by reduce ZKP.KnowledgeSoundness using Extract_L | loss: Adv(DLOG(G))
        ~> H3           by bad_event(bad_coll) using ro_collision_bound  | loss: (q_H + delta)^2 / 2^(lambda + 1)
        ~> Ideal(Sim_L) by hybrid r in 1..=delta using single_round_ddh  | loss: delta * Adv(DDH(G))
"#;
    let report = compile_l1(src);
    assert!(
        report.witnesses.is_empty(),
        "hardened PSI_CA must have zero false-positive witnesses: {:?}",
        report.witnesses
    );
    assert_eq!(report.verdict, OvenVerdict::Underbaked);
    assert_eq!(report.horizon.verdict_label, NO_ATTACK_VERDICT_LABEL);
    assert!(!report.horizon.verdict_label.to_lowercase().contains("secure"));
    assert!(!report.horizon.searched_attacks.is_empty());
    assert!(!report.horizon.unmodeled_classes.is_empty());

    let text = attack_summary(&report);
    assert!(text.contains(NO_ATTACK_VERDICT_LABEL));
    assert!(!text.to_lowercase().contains("secure"));
}

#[test]
fn weak_ciphers_in_oven_source_trigger_automatic_verified_witnesses() {
    let src = r#"
fn caesar_enc(msg, k):
  return [(ch + k) % 26 | ch in msg]

fn vigenere_enc(msg, key):
  return [(msg[i] + key[i % |key|]) % 26 | i in 0..|msg|]

fn feistel_2r(l, r, F):
  for i in 0..2:
    (l, r) = (r, l xor F(r, i))
  return (l, r)

fn feistel_4r(l, r, F):
  for i in 0..4:
    (l, r) = (r, l xor F(r, i))
  return (l, r)

fn toy_ecb_encrypt(pt, k):
  return AES128.encrypt(pt = pt[0..16], key = k) || AES128.encrypt(pt = pt[16..32], key = k)
"#;
    let report = compile_l1(src);
    assert_eq!(report.verdict, OvenVerdict::Burnt);

    let w_caesar = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-19" && w.target_name == "caesar_enc")
        .expect("caesar_enc must produce BRK-19");
    assert!(w_caesar.reexecuted_verified);
    assert_eq!(w_caesar.goal, Some(AttackGoal::KeyRecovery));
    assert_eq!(w_caesar.access_model, Some(AccessModel::KnownPlaintext));
    assert_eq!(w_caesar.queries, Some(1));
    assert_eq!(w_caesar.observed_advantage, Some(1.0));
    assert_eq!(w_caesar.claimed_bound, None);
    assert!(w_caesar
        .recovered_secret
        .as_deref()
        .is_some_and(|s| s.starts_with("shift=") && s != "shift=0"));

    let w_vig = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-20" && w.target_name == "vigenere_enc")
        .expect("vigenere_enc must produce BRK-20");
    assert!(w_vig.reexecuted_verified);
    assert_eq!(w_vig.goal, Some(AttackGoal::KeyRecovery));
    assert_eq!(w_vig.access_model, Some(AccessModel::ChosenPlaintext));
    assert_eq!(w_vig.queries, Some(1));
    assert!(w_vig.data_bytes.is_some_and(|b| b > 0));
    assert_eq!(w_vig.observed_advantage, Some(1.0));
    assert_eq!(w_vig.claimed_bound, None);
    assert!(w_vig.recovered_secret.as_deref().is_some_and(|s| !s.is_empty()));

    let w_f2 = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-21" && w.target_name == "feistel_2r")
        .expect("feistel_2r must produce BRK-21");
    assert!(w_f2.reexecuted_verified);
    assert_eq!(w_f2.goal, Some(AttackGoal::Distinguisher));
    assert_eq!(w_f2.access_model, Some(AccessModel::ChosenPlaintext));
    assert_eq!(w_f2.queries, Some(2));
    assert_eq!(w_f2.observed_advantage, Some(1.0));
    assert_eq!(w_f2.claimed_bound, None);

    assert!(!report.witnesses.iter().any(|w| w.target_name == "feistel_4r"));

    let w_ecb = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-ECB" && w.target_name == "toy_ecb_encrypt")
        .expect("toy_ecb_encrypt must produce BRK-ECB");
    assert!(w_ecb.reexecuted_verified);
    assert_eq!(w_ecb.goal, Some(AttackGoal::Distinguisher));
    assert_eq!(w_ecb.access_model, Some(AccessModel::ChosenPlaintext));
    assert_eq!(w_ecb.queries, Some(1));
    assert_eq!(w_ecb.data_bytes, Some(32));
    assert_eq!(w_ecb.observed_advantage, Some(1.0));
    assert_eq!(w_ecb.claimed_bound, None);

    let summary_text = attack_summary(&report);
    assert!(summary_text.contains("Goal:"));
    assert!(summary_text.contains("Access:"));
    assert!(summary_text.contains("Queries:"));
    assert!(summary_text.contains("Verified: yes"));
}

#[test]
fn unnamed_weak_ciphers_broken_by_actual_evaluation() {
    let src = r#"
fn mystery_a(msg, k):
  return [(ch + 7) % 26 | ch in msg]

fn mystery_a_keyed(msg, k):
  return [(ch + k) % 26 | ch in msg]

fn mystery_a_fixed(msg):
  return [(ch + 11) % 26 | ch in msg]

fn mystery_b(msg, key):
  return [(msg[i] + key[i % |key|]) % 26 | i in 0..|msg|]

fn mystery_c(l, r, F):
  for i in 0..1:
    (l, r) = (r, l xor F(r, i))
  return (l, r)

fn mystery_d(l, r, F):
  for i in 0..2:
    (l, r) = (r, l xor F(r, i))
  return (l, r)

fn mystery_e(pt, k):
  return AES128.encrypt(pt = pt[0..16], key = k) || AES128.encrypt(pt = pt[16..32], key = k)
"#;
    let report = compile_l1(src);
    assert_eq!(report.verdict, OvenVerdict::Burnt);

    assert!(report.witnesses.iter().any(|w| w.attack_id == "BRK-19"
        && w.target_name == "mystery_a"
        && w.recovered_secret.as_deref() == Some("shift=7")
        && w.reexecuted_verified
        && w.claimed_bound.is_none()));
    assert!(report.witnesses.iter().any(|w| w.attack_id == "BRK-19"
        && w.target_name == "mystery_a_keyed"
        && w.recovered_secret.as_deref().is_some_and(|s| s.starts_with("shift=") && s != "shift=0")
        && w.reexecuted_verified
        && w.claimed_bound.is_none()));
    assert!(report.witnesses.iter().any(|w| w.attack_id == "BRK-19"
        && w.target_name == "mystery_a_fixed"
        && w.recovered_secret.as_deref() == Some("shift=11")
        && w.reexecuted_verified
        && w.claimed_bound.is_none()));
    assert!(report.witnesses.iter().any(|w| w.attack_id == "BRK-20"
        && w.target_name == "mystery_b"
        && w.recovered_secret.as_deref().is_some_and(|s| !s.is_empty())
        && w.goal == Some(AttackGoal::KeyRecovery)
        && w.access_model == Some(AccessModel::ChosenPlaintext)
        && w.queries == Some(1)
        && w.reexecuted_verified
        && w.claimed_bound.is_none()));
    assert!(report.witnesses.iter().any(|w| w.attack_id == "BRK-21"
        && w.target_name == "mystery_c"
        && w.queries == Some(1)
        && w.access_model == Some(AccessModel::ChosenPlaintext)
        && w.reexecuted_verified
        && w.claimed_bound.is_none()));
    assert!(report.witnesses.iter().any(|w| w.attack_id == "BRK-21"
        && w.target_name == "mystery_d"
        && w.queries == Some(2)
        && w.access_model == Some(AccessModel::ChosenPlaintext)
        && w.reexecuted_verified
        && w.claimed_bound.is_none()));
    assert!(report.witnesses.iter().any(|w| w.attack_id == "BRK-ECB"
        && w.target_name == "mystery_e"
        && w.queries == Some(1)
        && w.access_model == Some(AccessModel::ChosenPlaintext)
        && w.reexecuted_verified
        && w.claimed_bound.is_none()));
    assert!(report.witnesses.iter().all(|w| w.reexecuted_verified && w.claimed_bound.is_none()));
}

#[test]
fn kerckhoffs_sound_functions_with_scary_names_have_zero_false_positives() {
    let src = r#"
fn caesar_enc(pt, k):
  return SHA256(pt, k)

fn vigenere_enc(pt, k):
  return SHA256(pt, k)

fn feistel_2r(l, r, F):
  return (SHA256(l, r)[0..8], SHA256(r, l)[0..8])

fn aes_ecb_encrypt(pt, k):
  return SHA256(pt, k)
"#;
    let report = compile_l1(src);
    assert!(
        report.witnesses.is_empty(),
        "Kerckhoffs' principle violated: sound functions with scary names produced witnesses: {:?}",
        report.witnesses
    );
}

#[test]
fn kerckhoffs_one_time_vigenere_named_enc_has_zero_false_positives() {
    let src = r#"
fn enc(pt, key):
  verify |key| >= |pt| else abort("otp_key_too_short")
  return [(pt[i] + key[i]) % 26 | i in 0..|pt|]

fn vigenere_enc(pt, key):
  verify |key| >= |pt| else abort("otp_key_too_short")
  return [(pt[i] + key[i]) % 26 | i in 0..|pt|]
"#;
    let report = compile_l1(src);
    assert!(
        report.witnesses.is_empty(),
        "One-time Vigenere enforcing |key| >= |pt| must produce 0 witnesses regardless of name: {:?}",
        report.witnesses
    );
}

#[test]
fn feistel_3r_cca_distinguisher_vs_cpa_prp_and_4r_clean() {
    let src_3r = r#"
fn feistel_3r_enc(l, r, F):
  for i in 0..3:
    (l, r) = (r, l xor F(r, i))
  return (l, r)

fn feistel_3r_dec(l, r, F):
  for step in 0..3:
    i = 2 - step
    (l, r) = (r xor F(l, i), l)
  return (l, r)
"#;
    let rep_3r = compile_l1(src_3r);
    assert_eq!(rep_3r.verdict, OvenVerdict::Burnt);
    assert!(
        !rep_3r.witnesses.iter().any(|w| w.attack_id == "BRK-21"),
        "3-round Feistel must NOT trigger CPA BRK-21: {:?}",
        rep_3r.witnesses
    );
    let w_cca = rep_3r
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-21-CCA")
        .expect("3-round Feistel enc+dec pair must produce BRK-21-CCA");
    assert_eq!(w_cca.target_name, "feistel_3r_enc");
    assert!(w_cca.reexecuted_verified);
    assert_eq!(w_cca.goal, Some(AttackGoal::Distinguisher));
    assert_eq!(w_cca.access_model, Some(AccessModel::ChosenCiphertext));
    assert_eq!(w_cca.queries, Some(3));
    assert_eq!(w_cca.observed_advantage, Some(1.0));
    assert_eq!(w_cca.claimed_bound, None);

    // Threat-model soundness: CCA attack does NOT refute CPA / PRP, DOES refute CCA / SPRP.
    assert!(!witness_refutes_claim(w_cca, "feistel_3r is PRP", "CPA", None));
    assert!(!witness_refutes_claim(w_cca, "IND-CPA(feistel_3r)", "chosen-plaintext", None));
    assert!(!witness_refutes_claim(w_cca, "IND-EAV(feistel_3r)", "passive", None));
    assert!(witness_refutes_claim(w_cca, "feistel_3r is SPRP", "CCA", None));
    assert!(witness_refutes_claim(w_cca, "IND-CCA2(feistel_3r)", "active", None));
    assert!(!witness_refutes_claim(w_cca, "feistel_3r is SPRP", "CCA", Some(1.0)));

    // Also test `(F, block, rkeys)` signature with renamed functions (zero name hints).
    let src_3r_tuple = r#"
module Box3:
  fn alpha_fwd(F, block, rkeys):
    (l, r) = block
    for i in 0..3:
      (l, r) = (r, l xor F(r, rkeys[i]))
    return (l, r)

  fn alpha_inv(F, block, rkeys):
    (l, r) = block
    for step in 0..3:
      i = 2 - step
      (l, r) = (r xor F(l, rkeys[i]), l)
    return (l, r)
"#;
    let rep_3r_tuple = compile_l1(src_3r_tuple);
    assert_eq!(rep_3r_tuple.witnesses.len(), 1);
    assert_eq!(rep_3r_tuple.witnesses[0].attack_id, "BRK-21-CCA");
    assert_eq!(rep_3r_tuple.witnesses[0].target_name, "alpha_fwd");
    assert!(rep_3r_tuple.witnesses[0].reexecuted_verified);

    // 4-round Feistel enc+dec MUST produce 0 witnesses!
    let src_4r = r#"
fn feistel_4r_enc(l, r, F):
  for i in 0..4:
    (l, r) = (r, l xor F(r, i))
  return (l, r)

fn feistel_4r_dec(l, r, F):
  for step in 0..4:
    i = 3 - step
    (l, r) = (r xor F(l, i), l)
  return (l, r)

fn feistel_4r_rkeys_enc(F, block, rkeys):
  (l, r) = block
  for i in 0..4:
    (l, r) = (r, l xor F(r, rkeys[i]))
  return (l, r)

fn feistel_4r_rkeys_dec(F, block, rkeys):
  (l, r) = block
  for step in 0..4:
    i = 3 - step
    (l, r) = (r xor F(l, rkeys[i]), l)
  return (l, r)
"#;
    let rep_4r = compile_l1(src_4r);
    assert!(
        rep_4r.witnesses.is_empty(),
        "4-round Feistel must produce 0 witnesses: {:?}",
        rep_4r.witnesses
    );

    // Direct classical::distinguish_feistel_cca unit check (breaks 3r, spares 4r).
    let round_fn = |x: u64, i: usize| -> u64 {
        x.wrapping_mul(0x9E37_79B9_7F4A_7C15)
            .rotate_left(((i as u32) * 11 + 7) % 64)
            ^ (i as u64).wrapping_mul(0x517C_C1B7_2722_0A95)
    };
    let eval_feistel_dec = |mut l: u64, mut r: u64, rounds: usize| -> (u64, u64) {
        for step in 0..rounds {
            let i = rounds - 1 - step;
            let prev_r = l;
            let prev_l = r ^ round_fn(l, i);
            l = prev_l;
            r = prev_r;
        }
        (l, r)
    };
    let w3_cca = distinguish_feistel_cca(
        "feistel_3r_direct",
        Span::default(),
        |l, r| eval_feistel(l, r, 3, round_fn),
        |l, r| eval_feistel_dec(l, r, 3),
    )
    .expect("direct 3-round Feistel CCA distinguisher must fire");
    assert_eq!(w3_cca.attack_id, "BRK-21-CCA");
    assert_eq!(w3_cca.access_model, Some(AccessModel::ChosenCiphertext));
    assert_eq!(w3_cca.queries, Some(3));
    assert!(distinguish_feistel_cca(
        "feistel_4r_direct",
        Span::default(),
        |l, r| eval_feistel(l, r, 4, round_fn),
        |l, r| eval_feistel_dec(l, r, 4),
    )
    .is_none());
}

#[test]
fn decrypt_helpers_and_scalar_helpers_are_not_false_flagged() {
    let src = r#"
fn shift_char(c: Z_26, k: Z_26) -> Z_26:
  (c + k) % 26

fn caesar_enc(pt: Z_26[*], k: Z_26) -> Z_26[*]:
  [ shift_char(c, k) | c in pt ]

fn caesar_dec(ct: Z_26[*], k: Z_26) -> Z_26[*]:
  [ ((c - k) + 26) % 26 | c in ct ]

fn vigenere_enc(pt: Z_26[*], key: Z_26[*]) -> Z_26[*]:
  [ (pt[i] + key[i % |key|]) % 26 | i in 0..|pt| ]

fn vigenere_dec(ct: Z_26[*], key: Z_26[*]) -> Z_26[*]:
  [ (ct[i] + 26 - (key[i % |key|] % 26)) % 26 | i in 0..|ct| ]
"#;
    let report = compile_l1(src);
    let targets: Vec<(&str, &str)> = report
        .witnesses
        .iter()
        .map(|w| (w.attack_id.as_str(), w.target_name.as_str()))
        .collect();
    assert_eq!(
        targets,
        vec![("BRK-19", "caesar_enc"), ("BRK-20", "vigenere_enc")],
        "expected only encryptors to be flagged (skipping shift_char, caesar_dec, vigenere_dec)"
    );
}

#[test]
fn no_claims_verdict_and_witness_refutes_claim_matrix() {
    assert_eq!(OvenVerdict::NoClaims.label(), "○ NO CLAIMS");
    assert_eq!(OvenVerdict::NoClaims.exit_code(false), 0);
    assert_eq!(OvenVerdict::NoClaims.exit_code(true), 2);

    let rep = compile_l1(
        r#"
fn f1(l, r, F):
  for i in 0..1:
    (l, r) = (r, l xor F(r, i))
  return (l, r)

fn f2(l, r, F):
  for i in 0..2:
    (l, r) = (r, l xor F(r, i))
  return (l, r)

fn vig(pt, k):
  return [(pt[i] + k[i % |k|]) % 26 | i in 0..|pt|]
"#,
    );
    let w1 = rep.witnesses.iter().find(|w| w.target_name == "f1").unwrap();
    let w2 = rep.witnesses.iter().find(|w| w.target_name == "f2").unwrap();
    let wv = rep.witnesses.iter().find(|w| w.target_name == "vig").unwrap();

    // 1-query CPA distinguisher refutes IND-EAV as well as IND-CPA / PRP / SPRP.
    assert!(witness_refutes_claim(w1, "IND-EAV(f1)", "passive", None));
    assert!(witness_refutes_claim(w1, "f1 is PRP", "CPA", None));

    // 2-query CPA distinguisher refutes CPA/PRP/SPRP, NOT purely passive/EAV.
    assert!(!witness_refutes_claim(w2, "IND-EAV(f2)", "passive", None));
    assert!(witness_refutes_claim(w2, "f2 is PRP", "CPA", None));
    assert!(witness_refutes_claim(w2, "f2 is SPRP", "CCA", None));

    // KeyRecovery (even under CPA) refutes EAV, CPA, CCA, PRP, SPRP.
    assert!(witness_refutes_claim(wv, "IND-EAV(vig)", "passive", None));
    assert!(witness_refutes_claim(wv, "IND-CPA(vig)", "cpa", None));
    assert!(witness_refutes_claim(wv, "IND-CCA(vig)", "cca", None));

    // Advantage dominance check.
    let mut low_adv = w1.clone();
    low_adv.observed_advantage = Some(0.25);
    assert!(!witness_refutes_claim(&low_adv, "IND-CPA", "cpa", Some(0.25)));
    assert!(!witness_refutes_claim(&low_adv, "IND-CPA", "cpa", Some(0.5)));
    assert!(witness_refutes_claim(&low_adv, "IND-CPA", "cpa", Some(0.1)));
    low_adv.observed_advantage = Some(1e-9);
    // EV-05: no hardcoded 1e-6 fallback when no concrete bound is supplied; any
    // measured positive advantage refutes an unqualified claim.
    assert!(witness_refutes_claim(&low_adv, "IND-CPA", "cpa", None));
}

#[test]
fn real_repo_cipher_suite_files_honest_with_zero_false_positives() {
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.join("../../..");

    // 1. caesar.oven -> BRK-19 ONLY on caesar_enc
    let caesar_src = std::fs::read_to_string(repo_root.join("tests/phase01/algorithms/caesar.oven"))
        .expect("read caesar.oven");
    let caesar_rep = compile_l1(&caesar_src);
    let caesar_hits: Vec<(&str, &str)> = caesar_rep
        .witnesses
        .iter()
        .map(|w| (w.attack_id.as_str(), w.target_name.as_str()))
        .collect();
    assert_eq!(caesar_hits, vec![("BRK-19", "caesar_enc")]);

    // 2. vigenere.oven -> BRK-20 ONLY on vigenere_enc (OTP functions spared!)
    let vig_src = std::fs::read_to_string(repo_root.join("tests/phase01/algorithms/vigenere.oven"))
        .expect("read vigenere.oven");
    let vig_rep = compile_l1(&vig_src);
    let vig_hits: Vec<(&str, &str)> = vig_rep
        .witnesses
        .iter()
        .map(|w| (w.attack_id.as_str(), w.target_name.as_str()))
        .collect();
    assert_eq!(vig_hits, vec![("BRK-20", "vigenere_enc")]);

    // 3. feistel.oven -> parameterized feistel_enc(rounds, ...) has 0 false positives
    let feistel_src = std::fs::read_to_string(repo_root.join("tests/phase01/algorithms/feistel.oven"))
        .expect("read feistel.oven");
    let feistel_rep = compile_l1(&feistel_src);
    assert!(
        feistel_rep.witnesses.is_empty(),
        "parameterized feistel.oven must not produce false positives: {:?}",
        feistel_rep.witnesses
    );

    // 4. lc01_cipher_lab.oven -> BRK-19 on caesar_enc, BRK-20 on vigenere_enc, AES-128 & OTP clean
    let lc01_src = std::fs::read_to_string(repo_root.join("tests/phase01/large_cases/lc01_cipher_lab.oven"))
        .expect("read lc01_cipher_lab.oven");
    let lc01_rep = compile_l1(&lc01_src);
    let lc01_hits: Vec<(&str, &str)> = lc01_rep
        .witnesses
        .iter()
        .map(|w| (w.attack_id.as_str(), w.target_name.as_str()))
        .collect();
    assert_eq!(
        lc01_hits,
        vec![("BRK-19", "caesar_enc"), ("BRK-20", "vigenere_enc")]
    );

    // 5. stdlib/legacy_modes.oven -> BRK-ECB on the migrated `AES_ECB.encrypt` scheme
    //    method AND its compatibility alias `aes_block_encrypt` (both are real ECB
    //    encryptions; Step 8 migration made the scheme method canonical). Decrypt and
    //    CBC must remain un-flagged.
    let legacy_src = std::fs::read_to_string(manifest_dir.join("../proofoven-eval/stdlib/legacy_modes.oven"))
        .expect("read legacy_modes.oven");
    let legacy_rep = compile_l1(&legacy_src);
    let legacy_hits: Vec<(&str, &str)> = legacy_rep
        .witnesses
        .iter()
        .map(|w| (w.attack_id.as_str(), w.target_name.as_str()))
        .collect();
    assert_eq!(
        legacy_hits,
        vec![("BRK-ECB", "encrypt"), ("BRK-ECB", "aes_block_encrypt")],
        "both AES_ECB.encrypt and its alias are true-positive ECB encryptors; decrypt/CBC must stay clean"
    );
}

#[test]
fn epistemic_honesty_distinguishes_static_proto_heuristics_from_concrete_cipher_breaks() {
    let src = r#"
protocol BrokenProto:
  state: acc = 0
  round r in 1..=delta:
    L: (C_r, pi_L) <-$ enc(X_r)
    L -> S: (r, C_r, pi_L)
    S: acc = acc + C_r
    S -> L: (r, acc)

fn caesar_enc(msg, k):
  return [(ch + k) % 26 | ch in msg]
"#;
    let report = compile_l1(src);
    assert_eq!(report.verdict, OvenVerdict::Burnt);

    let proto_replay = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "PROTO-REPLAY")
        .expect("expected PROTO-REPLAY finding");
    let proto_zkp = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "PROTO-MISSING-ZKP")
        .expect("expected PROTO-MISSING-ZKP finding");
    let caesar = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-19")
        .expect("expected BRK-19 Caesar break");

    // Static AST protocol heuristics MUST honestly report `reexecuted_verified == false`.
    assert!(!proto_replay.reexecuted_verified);
    assert!(!proto_zkp.reexecuted_verified);
    assert_eq!(proto_replay.diagnostic.code, "W_HEURISTIC_FINDING");
    assert_eq!(proto_zkp.diagnostic.code, "W_HEURISTIC_FINDING");
    assert!(proto_replay.diagnostic.message.contains("suspected by static analysis"));
    assert!(proto_zkp.diagnostic.message.contains("suspected by static analysis"));

    // Concrete cipher breaks that actually execute inputs/outputs remain `reexecuted_verified == true`.
    assert!(caesar.reexecuted_verified);
}


// ---------------------------------------------------------------------------
// 5. Spec 16 Wave S4 regression checks (AT-05/06/07/08, D4 seed policy)
// ---------------------------------------------------------------------------

#[test]
fn budget_exhaustion_is_inconclusive_never_no_attack() {
    let src = r#"
level L1
fn very_slow_enc(pt: Z_26[*], key: Z_26[*]) -> Z_26[*]:
  acc = 0
  for i in 0..300000:
    acc = (acc + 1) % 2
  [ (pt[i] + key[i % len(key)]) % 26 | i in 0..len(pt) ]
"#;
    let ast = parse(src).unwrap();
    let compiled = lower_and_check(ast);
    let report = proofoven_cryptanalysis::run_l1_falsifier_with_options(
        &compiled.ir,
        proofoven_cryptanalysis::AttackOptions::with_seed(7),
    );
    assert_ne!(report.verdict, OvenVerdict::Burnt);
    assert!(
        report.diagnostics.iter().any(|d| d.code == "W_ATTACK_INCONCLUSIVE"),
        "expected W_ATTACK_INCONCLUSIVE, got {:?}",
        report.diagnostics
    );
    assert!(
        report.horizon.verdict_label.contains("INCONCLUSIVE"),
        "receipt must report inconclusive, got {}",
        report.horizon.verdict_label
    );
    assert!(
        !report.horizon.verdict_label.contains("NO ATTACK FOUND"),
        "inconclusive target must never be labelled NO ATTACK FOUND"
    );
}

#[test]
fn vigenere_spoof_not_verified_and_probe_seed_reproducible() {
    let spoof = r#"
level L1
fn spoof_enc(pt: Z_26[*], key: Z_26[*]) -> Z_26[*]:
  if key == [11, 4, 12, 14, 13] and len(pt) <= 20:
    [ (pt[i] + key[i % len(key)]) % 26 | i in 0..len(pt) ]
  else:
    [ (pt[i] + key[i % len(key)] + i) % 26 | i in 0..len(pt) ]
"#;
    let ast = parse(spoof).unwrap();
    let compiled = lower_and_check(ast);
    let report = proofoven_cryptanalysis::run_l1_falsifier_with_options(
        &compiled.ir,
        proofoven_cryptanalysis::AttackOptions::with_seed(0xABCD),
    );
    assert!(
        !report
            .witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-20" && w.reexecuted_verified),
        "constant-special-casing spoof must not be verified: {:?}",
        report.witnesses
    );

    let plain = r#"
level L1
fn vig(pt: Z_26[*], key: Z_26[*]) -> Z_26[*]:
  [ (pt[i] + key[i % len(key)]) % 26 | i in 0..len(pt) ]
"#;
    let ast2 = parse(plain).unwrap();
    let compiled2 = lower_and_check(ast2);
    let run = |seed: u64| {
        let r = proofoven_cryptanalysis::run_l1_falsifier_with_options(
            &compiled2.ir,
            proofoven_cryptanalysis::AttackOptions::with_seed(seed),
        );
        r.witnesses
            .iter()
            .find(|w| w.attack_id == "BRK-20")
            .and_then(|w| w.recovered_secret.clone())
            .expect("plain Vigenere must be broken")
    };
    let a = run(0x1234);
    let b = run(0x1234);
    let c = run(0x9999);
    assert_eq!(a, b, "--seed must be reproducible");
    assert_ne!(a, c, "different --seed values should use different random probes");
}

#[test]
fn ev05_structured_witness_filter_missing_advantage_and_tiny_bounds() {
    let rep = compile_l1(
        r#"
fn vig(pt, k):
  return [(pt[i] + k[i % |k|]) % 26 | i in 0..|pt|]
"#,
    );
    let base = rep.witnesses.iter().find(|w| w.target_name == "vig").unwrap();

    // Missing advantage is unmeasured, never defaulted to 1.0.
    let mut unmeasured = base.clone();
    unmeasured.observed_advantage = None;
    assert!(!witness_refutes_claim(&unmeasured, "IND-CPA(vig)", "cpa", None));

    // Static audits are not witnesses.
    let mut audit = base.clone();
    audit.access_model = Some(AccessModel::StaticAudit);
    assert!(!witness_refutes_claim(&audit, "IND-CPA(vig)", "cpa", None));

    // Tiny concrete bounds are compared directly, not rounded to a 1e-6 threshold.
    let mut tiny_adv = base.clone();
    tiny_adv.observed_advantage = Some(1e-9);
    assert!(witness_refutes_claim(
        &tiny_adv,
        "IND-CPA(vig)",
        "cpa",
        Some(2f64.powi(-128))
    ));
    assert!(!witness_refutes_claim(
        &tiny_adv,
        "IND-CPA(vig)",
        "cpa",
        Some(2f64.powi(-20))
    ));

    // Threat models are parsed structurally; keyword-looking invalid strings do not bypass.
    let mut cca = base.clone();
    cca.access_model = Some(AccessModel::ChosenCiphertext);
    assert!(!witness_refutes_claim(&cca, "PRP(vig)", "not-passive malicious cca", None));
    assert!(witness_refutes_claim(
        &cca,
        "SPRP(vig)",
        "chosen-ciphertext adversary (PPT)",
        None
    ));
    assert!(!witness_refutes_claim(&cca, "SPRP(vig)", "passive", None));
}
