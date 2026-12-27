use proofoven_cryptanalysis::classical::{
    break_caesar_ciphertext, break_caesar_oracle, break_vigenere_ciphertext, caesar_decrypt,
    caesar_encrypt, distinguish_ecb_mode, distinguish_feistel_cpa, eval_feistel,
    vigenere_decrypt, vigenere_encrypt,
};
use proofoven_cryptanalysis::reduction_falsify::{exact_tvd, falsify_finite_bound};
use proofoven_cryptanalysis::witness::NO_ATTACK_VERDICT_LABEL;
use proofoven_cryptanalysis::{attack_summary, run_l1_falsifier};
use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_syntax::{parse, Span};

const LONG_ENGLISH_PT: &[u8] = b"\
WHENINTHECOURSEOFHUMANEVENTSITBECOMESNECESSARYFORONEPEOPLETO\
DISSOLVETHEPOLITICALBANDSWHICHHAVECONNECTEDTHEMWITHANOTHERAND\
TOASSUMEAMONGTHEPOWERSOFTHEEARTHTHESEPARATEANDEQUALSTATIONTO\
WHICHTHELAWSOFNATUREANDOFNATURESGODENTITLETHEMADECENTRESPECT\
TOTHEOPINIONSOFMANKINDREQUIRESTHATTHEYSHOULDDECLARETHECAUSES\
WHICHIMPELTHEMTOTHESEPARATIONWEHOLDTHESETRUTHSTOBESELFEVIDENT";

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

        // Ciphertext-only chi-squared recovery
        let ct = caesar_encrypt(LONG_ENGLISH_PT, k);
        let w_ct = break_caesar_ciphertext("caesar_ct", Span::default(), &ct)
            .unwrap_or_else(|| panic!("failed to break Caesar ciphertext for shift k={k}"));

        assert_eq!(w_ct.attack_id, "BRK-19");
        assert!(w_ct.reexecuted_verified);
        assert_eq!(w_ct.recovered_secret.as_deref(), Some(format!("shift={k}").as_str()));
        assert_eq!(caesar_decrypt(&ct, k), LONG_ENGLISH_PT);
    }
}

#[test]
fn repeating_vigenere_recovers_lemon_key_and_verifies() {
    let key = b"LEMON";
    let ct = vigenere_encrypt(LONG_ENGLISH_PT, key);
    let w = break_vigenere_ciphertext("vig_repeat", Span::default(), &ct, 16)
        .expect("should break repeating-key Vigenere");

    assert_eq!(w.attack_id, "BRK-20");
    assert_eq!(w.attack_class, "KeyRecovery");
    assert!(w.reexecuted_verified);
    assert_eq!(w.recovered_secret.as_deref(), Some("LEMON"));
    assert_eq!(w.diagnostic.code, "E_CA_ATTACK_VERIFIED");
    assert_eq!(w.diagnostic.verdict_impact, OvenVerdict::Burnt);
    assert_eq!(vigenere_decrypt(&ct, b"LEMON"), LONG_ENGLISH_PT);
}

#[test]
fn one_time_vigenere_has_zero_false_positive() {
    // Deterministic uniform-looking one-time key with key_len == msg_len.
    let mut state = 0x1234_5678_9ABC_DEF0u64;
    let otp_key: Vec<u8> = (0..LONG_ENGLISH_PT.len())
        .map(|_| {
            state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^= z >> 31;
            b'A' + (z % 26) as u8
        })
        .collect();
    assert!(otp_key.len() >= LONG_ENGLISH_PT.len());

    let ct = vigenere_encrypt(LONG_ENGLISH_PT, &otp_key);
    let res = break_vigenere_ciphertext("vig_otp", Span::default(), &ct, 20);
    assert!(
        res.is_none(),
        "one-time Vigenere (key_len >= msg_len) must not be false-flagged: {res:?}"
    );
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
    assert_eq!(report.verdict, OvenVerdict::Burnt);
    assert!(has_code(&report, "E_PROTO_REPLAY_FOUND"));
    let w = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "PROTO-REPLAY")
        .expect("missing PROTO-REPLAY witness");
    assert!(
        !w.reexecuted_verified,
        "static AST replay heuristic must honestly report reexecuted_verified == false"
    );
    assert!(w.summary.contains("static AST falsification heuristic"));
    assert_eq!(w.attack_class, "Replay");
    assert!(!has_code(&report, "E_PROOF_SIM_FAIL"));
}

#[test]
fn missing_zkp_vfy_psica_draft_emits_proof_sim_fail_burnt() {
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
    assert_eq!(report.verdict, OvenVerdict::Burnt);
    assert!(has_code(&report, "E_PROOF_SIM_FAIL"));
    assert!(!has_code(&report, "E_PROTO_REPLAY_FOUND"));
    let w = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "PROTO-MISSING-ZKP")
        .expect("missing PROTO-MISSING-ZKP witness");
    assert!(
        !w.reexecuted_verified,
        "static AST missing-zkpVfy heuristic must honestly report reexecuted_verified == false"
    );
    assert!(w.summary.contains("static AST falsification heuristic"));
    assert_eq!(w.attack_class, "Forgery");
    assert!(w.summary.contains("W_MISSING_ZKP_VFY"));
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
    assert_eq!(report.verdict, OvenVerdict::Burnt);
    assert!(has_code(&report, "E_FS_WEAK_TRANSCRIPT"));
    let w = report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "PROTO-FROZEN-HEART")
        .expect("missing PROTO-FROZEN-HEART witness");
    assert!(
        !w.reexecuted_verified,
        "static AST Frozen Heart heuristic must honestly report reexecuted_verified == false"
    );
    assert!(w.summary.contains("static AST falsification heuristic"));
    assert!(w.trace_steps.iter().any(|s| s.contains("A = g^z * pk^-c")));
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
    assert_eq!(report_loop.verdict, OvenVerdict::Burnt);
    assert!(has_code(&report_loop, "E_NONCE_REUSE"));
    assert!(has_code(&report_loop, "W_KEY_OR_AUTH_BROKEN"));
    let w = report_loop
        .witnesses
        .iter()
        .find(|w| w.attack_id == "NONCE-REUSE")
        .expect("missing NONCE-REUSE witness");
    assert!(
        !w.reexecuted_verified,
        "static AST nonce-reuse heuristic must honestly report reexecuted_verified == false"
    );
    assert!(w.summary.contains("static AST falsification heuristic"));

    let src_coins = r#"
scenario "dup_coins" for DummyProto:
  inputs:
    L.coins("zkp_nonce", round = 2) = 0x0000_0001
    L.coins("zkp_nonce", round = 3) = 0x0000_0001
  parties: L, S
  step round 1
"#;
    let report_coins = compile_l1(src_coins);
    assert_eq!(report_coins.verdict, OvenVerdict::Burnt);
    assert!(has_code(&report_coins, "E_NONCE_REUSE"));
    assert!(has_code(&report_coins, "W_KEY_OR_AUTH_BROKEN"));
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
    assert_eq!(report.verdict, OvenVerdict::Baked);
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
  return pt
"#;
    let report = compile_l1(src);
    assert_eq!(report.verdict, OvenVerdict::Burnt);
    assert!(report.witnesses.iter().any(|w| w.attack_id == "BRK-19" && w.target_name == "caesar_enc"));
    assert!(report.witnesses.iter().any(|w| w.attack_id == "BRK-20" && w.target_name == "vigenere_enc"));
    assert!(report.witnesses.iter().any(|w| w.attack_id == "BRK-21" && w.target_name == "feistel_2r"));
    assert!(!report.witnesses.iter().any(|w| w.target_name == "feistel_4r"));
    assert!(report.witnesses.iter().any(|w| w.attack_id == "BRK-ECB" && w.target_name == "toy_ecb_encrypt"));
    assert!(report.witnesses.iter().all(|w| w.reexecuted_verified));
}

#[test]
fn unnamed_weak_ciphers_detected_structurally() {
    let src = r#"
fn mystery_a(msg, k):
  return [(ch + 7) % 26 | ch in msg]

fn mystery_b(msg, key):
  return [(msg[i] + key[i % |key|]) % 26 | i in 0..|msg|]

fn mystery_c(l, r, F):
  for i in 0..1:
    (l, r) = (r, l xor F(r, i))
  return (l, r)
"#;
    let report = compile_l1(src);
    assert_eq!(report.verdict, OvenVerdict::Burnt);
    assert!(report.witnesses.iter().any(|w| w.attack_id == "BRK-19"
        && w.target_name == "mystery_a"
        && w.recovered_secret.as_deref() == Some("shift=7")));
    assert!(report.witnesses.iter().any(|w| w.attack_id == "BRK-20" && w.target_name == "mystery_b"));
    assert!(report.witnesses.iter().any(|w| w.attack_id == "BRK-21" && w.target_name == "mystery_c"));
    assert!(report.witnesses.iter().all(|w| w.reexecuted_verified));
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
    assert!(proto_replay
        .summary
        .contains("[static AST falsification heuristic — not concretely re-executed on proofoven-eval]"));
    assert!(proto_zkp
        .summary
        .contains("[static AST falsification heuristic — not concretely re-executed on proofoven-eval]"));

    // Concrete cipher breaks that actually execute inputs/outputs remain `reexecuted_verified == true`.
    assert!(caesar.reexecuted_verified);
}
