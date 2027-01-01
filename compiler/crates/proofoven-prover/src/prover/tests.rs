//! Unit tests for prover slices 2-4 handoff.

#![cfg(test)]

mod slices_2_4_handoff_tests {
    use super::super::prove_ir;
    use crate::types::{ProverConfig, ProverReport, SchemeNotionClaimInfo, SimClaimInfo};
    use proofoven_ir::OvenVerdict;
    use proofoven_ir::lower_and_check;
    use proofoven_syntax::parse;

    fn prove_strict(src: &str) -> ProverReport {
        let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\nsrc:\n{src}"));
        let compiled = lower_and_check(ast);
        prove_ir(
            &compiled.ir,
            &ProverConfig {
                strict_l3: true,
                cli_strict: true,
                ..ProverConfig::default()
            },
        )
    }

    fn has_code(rep: &ProverReport, code: &str) -> bool {
        rep.diagnostics.iter().any(|d| d.code == code)
            || rep
                .theorems
                .iter()
                .any(|t| t.diagnostics.iter().any(|d| d.code == code))
    }

    #[test]
    fn slice2_prf_mac_euf_cma_with_reduce_and_bad_event_hands_off_cleanly() {
        let src = r#"
level L3
import std.notions.EUF_CMA
import std.assump.PRF

module PrfMacDemo(secparam lambda = 128):
  stub F : Bits(128) -> Bits(128) -> Bits(128)

  scheme PrfMac is MAC:
    keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    tag(k: Bits(128), m: Bits(128)) -> Bits(128):
      return F(k, m)
    verify(k: Bits(128), m: Bits(128), t: Bits(128)) -> Bool:
      return t == F(k, m)

  reduction R(A) for PRF(F):
    distinguish(eval):
      m <- A.query()
      t = eval(m)
      (m_star, t_star) <- A.forge(t)
      return t_star == eval(m_star)

  theorem prf_mac_euf_cma
    assuming PRF(F)
    threat chosen-message adversary (PPT)
    claim: PrfMac is EUF_CMA
    bound: Adv(PRF(F)) + q_V / 2^128
  proof:
    by reduce PRF(F) using R
    by bad_event(guess) | loss: q_V / 2^128
  refine prf_mac_euf_cma:
    profile: q_V = 1
    target: classical 127 bits
"#;
        let rep = prove_strict(src);
        assert_eq!(
            rep.verdict,
            OvenVerdict::Baked,
            "Slice 2 PRF-MAC EUF-CMA should hand off cleanly, diags: {:?}",
            rep.diagnostics
        );
        let thm = &rep.theorems[0];
        assert_eq!(
            thm.scheme_notion_claim,
            Some(SchemeNotionClaimInfo {
                scheme_name: "PrfMac".to_string(),
                notion_name: "EUF_CMA".to_string(),
                assumption_name: "PRF(F)".to_string(),
                reduction_name: "R".to_string(),
                assumptions: vec!["PRF(F)".to_string()],
                has_bad_event_hop: true,
                is_hybrid_kem_dem: false,
                claimed_bound: "Adv(PRF(F)) + q_V / 2^128".to_string(),
            })
        );
        assert!(thm.sim_claim.is_none());
    }

    #[test]
    fn slice2_prf_mac_standalone_reduce_and_negative_bad_event_guards() {
        // Standalone `by reduce PRF(F) using R` (no bad_event hop) still hands off cleanly.
        let standalone = r#"
level L3
import std.notions.EUF_CMA
import std.assump.PRF

module PrfMacSolo(secparam lambda = 128):
  stub F : Bits(128) -> Bits(128) -> Bits(128)
  scheme PrfMac is MAC:
    keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    tag(k: Bits(128), m: Bits(128)) -> Bits(128):
      return F(k, m)
    verify(k: Bits(128), m: Bits(128), t: Bits(128)) -> Bool:
      return t == F(k, m)
  reduction R(A) for PRF(F):
    distinguish(eval):
      m <- A.query()
      return eval(m)
  theorem prf_mac_solo
    assuming PRF(F)
    threat chosen-message adversary (PPT)
    claim: PrfMac is EUF_CMA
    bound: Adv(PRF(F)) + q_V / 2^128
  proof:
    by reduce PRF(F) using R
  refine prf_mac_solo:
    profile: q_V = 1
    target: classical 127 bits
"#;
        let rep_solo = prove_strict(standalone);
        assert_eq!(rep_solo.verdict, OvenVerdict::Baked, "{:?}", rep_solo.diagnostics);
        let info = rep_solo.theorems[0].scheme_notion_claim.as_ref().unwrap();
        assert!(!info.has_bad_event_hop);
        assert_eq!(info.claimed_bound, "Adv(PRF(F)) + q_V / 2^128");

        // Negative: `by bad_event` WITHOUT `by reduce` on EUF_CMA STILL fails closed (F3).
        let no_reduce = r#"
level L3
module BadOnly(secparam lambda = 128):
  scheme PrfMac is MAC:
    keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
  lemma guess_bound
    bound: Pr[guess] <= q_V / 2^128
  proof:
    by stat_tvd (guess_rule)
  theorem no_red
    threat chosen-message adversary (PPT)
    claim: PrfMac is EUF_CMA
    bound: q_V / 2^128
  proof:
    by bad_event(guess) using guess_bound | loss: q_V / 2^128
"#;
        let rep_nr = prove_strict(no_reduce);
        assert_eq!(rep_nr.verdict, OvenVerdict::Underbaked);
        assert!(has_code(&rep_nr, "E_PROVER_UNCHECKED_TACTIC"));
        assert!(rep_nr.theorems[0].scheme_notion_claim.is_none());

        // Negative: `by bad_event` on free-standing games STILL fails closed (F3).
        let free_games = r#"
level L3
module FreeBad:
  game G0:
    return 0
  game G1:
    return 1
  lemma guess_bound
    bound: Pr[guess] <= q_V / 2^128
  proof:
    by stat_tvd (guess_rule)
  theorem free_bad
    claim: G0 ~=_s G1
    bound: q_V / 2^128
  proof:
    G0 ~> G1 by bad_event(guess) using guess_bound | loss: q_V / 2^128
"#;
        let rep_fg = prove_strict(free_games);
        assert_eq!(rep_fg.verdict, OvenVerdict::Underbaked);
        assert!(has_code(&rep_fg, "E_PROVER_UNCHECKED_TACTIC"));
    }

    #[test]
    fn slice3_declared_simulator_hands_off_and_undeclared_or_missing_case_fails_closed() {
        let valid_sim = r#"
level L3
module OtpSimDemo:
  functionality F_OTP:
    parties: Sender, Receiver
    on input(Sender, Send(msg)):
      deliver(Receiver, Recv(msg))

  protocol OneTimePad
    realizes F_OTP
    threat unbounded passive
  :
    parties: [Sender, Receiver]
    pad <-$ Bits(256)
    round 1:
      Sender:
        ct = xor_bytes(msg, pad)
      Sender -> Receiver: ct
    round 2:
      Receiver:
        pt = xor_bytes(ct, pad)
        output Recv(pt)

  simulator Sim_OTP for OneTimePad realizing F_OTP:
    fake_ct <-$ Bits(256)
    output fake_ct

  theorem otp_sim_sec
    threat unbounded passive
    claim: OneTimePad realizes F_OTP
    bound: 0
  proof:
    case honest(Sender, Receiver):
      by egg (otp_perfect)
    case corrupt(Receiver) using Sim_OTP:
      Real(OneTimePad) ~> Ideal(Sim_OTP) by stat_tvd | loss: 0
"#;
        let rep = prove_strict(valid_sim);
        assert_eq!(
            rep.verdict,
            OvenVerdict::Baked,
            "Slice 3 declared simulator should hand off cleanly: {:?}",
            rep.diagnostics
        );
        assert_eq!(
            rep.theorems[0].sim_claim,
            Some(SimClaimInfo {
                protocol_name: "OneTimePad".to_string(),
                functionality_name: "F_OTP".to_string(),
                threat: Some("unbounded passive".to_string()),
                simulator_names: vec!["Sim_OTP".to_string()],
                covered_cases: vec!["corrupt(Receiver)".to_string()],
            })
        );

        // Negative: missing corrupt(Sender) under malicious 1-of-2 threat STILL fails F5!
        let missing_case = valid_sim.replace("unbounded passive", "malicious static (1-of-2, PPT)");
        let rep_mc = prove_strict(&missing_case);
        assert_eq!(rep_mc.verdict, OvenVerdict::Underbaked);
        assert!(has_code(&rep_mc, "E_PROVER_MISSING_CORRUPT_CASE"));
        assert!(rep_mc.theorems[0].sim_claim.is_none());

        // Negative: undeclared simulator STILL fails F3!
        let undeclared_sim = valid_sim.replace(
            "  simulator Sim_OTP for OneTimePad realizing F_OTP:\n    fake_ct <-$ Bits(256)\n    output fake_ct\n",
            "",
        );
        let rep_us = prove_strict(&undeclared_sim);
        assert_eq!(rep_us.verdict, OvenVerdict::Underbaked);
        assert!(has_code(&rep_us, "E_PROVER_UNCHECKED_TACTIC"));
        assert!(rep_us.theorems[0].sim_claim.is_none());
    }

    #[test]
    fn slice4_functor_hybrid_pke_hands_off_and_rejects_unknown_assumptions_or_non_functor() {
        let valid_hybrid = r#"
level L3
import std.notions.{IND_CPA, KEM_IND_CPA}

module HybridDemo(secparam lambda = 128):
  scheme HybridPKE(K: KEM, D: SymEnc) is PKE:
    keygen():
      return K.keygen()
    encrypt(pk, m):
      (c_kem, k_dem) = K.encapsulate(pk)
      c_dem = D.encrypt(k_dem, m)
      return (c_kem, c_dem)
    decrypt(sk, c):
      (c_kem, c_dem) = c
      k_dem = K.decapsulate(sk, c_kem)
      return D.decrypt(k_dem, c_dem)

  theorem hybrid_pke_cpa
    assuming KEM_IND_CPA(K), DEM_OT_IND(D)
    threat chosen-plaintext adversary (PPT)
    claim: HybridPKE is IND_CPA
    bound: Adv(KEM_IND_CPA(K)) + Adv(DEM_OT_IND(D))
  proof:
    by hybrid i in 1..=2

  refine hybrid_pke_cpa:
    target: classical 127 bits
"#;
        let rep = prove_strict(valid_hybrid);
        assert_eq!(
            rep.verdict,
            OvenVerdict::Baked,
            "Slice 4 functor HybridPKE should hand off cleanly: {:?}",
            rep.diagnostics
        );
        assert_eq!(
            rep.theorems[0].scheme_notion_claim,
            Some(SchemeNotionClaimInfo {
                scheme_name: "HybridPKE".to_string(),
                notion_name: "IND_CPA".to_string(),
                assumption_name: "KEM_IND_CPA(K)".to_string(),
                reduction_name: "Hybrid_KEM_DEM".to_string(),
                assumptions: vec!["KEM_IND_CPA(K)".to_string(), "DEM_OT_IND(D)".to_string()],
                has_bad_event_hop: false,
                is_hybrid_kem_dem: true,
                claimed_bound: "Adv(DEM_OT_IND(D)) + Adv(KEM_IND_CPA(K))".to_string(),
            })
        );

        // Dotted parameter syntax `K.IND_CPA, D.OT_IND` also resolves cleanly.
        let dotted = valid_hybrid
            .replace("KEM_IND_CPA(K), DEM_OT_IND(D)", "K.IND_CPA, D.OT_IND")
            .replace(
                "Adv(KEM_IND_CPA(K)) + Adv(DEM_OT_IND(D))",
                "Adv(K.IND_CPA) + Adv(D.OT_IND)",
            );
        let rep_dot = prove_strict(&dotted);
        assert_eq!(
            rep_dot.verdict,
            OvenVerdict::Baked,
            "K.IND_CPA, D.OT_IND should hand off cleanly: {:?}",
            rep_dot.diagnostics
        );

        // Negative: unknown assumption `FAKE_ASSUMP(K)` STILL fails PRF-06!
        let fake_assump = valid_hybrid
            .replace("KEM_IND_CPA(K)", "FAKE_ASSUMP(K)");
        let rep_fake = prove_strict(&fake_assump);
        assert_eq!(rep_fake.verdict, OvenVerdict::Underbaked);
        assert!(has_code(&rep_fake, "E_PROVER_UNKNOWN_ASSUMPTION"));

        // Negative: dropped DEM assumption in bound STILL fails bound algebra!
        let dropped_bound = valid_hybrid.replace(
            "bound: Adv(KEM_IND_CPA(K)) + Adv(DEM_OT_IND(D))",
            "bound: Adv(KEM_IND_CPA(K))",
        );
        let rep_drop = prove_strict(&dropped_bound);
        assert_eq!(rep_drop.verdict, OvenVerdict::Burnt);
        assert!(has_code(&rep_drop, "E_LEAN_BOUND_MISMATCH"));

        // Negative: `by hybrid` on non-functor scheme STILL fails closed (F3)!
        let non_functor = r#"
level L3
module NonFunctor(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)
  scheme PlainPKE is PKE:
    keygen():
      return 0
  theorem non_functor_hybrid
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: PlainPKE is IND_CPA
    bound: 2 * Adv(DDH(G))
  proof:
    by hybrid i in 1..=2 using DDH(G)
"#;
        let rep_nf = prove_strict(non_functor);
        assert_eq!(rep_nf.verdict, OvenVerdict::Underbaked);
        assert!(has_code(&rep_nf, "E_PROVER_UNCHECKED_TACTIC"));
        assert!(rep_nf.theorems[0].scheme_notion_claim.is_none());
    }

    #[test]
    fn scheme_notion_claim_info_serde_backwards_compat() {
        let legacy_json = r#"{
            "scheme_name": "MyElGamal",
            "notion_name": "IND_CPA",
            "assumption_name": "DDH(G)",
            "reduction_name": "R"
        }"#;
        let parsed: SchemeNotionClaimInfo =
            serde_json::from_str(legacy_json).expect("legacy 4-field JSON must deserialize");
        assert_eq!(parsed.scheme_name, "MyElGamal");
        assert!(parsed.assumptions.is_empty());
        assert!(!parsed.has_bad_event_hop);
        assert!(!parsed.is_hybrid_kem_dem);
        assert!(parsed.claimed_bound.is_empty());
    }
}
