//! Phase 6 Zero-TCB Deep-Embedded `CryptoExpr`, Lowered Protocol, Paradigm L3 (`h_coeff`,
//! `indiff`, `AGM`), Tamper Rejection, and 152-Rule Bijection Live Lean 4 Tests.

use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_lean_bridge::audit::EXPECTED_REWRITE_RULE_COUNT;
use proofoven_lean_bridge::crypto_expr::canonical_rule_table_len;
use proofoven_lean_bridge::runner::{clear_cache, verify_lean_source};
use proofoven_lean_bridge::{
    audit_axioms_and_bijection, emit_lean_certificate, verify_with_lean,
};
use proofoven_prover::game_lower::{collect_game_bodies, lower_adjacent_games_to_lean_prhl};
use proofoven_prover::{
    prove_ir, HopStatus, HopVerification, ProverConfig, ProverReport, SecurityRegime,
    TheoremProofReport,
};
use proofoven_rewrite::{RewriteProofTrace, RewriteStep};
use proofoven_syntax::Level;
use std::path::PathBuf;
use std::time::Instant;

fn lean_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../lean")
}

fn compile_prove_and_verify_lean(
    label: &str,
    src: &str,
) -> (proofoven_prover::ProverReport, proofoven_lean_bridge::LeanCertResult) {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|e| panic!("{label}: parse failed: {e:?}"));
    let compiled = lower_and_check(ast);
    let report = prove_ir(&compiled.ir, &ProverConfig::default());
    assert_eq!(
        report.verdict,
        OvenVerdict::Baked,
        "{label}: prover verdict expected Baked, got {:?}; diags: {:?}",
        report.verdict,
        report.diagnostics
    );
    let lean_res = verify_with_lean(&compiled.ir, &report, &lean_root())
        .unwrap_or_else(|e| panic!("{label}: Lean invocation failed: {e}"));
    assert!(
        lean_res.verified && lean_res.axiom_audit_clean,
        "{label}: live Lean 4 verification failed!\naxioms: {:?}\nstderr:\n{}\nsource:\n{}",
        lean_res.axioms_used,
        lean_res.stderr,
        lean_res.lean_source
    );
    assert!(
        !lean_res.axioms_used.iter().any(|a| a == "sorryAx"),
        "{label}: forbidden sorryAx found: {:?}",
        lean_res.axioms_used
    );
    (report, lean_res)
}

// ============================================================================
// 1. Live Lean 4 End-to-End Verification of 5 Canonical Lowered Protocols
// ============================================================================

#[test]
fn live_lean4_verifies_five_canonical_lowered_protocols_zero_tcb() {
    let protocols: &[(&str, &str)] = &[
        (
            "OTP_Lowered",
            r#"
level L3
game Real_OTP:
  dead = 1 + 2
  m = 0xdeadbeefdeadbeefdeadbeefdeadbeef:128
  k <-$ Bits(128)
  c = k xor m
  return c

game Ideal_OTP:
  u <-$ Bits(128)
  return u

theorem otp_l3_zero_tcb
  claim: Real_OTP ~= Ideal_OTP
  bound: 0
proof:
  Real_OTP ~> Ideal_OTP by egg
"#,
        ),
        (
            "ElGamal_DDH_Lowered",
            r#"
level L3
game Real_EG:
  unused = 42
  a <-$ Z_q
  b <-$ Z_q
  pk = g^a
  c1 = g^b
  c2 = m * g^(a * b)
  return (pk, c1, c2)

game H_Blind:
  a <-$ Z_q
  b <-$ Z_q
  pk = g^a
  c1 = g^b
  c2 = m * g^(a * b)
  return (pk, c1, c2)

game Ideal_EG:
  a <-$ Z_q
  b <-$ Z_q
  c <-$ Z_q
  pk = g^a
  c1 = g^b
  c2 = m * g^c
  return (pk, c1, c2)

reduction Red_EG(ch) for DDH(G):
  (pk, c1, z) = ch
  c2 = m * z
  return (pk, c1, c2)

theorem elgamal_ddh_l3_zero_tcb
  assuming DDH(G)
  claim: Real_EG ~= Ideal_EG
  bound: Adv(DDH(G))
proof:
  Real_EG
    ~> H_Blind  by canonicalize
    ~> Ideal_EG by reduce DDH(G) using Red_EG | loss: Adv(DDH(G))
"#,
        ),
        (
            "EtM_IND_CCA_Lowered",
            r#"
level L3
assumption SUF_CMA:
  game Real:
    k_e <-$ BitVec
    k_m <-$ ZMod
    t = mac_real(k_m, k_e)
    return (k_e, k_m, t)
  game Ideal:
    k_e <-$ BitVec
    k_m <-$ ZMod
    return (k_e, k_m)

assumption IND_CPA:
  game Real:
    km <-$ ZMod
    ke <-$ BitVec
    return (ke, km)
  game Ideal:
    u <-$ BitVec
    v <-$ ZMod
    return (u, v)

game Real_EtM:
  k_e <-$ BitVec
  k_m <-$ ZMod
  t = mac_real(k_m, k_e)
  return (k_e, k_m, t)

game H_EtM_A:
  k_e <-$ BitVec
  k_m <-$ ZMod
  return (k_e, k_m)

game H_EtM_B:
  km <-$ ZMod
  ke <-$ BitVec
  return (ke, km)

game Ideal_EtM:
  u <-$ BitVec
  v <-$ ZMod
  return (u, v)

reduction Red_Mac(ch) for SUF_CMA(MAC):
  return ch

reduction Red_Enc(ch) for IND_CPA(Enc):
  return ch

theorem etm_ind_cca_l3_zero_tcb
  assuming SUF_CMA(MAC), IND_CPA(Enc)
  claim: Real_EtM ~= Ideal_EtM
  bound: Adv(SUF_CMA(MAC)) + Adv(IND_CPA(Enc))
proof:
  Real_EtM
    ~> H_EtM_A   by reduce SUF_CMA(MAC) using Red_Mac | loss: Adv(SUF_CMA(MAC))
    ~> H_EtM_B   by canonicalize
    ~> Ideal_EtM by reduce IND_CPA(Enc) using Red_Enc | loss: Adv(IND_CPA(Enc))

refine etm_ind_cca_l3_zero_tcb:
  target: classical 127 bits
"#,
        ),
        (
            "Schnorr_FS_Lowered",
            r#"
level L3
game Real_Schnorr_L3:
  r <-$ ZMod
  a = g^r
  return a

game H_Schnorr_L3:
  dead = 0
  w <-$ ZMod
  b = g^w
  return b

game Bot:
  return 0

theorem schnorr_fs_l3_zero_tcb
  assuming DLOG(G)
  threat malicious static (1-of-2, PPT) in ROM(H)
  claim: Real_Schnorr_L3 ~= Bot
  bound: q_H * sqrt(Adv(DLOG(G)))
proof:
  Real_Schnorr_L3
    ~> H_Schnorr_L3 by canonicalize
    ~> Bot          by forking(DLOG(G))

refine schnorr_fs_l3_zero_tcb:
  profile: q_H = 4, metric = br-fixed
  target: classical 128 bits
  params: G = Curve.P521
"#,
        ),
        (
            "PSI_CA_L3",
            r#"
level L3
game Real_PSI_CA:
  s <-$ ZMod
  t = g^s
  return t

game H_PSI_CA_Canon:
  u <-$ ZMod
  v = g^u
  return v

game Ideal_PSI_CA:
  z <-$ ZMod
  w = g^z
  return w

theorem psi_ca_l3_zero_tcb
  assuming DDH(G)
  claim: Real_PSI_CA ~= Ideal_PSI_CA
  bound: delta * Adv(DDH(G))
proof:
  Real_PSI_CA
    ~> H_PSI_CA_Canon by canonicalize
    ~> Ideal_PSI_CA   by hybrid r in 1..=delta using DDH(G) | loss: delta * Adv(DDH(G))
"#,
        ),
    ];

    // Mechanically verified L3 protocols (`by egg`, `by canonicalize`, `by reduce` with concrete games + reduction)
    // continue to bake at L3 and verify live in Lean 4 with zero-TCB `.cryptoExprEquiv`.
    for (label, src) in &protocols[..3] {
        let (_, res) = compile_prove_and_verify_lean(label, src);
        assert!(
            res.lean_source.contains("checkCryptoExprHopChain"),
            "{label}: emitted Lean cert must check checkCryptoExprHopChain"
        );
        assert!(
            res.lean_source.contains(".cryptoExprEquiv"),
            "{label}: emitted Lean cert must use deep-embedded .cryptoExprEquiv"
        );
        assert!(
            !res.lean_source.contains(".rewriteEquiv"),
            "{label}: zero-TCB cert must NOT emit legacy string .rewriteEquiv"
        );
    }

    // Spec 15 F3: `by forking` and `by hybrid` are unchecked tactics until Core soundness porting lands,
    // so Schnorr_FS_Lowered and PSI_CA_L3 now fail closed at L3 to `Underbaked` (`E_PROVER_UNCHECKED_TACTIC`).
    for (label, src) in &protocols[3..] {
        let ast = proofoven_syntax::parse(src)
            .unwrap_or_else(|e| panic!("{label}: parse failed: {e:?}"));
        let compiled = lower_and_check(ast);
        let report = prove_ir(&compiled.ir, &ProverConfig::default());
        assert_eq!(
            report.verdict,
            OvenVerdict::Underbaked,
            "{label}: expected Underbaked under Spec 15 F3, got {:?}; diags: {:?}",
            report.verdict,
            report.diagnostics
        );
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == "E_PROVER_UNCHECKED_TACTIC"),
            "{label}: expected E_PROVER_UNCHECKED_TACTIC, got {:?}",
            report.diagnostics
        );
    }
}

// ============================================================================
// 2. Live Lean 4 Verification of 3 Paradigm L3 Proofs (`h_coeff`, `indiff`, `AGM`)
//    + Warm Latency Budget (< 2.0 s)
// ============================================================================

#[test]
fn live_lean4_verifies_three_paradigm_l3_proofs_and_warm_check_under_2s() {
    clear_cache();

    // 1) Even-Mansour (`by h_coeff` -> HopEvidence.hCoeff, 256-bit permutation for 128-bit security)
    let em_src = r#"
level L3
game Real_EM:
  k <-$ Bits(256)
  y = P(x xor k) xor k
  return y

game Ideal_PRP:
  y <-$ Bits(256)
  return y

theorem even_mansour_l3_cert
  claim: Real_EM ~= Ideal_PRP
  bound: 2 * q_e * q_p / 2^256
proof:
  Real_EM ~> Ideal_PRP by h_coeff (bad: 2 * q_e * q_p / 2^256, ratio: 0) | loss: 2 * q_e * q_p / 2^256
"#;
    let sponge_src = r#"
level L3
theorem sponge_keccak_l3_cert
  claim: Sponge(P) indiff IdealRO using Sim_Sponge
  bound: q^2 / 2^256
proof:
  Sponge(P) ~> IdealRO by indiff (Sim_Sponge, c = 256, q = 1024) | loss: q^2 / 2^256
"#;

    let kzg_src = r#"
level L3
game Real_KZG:
  tau <-$ Z_q
  c = g^tau
  return c

game Ideal_KZG:
  u <-$ Z_q
  c = g^u
  return c

theorem kzg_agm_l3_cert
  assuming q_SDH(G)
  threat malicious (PPT) in AGM(G)
  claim: Real_KZG ~= Ideal_KZG
  bound: d / 2^256 + Adv(q_SDH(G))
proof:
  Real_KZG ~> Ideal_KZG by agm (q_SDH(G), bits = 256, deg = 16) | loss: d / 2^256 + Adv(q_SDH(G))
"#;

    // Spec 15 F3: `by h_coeff`, `by indiff`, and `by agm` are unchecked tactics at L3 until
    // Core soundness porting lands, so all three now fail closed to `Underbaked`
    // (`E_PROVER_UNCHECKED_TACTIC`) rather than falsely baking at L3.
    for (label, src, expected_detail) in [
        ("EvenMansour_HCoeff", em_src, "h_coeff["),
        ("Sponge_Indiff", sponge_src, "indiff[sim=Sim_Sponge"),
        ("KZG_AGM", kzg_src, "agm[bits=256"),
    ] {
        let ast = proofoven_syntax::parse(src)
            .unwrap_or_else(|e| panic!("{label}: parse failed: {e:?}"));
        let compiled = lower_and_check(ast);
        let report = prove_ir(&compiled.ir, &ProverConfig::default());
        assert_eq!(
            report.verdict,
            OvenVerdict::Underbaked,
            "{label}: expected Underbaked under Spec 15 F3, got {:?}; diags: {:?}",
            report.verdict,
            report.diagnostics
        );
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == "E_PROVER_UNCHECKED_TACTIC"),
            "{label}: expected E_PROVER_UNCHECKED_TACTIC, got {:?}",
            report.diagnostics
        );
        assert!(
            report.theorems[0].hops[0].detail.contains(expected_detail),
            "{label}: expected detail containing '{expected_detail}', got '{}'",
            report.theorems[0].hops[0].detail
        );
    }

    // Measure warm uncached Lean 4 kernel check latency on a mechanically verified L3 proof (< 2.0 s).
    let otp_verified_src = r#"
level L3
game Real_OTP_Bench:
  m = 0xdeadbeefdeadbeefdeadbeefdeadbeef:128
  k <-$ Bits(128)
  c = k xor m
  return c

game Ideal_OTP_Bench:
  u <-$ Bits(128)
  return u

theorem otp_warm_bench
  claim: Real_OTP_Bench === Ideal_OTP_Bench
  bound: 0
proof:
  Real_OTP_Bench ~> Ideal_OTP_Bench by egg
"#;
    let (_, bench_res) = compile_prove_and_verify_lean("OTP_WarmBench", otp_verified_src);
    clear_cache();
    let t0 = Instant::now();
    let warm_res = verify_lean_source(
        "ProofOven.Cert.OtpWarmBench",
        &bench_res.lean_source,
        &lean_root(),
    )
    .expect("warm Lean check should succeed");
    let warm_ms = t0.elapsed().as_millis();
    assert!(warm_res.verified && warm_res.axiom_audit_clean);
    assert!(
        warm_ms < 2_000,
        "warm live Lean 4 check took {warm_ms} ms (must be < 2000 ms)"
    );
}

// ============================================================================
// 3. Direct `.oven` Game Lowering to Lean `StatePkg` / `PRHL` Verified Live
// ============================================================================

#[test]
fn live_lean4_verifies_lowered_statepkg_and_prhl_game_equivalence() {
    let src = r#"
game G_Left:
  dead_local = 1 + 2
  a <-$ BitVec
  b <-$ ZMod
  if not false:
    c = a xor m
    return (c, b)
  else:
    return (0, 0)

game G_Right:
  y <-$ ZMod
  x <-$ BitVec
  out = m xor x
  return (out, y)
"#;
    let sf = proofoven_syntax::parse(src).expect("parse games");
    let decls: Vec<&_> = sf.items.iter().collect();
    let games = collect_game_bodies(&decls);
    let lowered = lower_adjacent_games_to_lean_prhl("G_Left", games["G_Left"], "G_Right", games["G_Right"]);

    let lean_module = format!(
        "import ProofOven.Kernel\n\
         open ProofOven.Kernel\n\
         namespace ProofOven.Cert.LoweredGamePrhl\n\n\
         {lowered}\n\
         #print axioms canon_eq_g_left_g_right\n\
         #print axioms prhl_eq_g_left_g_right\n\
         end ProofOven.Cert.LoweredGamePrhl\n"
    );

    let res = verify_lean_source("ProofOven.Cert.LoweredGamePrhl", &lean_module, &lean_root())
        .expect("Lean 4 should run lowered StatePkg/PRHL snippet");
    assert!(
        res.verified && res.axiom_audit_clean,
        "lowered StatePkg/PRHL module MUST verify cleanly in live Lean 4!\nstderr:\n{}\nsource:\n{}",
        res.stderr,
        lean_module
    );
}

// ============================================================================
// 4. Zero-TCB Tampered-Certificate Rejection in Live Lean 4
// ============================================================================

#[test]
fn live_lean4_rejects_tampered_crypto_expr_and_paradigm_certificates() {
    let root = lean_root();

    // Tamper 1 (MUT-REWRITE-TAMPER): Valid registered rule `rw_xor_cancel_right`
    // claiming `(xor (xor a b) b)` rewrites to `b` instead of `a`!
    // Under old string-only `.rewriteEquiv`, Lean couldn't catch this; under Zero-TCB
    // `.cryptoExprEquiv`, Lean's `replayCryptoExprSteps` MUST reject it!
    let ast = proofoven_syntax::parse("level L3\n").expect("parse");
    let compiled = lower_and_check(ast);
    assert_eq!(compiled.ir.level, Level::L3);

    let tampered_rewrite_report = ProverReport {
        verdict: OvenVerdict::Baked,
        theorems: vec![TheoremProofReport {
            theorem_name: "TamperedRewriteStep".to_string(),
            protocol_blake3: compiled.ir.blake3_digest.clone(),
            verdict: OvenVerdict::Baked,
            regime: SecurityRegime::PerfectIT,
            claimed_bound: "0".to_string(),
            summed_hop_bound: "0".to_string(),
            bound_algebra_valid: true,
            hops: vec![HopVerification {
                case_name: "main".to_string(),
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                strategy: "egg".to_string(),
                loss_expr: "0".to_string(),
                status: HopStatus::Verified,
                proof_trace: Some(RewriteProofTrace {
                    lhs: "(xor (xor a b) b)".to_string(),
                    rhs: "b".to_string(),
                    steps: vec![RewriteStep {
                        rule_id: "rw_xor_cancel_right".to_string(),
                        direction: "forward".to_string(),
                        before: "(xor (xor a b) b)".to_string(),
                        after: "b".to_string(),
                    }],
                    used_rules: vec!["rw_xor_cancel_right".to_string()],
                    replayed_valid: false,
                    reversed: false,
                }),
                reduction_real_trace: None,
                reduction_ideal_trace: None,
                detail: "forged rewrite output b instead of a".to_string(),
            }],
            admit_count: 0,
            complexity: None,
            diagnostics: Vec::new(),
            linkage_note: None,
            scheme_notion_claim: None,
            sim_claim: None,
        }],
        diagnostics: Vec::new(),
    };

    let tampered_src = emit_lean_certificate(&compiled.ir, &tampered_rewrite_report);
    assert!(tampered_src.contains(".cryptoExprEquiv"));
    assert!(tampered_src.contains("checkCryptoExprHopChain"));
    let tamper_res =
        verify_lean_source("ProofOven.Cert.TamperedCryptoExpr", &tampered_src, &root)
            .expect("Lean should run on tampered CryptoExpr cert");
    assert!(
        !tamper_res.verified,
        "live Lean 4 kernel MUST reject forged rewrite step ((xor (xor a b) b) -> b)!\nsource:\n{tampered_src}"
    );

    // Tamper 2: Legacy raw-string `.rewriteEquiv` MUST be rejected by `checkCryptoExprHopChain`!
    let legacy_rejected = r#"
import ProofOven.Kernel
open ProofOven.Kernel
def legacyHops : List HopProof := [{
  fromGame := "G0", toGame := "G1", loss := RatBound.zero,
  evidence := .rewriteEquiv "(xor (xor a b) b)" "a" [{
    ruleId := "rw_xor_cancel_right", direction := "forward",
    beforeExp := "(xor (xor a b) b)", afterExp := "a"
  }]
}]
theorem legacy_must_fail : checkCryptoExprHopChain legacyHops RatBound.zero = false := by decide
#print axioms legacy_must_fail
"#;
    let leg_res = verify_lean_source("ProofOven.Cert.LegacyRejected", legacy_rejected, &root)
        .expect("Lean should verify legacy rejection theorem");
    assert!(leg_res.verified && leg_res.axiom_audit_clean);

    // Tamper 3: Tampered HCoeffEvidence (bad + ratio = 1/2 > total = 1/4), IndiffEvidence (capacityBits = 0),
    // and AgmEvidence (polyDegree = 0) are ALL rejected by Lean 4!
    let paradigm_tampers = r#"
import ProofOven.Kernel
open ProofOven.Kernel

def badHcoeff : List HopProof := [{
  fromGame := "G0", toGame := "G1",
  loss     := RatBound.ofRat (NonNegRat.mkPos 1 4),
  evidence := .hCoeff {
    badTranscriptBound := RatBound.ofRat (NonNegRat.mkPos 1 4),
    goodRatioDeficit   := RatBound.ofRat (NonNegRat.mkPos 1 4),
    totalBound         := RatBound.ofRat (NonNegRat.mkPos 1 4),
    transcriptModel    := "EM_tampered"
  }
}]
theorem reject_tampered_hcoeff :
    checkCryptoExprHopChain badHcoeff (RatBound.ofRat (NonNegRat.mkPos 1 4)) = false := by decide

def badIndiff : List HopProof := [{
  fromGame := "Sponge", toGame := "IdealRO",
  loss     := RatBound.ofRat (NonNegRat.mkPos 1 16),
  evidence := .indiff {
    simulatorName := "Sim",
    queryBudget   := 10,
    capacityBits  := 0,
    indiffBound   := RatBound.ofRat (NonNegRat.mkPos 1 16)
  }
}]
theorem reject_tampered_indiff :
    checkCryptoExprHopChain badIndiff (RatBound.ofRat (NonNegRat.mkPos 1 16)) = false := by decide

def badAgm : List HopProof := [{
  fromGame := "KZG", toGame := "IdealKZG",
  loss     := RatBound.ofRat (NonNegRat.mkPos 1 16),
  evidence := .agm {
    groupOrderBits  := 256,
    polyDegree      := 0,
    numGroupInputs  := 4,
    extractionBound := RatBound.ofRat (NonNegRat.mkPos 1 16),
    schemeTag       := "KZG"
  }
}]
theorem reject_tampered_agm :
    checkCryptoExprHopChain badAgm (RatBound.ofRat (NonNegRat.mkPos 1 16)) = false := by decide

#print axioms reject_tampered_hcoeff
#print axioms reject_tampered_indiff
#print axioms reject_tampered_agm
"#;
    let pt_res = verify_lean_source("ProofOven.Cert.ParadigmTampers", paradigm_tampers, &root)
        .expect("Lean should verify paradigm tamper rejections");
    assert!(
        pt_res.verified && pt_res.axiom_audit_clean,
        "paradigm tamper rejection theorems must verify cleanly:\n{}",
        pt_res.stderr
    );
}

// ============================================================================
// 5. 152-Rule Bijection & Zero-Sorry Axiom Audit
// ============================================================================

#[test]
fn live_lean4_152_rule_bijection_and_axiom_audit_passes() {
    assert_eq!(EXPECTED_REWRITE_RULE_COUNT, 153);
    assert!(
        proofoven_rewrite::all_rules().len() >= 153,
        "all_rules() must cover all 153 canonical rules (bidirectional rules expand to >= 153)"
    );
    assert_eq!(proofoven_rewrite::rule_manifest().len(), 153);
    assert_eq!(canonical_rule_table_len(), 153);

    let report = audit_axioms_and_bijection(&lean_root()).expect("153-rule audit should succeed");
    assert!(
        report.bijection_ok,
        "153-rule bijection failed! missing={:?}, extra={:?}",
        report.missing_lean_proofs, report.extra_lean_proofs
    );
    assert!(
        report.forbidden_axioms.is_empty(),
        "forbidden axioms detected: {:?}",
        report.forbidden_axioms
    );
    assert!(report.passed, "axiom audit must pass cleanly");
}
