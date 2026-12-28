//! Spec 15 Slice 1 tests:
//! - Real `.oven` stdlib declarations (`std.notions.IND_CPA`, `std.assump.DDH`)
//! - IR reduction-method name & type checking (`TopDecl::Reduction { methods, .. }`)
//! - Prover `claim: <Scheme> is <Notion>` recognition, linkage & soundness guardrails.

use proofoven_ir::{lower_and_check, OvenVerdict, Severity};
use proofoven_prover::prover::{STD_ASSUMP_DDH_SRC, STD_NOTION_IND_CPA_SRC};
use proofoven_prover::{prove_ir, ProverConfig, SchemeNotionClaimInfo};
use proofoven_syntax::{parse, TopDecl};

const ELGAMAL_DEMO_SRC: &str = r#"
level L3
import std.notions.IND_CPA
import std.assump.DDH

module ElGamalDemo(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  scheme MyElGamal is PKE:
    keygen() -> (G.Elem, G.Scalar):
      sk <-$ G.Scalar
      return (G.g ^ sk, sk)
    encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      r <-$ G.Scalar
      return (G.g ^ r, m * pk ^ r)
    decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
      (c1, c2) = c
      return c2 * (c1 ^ sk)^-1

  reduction R(A) for DDH(G):
    distinguish(X, Y, Z):
      (m0, m1) <- A.choose(X)
      b <-$ Bool
      b2 <- A.guess((Y, (if b then m1 else m0) * Z))
      return b2 == b

  theorem elgamal_cpa
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: MyElGamal is IND_CPA
    bound: Adv(DDH(G))
  proof:
    by reduce DDH(G) using R

  refine elgamal_cpa:
    target: classical 128 bits
    params: G = Curve.P256
"#;

#[test]
fn stdlib_ind_cpa_and_ddh_parse_with_zero_errors() {
    let ind_cpa_ast = parse(STD_NOTION_IND_CPA_SRC)
        .expect("ind_cpa.oven must parse with 0 errors");
    assert!(
        ind_cpa_ast.items.iter().any(|it| matches!(
            &it.node,
            TopDecl::Game { name, params, body, .. }
                if name == "IND_CPA" && params.len() == 2 && !body.is_empty()
        )),
        "ind_cpa.oven must declare `game IND_CPA(S: PKE, A: adversary)`"
    );

    let ddh_ast = parse(STD_ASSUMP_DDH_SRC)
        .expect("ddh.oven must parse with 0 errors");
    assert!(
        ddh_ast.items.iter().any(|it| matches!(
            &it.node,
            TopDecl::Assumption { name, params, games, .. }
                if name == "DDH" && params.len() == 1 && games.len() == 2
        )),
        "ddh.oven must declare `assumption DDH(G)` with `game Real` and `game Ideal`"
    );
}

#[test]
fn elgamal_demo_full_spec15_passes_ir_and_prover_linkage_and_fails_under_quantum() {
    let ast = parse(ELGAMAL_DEMO_SRC).expect("ElGamalDemo must parse cleanly");

    let compiled = lower_and_check(ast);
    assert!(
        compiled.diagnostics.is_empty(),
        "ElGamalDemo must pass lower_and_check with 0 errors and 0 warnings, got: {:#?}",
        compiled.diagnostics
    );

    // Classical mode: linked scheme-notion claim, 128-bit classical estimate, no W_PROVER_UNLINKED_GAMES.
    let report = prove_ir(&compiled.ir, &ProverConfig::default());
    assert_eq!(
        report.verdict,
        OvenVerdict::Baked,
        "well-formed ElGamalDemo should pass prover checks (awaiting V3 cert in bake.rs), diags: {:#?}",
        report.diagnostics
    );
    assert!(
        !report
            .diagnostics
            .iter()
            .any(|d| d.code == "W_PROVER_UNLINKED_GAMES"),
        "declared scheme claim `MyElGamal is IND_CPA` must NOT emit W_PROVER_UNLINKED_GAMES"
    );
    assert_eq!(report.theorems.len(), 1);
    let thm = &report.theorems[0];
    assert_eq!(thm.theorem_name, "elgamal_cpa");
    assert!(thm.linkage_note.is_none());
    assert_eq!(
        thm.scheme_notion_claim,
        Some(SchemeNotionClaimInfo {
            scheme_name: "MyElGamal".to_string(),
            notion_name: "IND_CPA".to_string(),
            assumption_name: "DDH(G)".to_string(),
            reduction_name: "R".to_string(),
            assumptions: vec!["DDH(G)".to_string()],
            has_bad_event_hop: false,
            is_hybrid_kem_dem: false,
            claimed_bound: "Adv(DDH(G))".to_string(),
        })
    );
    // Soundness (F1/F3): prover must NOT fabricate V1/V2 traces for `claim: S is N`.
    assert_eq!(thm.hops.len(), 1);
    assert!(thm.hops[0].proof_trace.is_none());
    assert!(thm.hops[0].reduction_real_trace.is_none());
    assert!(thm.hops[0].reduction_ideal_trace.is_none());

    let est = thm
        .complexity
        .as_ref()
        .expect("ElGamalDemo must produce a concrete complexity estimate");
    assert!(
        (est.overall_provable_bits - 128.0).abs() < 1e-6,
        "Curve.P256 classical DDH provable security must be 128.0 bits, got {}",
        est.overall_provable_bits
    );

    // Quantum mode (`--quantum`): Shor breaks DDH on Curve.P256 -> 0.0 bits & Burnt!
    let q_cfg = ProverConfig {
        quantum: true,
        ..ProverConfig::default()
    };
    let q_report = prove_ir(&compiled.ir, &q_cfg);
    assert_eq!(
        q_report.verdict,
        OvenVerdict::Burnt,
        "Curve.P256 DDH under --quantum MUST be rejected as Burnt, got: {:#?}",
        q_report.diagnostics
    );
    assert!(
        q_report
            .diagnostics
            .iter()
            .any(|d| d.code == "E_ADEQ_QUANTUM_BROKEN_ASSUMP"),
        "expected E_ADEQ_QUANTUM_BROKEN_ASSUMP under --quantum, got: {:#?}",
        q_report.diagnostics
    );
    let q_est = q_report.theorems[0]
        .complexity
        .as_ref()
        .expect("quantum mode should still report concrete estimate");
    assert!(
        q_est.overall_provable_bits <= 1e-6,
        "Curve.P256 DDH under --quantum must estimate 0.0 provable bits, got {}",
        q_est.overall_provable_bits
    );
}

#[test]
fn reduction_method_typo_variable_rejected_with_e_name_undefined() {
    for (bad_from, bad_to, expected_ident) in [
        ("if b then m1 else m0", "if b then m2 else m0", "m2"),
        ("* Z))", "* ZZ))", "ZZ"),
    ] {
        let src = ELGAMAL_DEMO_SRC.replace(bad_from, bad_to);
        assert_ne!(src, ELGAMAL_DEMO_SRC, "mutant replacement must apply");
        let ast = parse(&src).expect("mutant must parse");
        let compiled = lower_and_check(ast);
        let undef = compiled
            .diagnostics
            .iter()
            .find(|d| d.code == "E_NAME_UNDEFINED");
        assert!(
            undef.is_some(),
            "typo '{expected_ident}' inside reduction distinguish() MUST emit E_NAME_UNDEFINED, got: {:#?}",
            compiled.diagnostics
        );
        let d = undef.unwrap();
        assert_eq!(d.severity, Severity::Error);
        assert_eq!(d.verdict_impact, OvenVerdict::Raw);
        assert!(
            d.message.contains(expected_ident),
            "diagnostic should name '{expected_ident}', got: {}",
            d.message
        );
    }
}

#[test]
fn claim_undeclared_scheme_is_ind_cpa_is_rejected() {
    let src = ELGAMAL_DEMO_SRC.replace(
        "claim: MyElGamal is IND_CPA",
        "claim: UndeclaredScheme is IND_CPA",
    );
    let ast = parse(&src).expect("must parse");
    let compiled = lower_and_check(ast);
    let report = prove_ir(&compiled.ir, &ProverConfig::default());
    assert_ne!(
        report.verdict,
        OvenVerdict::Baked,
        "claim: UndeclaredScheme is IND_CPA must be rejected"
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_UNBOUND_GAME"),
        "expected E_PROVER_UNBOUND_GAME for UndeclaredScheme, got: {:#?}",
        report.diagnostics
    );
    assert!(report.theorems[0].scheme_notion_claim.is_none());
}

#[test]
fn missing_ddh_assumption_is_rejected() {
    let src = ELGAMAL_DEMO_SRC.replace("    assuming DDH(G)\n", "");
    let ast = parse(&src).expect("must parse");
    let compiled = lower_and_check(ast);
    let report = prove_ir(&compiled.ir, &ProverConfig::default());
    assert_eq!(
        report.verdict,
        OvenVerdict::Burnt,
        "missing assuming DDH(G) must be rejected as Burnt, got: {:#?}",
        report.diagnostics
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_UNSAT_OBLIGATION"),
        "expected E_PROVER_UNSAT_OBLIGATION when DDH(G) is omitted from assuming, got: {:#?}",
        report.diagnostics
    );
    assert!(report.theorems[0].scheme_notion_claim.is_none());
}

#[test]
fn undeclared_reduction_r2_is_rejected() {
    let src = ELGAMAL_DEMO_SRC.replace("by reduce DDH(G) using R", "by reduce DDH(G) using R2");
    let ast = parse(&src).expect("must parse");
    let compiled = lower_and_check(ast);
    let report = prove_ir(&compiled.ir, &ProverConfig::default());
    assert_eq!(
        report.verdict,
        OvenVerdict::Underbaked,
        "undeclared reduction R2 must be rejected as Underbaked, got: {:#?}",
        report.diagnostics
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_OPAQUE_REDUCTION"),
        "expected E_PROVER_OPAQUE_REDUCTION for undeclared R2, got: {:#?}",
        report.diagnostics
    );
    assert!(report.theorems[0].scheme_notion_claim.is_none());
}

#[test]
fn invalid_threat_on_scheme_notion_theorem_is_rejected() {
    let src = ELGAMAL_DEMO_SRC.replace(
        "threat chosen-plaintext adversary (PPT)",
        "threat banana",
    );
    let ast = parse(&src).expect("must parse");
    let compiled = lower_and_check(ast);
    assert!(
        compiled
            .diagnostics
            .iter()
            .any(|d| d.code == "E_THREAT_INVALID"),
        "lower_and_check should reject invalid threat"
    );
    let report = prove_ir(&compiled.ir, &ProverConfig::default());
    assert!(
        matches!(report.verdict, OvenVerdict::Underbaked | OvenVerdict::Burnt),
        "prover must reject invalid threat 'banana' as Underbaked or Burnt, got {:?}: {:#?}",
        report.verdict,
        report.diagnostics
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == "E_THREAT_INVALID"),
        "expected E_THREAT_INVALID from prover, got: {:#?}",
        report.diagnostics
    );
}
