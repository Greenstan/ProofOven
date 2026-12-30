use std::path::PathBuf;

use proofoven_ir::{lower_and_check, OvenVerdict, Severity};
use proofoven_prover::{prove_ir, ProverConfig, ProverReport};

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

fn compile_and_prove(src: &str, cfg: &ProverConfig) -> ProverReport {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}\nsource:\n{src}"));
    let compiled = lower_and_check(ast);
    prove_ir(&compiled.ir, cfg)
}

fn compile_and_prove_strict(src: &str) -> ProverReport {
    compile_and_prove(
        src,
        &ProverConfig {
            strict_l3: true,
            cli_strict: true,
            ..ProverConfig::default()
        },
    )
}

fn all_diags(rep: &ProverReport) -> Vec<&proofoven_ir::DiagnosticEnvelope> {
    let mut out: Vec<_> = rep.diagnostics.iter().collect();
    for t in &rep.theorems {
        for d in &t.diagnostics {
            out.push(d);
        }
    }
    out
}

// ============================================================================
// 1. PRF-05: ProofItem::Stmt Validation (undefined calls + div/mod by zero)
// ============================================================================

#[test]
fn prf05_undefined_function_call_in_proof_emits_e_name_undefined() {
    let src = r#"
level L3
game G0:
  x <-$ Z_q
  return x

game G1:
  x <-$ Z_q
  return x

theorem bad_proof_call
  claim: G0 === G1
  bound: 0
proof:
  x = totally_undefined_function(1)
  G0 ~> G1 by egg | loss: 0
"#;
    let rep = compile_and_prove_strict(src);
    let diags = all_diags(&rep);
    let undef = diags
        .iter()
        .find(|d| d.code == "E_NAME_UNDEFINED")
        .unwrap_or_else(|| panic!("expected E_NAME_UNDEFINED, got: {diags:?}"));
    assert_eq!(undef.severity, Severity::Error);
    assert_eq!(undef.verdict_impact, OvenVerdict::Raw);
    assert!(
        undef.message.contains("totally_undefined_function"),
        "unexpected message: {}",
        undef.message
    );
    assert_eq!(rep.verdict, OvenVerdict::Raw);
}

#[test]
fn prf05_div_and_mod_by_zero_in_proof_emits_e_type_mismatch() {
    let src = r#"
level L3
game G0:
  x <-$ Z_q
  return x

game G1:
  x <-$ Z_q
  return x

theorem bad_proof_div_zero
  claim: G0 === G1
  bound: 0
proof:
  y = 1 / 0
  z = 7 % 0
  G0 ~> G1 by egg | loss: 0
"#;
    let rep = compile_and_prove_strict(src);
    let diags = all_diags(&rep);
    let div_errs: Vec<_> = diags
        .iter()
        .filter(|d| d.code == "E_TYPE_MISMATCH")
        .collect();
    assert!(
        div_errs.len() >= 2,
        "expected at least 2 E_TYPE_MISMATCH errors (for `/ 0` and `% 0`), got: {diags:?}"
    );
    for e in &div_errs {
        assert_eq!(e.severity, Severity::Error);
        assert_eq!(e.verdict_impact, OvenVerdict::Raw);
        assert_eq!(
            e.message,
            "division or remainder by zero inside proof statement"
        );
    }
    assert_eq!(rep.verdict, OvenVerdict::Raw);
}

#[test]
fn prf05_valid_proof_stmts_calling_declared_and_builtin_fns_have_zero_errors() {
    let src = r#"
level L3
fn helper_fn(a: Int) -> Int:
  return a + 1

game G0:
  x <-$ Z_q
  return x

game G1:
  x <-$ Z_q
  return x

theorem ok_proof_stmts
  claim: G0 === G1
  bound: 0
proof:
  a = helper_fn(41)
  b = max(a, 10)
  h = SHA256(b)
  G0 ~> G1 by egg | loss: 0
"#;
    let rep = compile_and_prove_strict(src);
    let diags = all_diags(&rep);
    assert!(
        !diags
            .iter()
            .any(|d| d.code == "E_NAME_UNDEFINED" || d.code == "E_TYPE_MISMATCH"),
        "legitimate proof statements must not emit E_NAME_UNDEFINED or E_TYPE_MISMATCH: {diags:?}"
    );
}

#[test]
fn prf05_and_prf06_audit_t_sloppy_fixture_is_caught() {
    let path = repo_root().join("tests/audit/audit-5/t_sloppy.oven");
    if !path.is_file() {
        return;
    }
    let src = std::fs::read_to_string(&path).expect("read t_sloppy.oven");
    let rep = compile_and_prove_strict(&src);
    let diags = all_diags(&rep);
    assert!(
        diags.iter().any(|d| d.code == "E_NAME_UNDEFINED"),
        "t_sloppy must emit E_NAME_UNDEFINED: {diags:?}"
    );
    assert!(
        diags.iter().any(|d| d.code == "E_TYPE_MISMATCH"),
        "t_sloppy must emit E_TYPE_MISMATCH for `1 / 0`: {diags:?}"
    );
    assert!(
        diags.iter().any(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION"),
        "t_sloppy must emit E_PROVER_UNKNOWN_ASSUMPTION: {diags:?}"
    );
    assert_eq!(rep.verdict, OvenVerdict::Raw);
}

// ============================================================================
// 2. PRF-06: Assumption Resolution & Parameter Matching
// ============================================================================

#[test]
fn prf06_unknown_theorem_assumption_emits_e_prover_unknown_assumption() {
    let src = r#"
level L3
game Real_G:
  x <-$ Z_q
  return x

game Ideal_G:
  x <-$ Z_q
  return x

theorem unknown_assump_thm
  assuming TotallyMadeUpAssumption(42)
  claim: Real_G ~=_c Ideal_G
  bound: Adv(TotallyMadeUpAssumption(42))
proof:
  Real_G ~> Ideal_G by reduce TotallyMadeUpAssumption(42) using Red_Fake | loss: Adv(TotallyMadeUpAssumption(42))
"#;
    let rep = compile_and_prove_strict(src);
    let diags = all_diags(&rep);
    let unk = diags
        .iter()
        .find(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION")
        .unwrap_or_else(|| panic!("expected E_PROVER_UNKNOWN_ASSUMPTION, got: {diags:?}"));
    assert_eq!(unk.severity, Severity::Error);
    assert_eq!(unk.verdict_impact, OvenVerdict::Underbaked);
    assert!(
        unk.message.contains("TotallyMadeUpAssumption"),
        "unexpected message: {}",
        unk.message
    );
    assert_ne!(rep.verdict, OvenVerdict::Baked);
}

#[test]
fn prf06_unknown_protocol_assumption_nope_in_mf08_emits_e_prover_unknown_assumption() {
    let mf08_path = repo_root().join(
        "specs/15-semantic-core-and-security-notions/fixtures/must_fail/mf08_typos_and_undefined.oven",
    );
    let src = std::fs::read_to_string(&mf08_path).expect("read mf08");
    let rep = compile_and_prove_strict(&src);
    let diags = all_diags(&rep);
    let unk = diags
        .iter()
        .find(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION" && d.message.contains("NOPE"))
        .unwrap_or_else(|| panic!("expected E_PROVER_UNKNOWN_ASSUMPTION for NOPE(G), got: {diags:?}"));
    assert_eq!(unk.severity, Severity::Error);
    assert_eq!(unk.verdict_impact, OvenVerdict::Underbaked);
    assert_eq!(rep.verdict, OvenVerdict::Underbaked);
}

#[test]
fn prf06_contradictory_assumption_params_do_not_match() {
    let src = r#"
level L3
game Real_EG:
  x <-$ Z_q
  y <-$ Z_q
  return (g^x, g^y, g^(x * y))

game Ideal_EG:
  x <-$ Z_q
  y <-$ Z_q
  z <-$ Z_q
  return (g^x, g^y, g^z)

reduction Red_EG(ch) for DDH(G2):
  return ch

theorem ddh_param_mismatch
  assuming DDH(G1)
  claim: Real_EG ~=_c Ideal_EG
  bound: Adv(DDH(G1))
proof:
  Real_EG ~> Ideal_EG by reduce DDH(G2) using Red_EG | loss: Adv(DDH(G2))
"#;
    let rep = compile_and_prove_strict(src);
    let diags = all_diags(&rep);
    assert!(
        diags.iter().any(|d| d.code == "E_PROVER_UNSAT_OBLIGATION"),
        "assuming DDH(G1) must NOT satisfy `by reduce DDH(G2)`; expected E_PROVER_UNSAT_OBLIGATION, got: {diags:?}"
    );
    assert_eq!(rep.verdict, OvenVerdict::Burnt);
}

#[test]
fn prf06_declared_custom_assumption_and_standard_ddh_pass_cleanly() {
    let src = r#"
level L3
assumption MyCustomAssump:
  game Real:
    s <-$ BitVec
    return (s, mask_real(s))
  game Ideal:
    s <-$ BitVec
    t <-$ BitVec
    return (s, t)

game G_Start:
  s <-$ BitVec
  return (s, mask_real(s) xor m)

game G_End:
  s <-$ BitVec
  t <-$ BitVec
  return (s, t xor m)

reduction Red_Custom(ch) for MyCustomAssump:
  (u, v) = ch
  return (u, v xor m)

theorem custom_assump_ok
  assuming MyCustomAssump
  claim: G_Start ~=_c G_End
  bound: Adv(MyCustomAssump)
proof:
  G_Start ~> G_End by reduce MyCustomAssump using Red_Custom | loss: Adv(MyCustomAssump)

game EG_Real:
  x <-$ Z_q
  y <-$ Z_q
  return (g^x, g^y, g^(x * y))

game EG_Ideal:
  x <-$ Z_q
  y <-$ Z_q
  z <-$ Z_q
  return (g^x, g^y, g^z)

reduction Red_DDH(ch) for DDH(G):
  return ch

theorem std_ddh_ok
  assuming DDH(G)
  claim: EG_Real ~=_c EG_Ideal
  bound: Adv(DDH(G))
proof:
  EG_Real ~> EG_Ideal by reduce DDH(G) using Red_DDH | loss: Adv(DDH(G))
"#;
    let rep = compile_and_prove_strict(src);
    let diags = all_diags(&rep);
    assert!(
        !diags.iter().any(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION"),
        "declared MyCustomAssump and standard DDH(G) must resolve cleanly: {diags:?}"
    );
    assert_eq!(rep.verdict, OvenVerdict::Baked, "diags: {diags:?}");
}

#[test]
fn prf06_one_side_parameterless_assumption_still_matches() {
    let src = r#"
level L3
game EG_Real:
  x <-$ Z_q
  y <-$ Z_q
  return (g^x, g^y, g^(x * y))

game EG_Ideal:
  x <-$ Z_q
  y <-$ Z_q
  z <-$ Z_q
  return (g^x, g^y, g^z)

reduction Red_DDH(ch) for DDH:
  return ch

theorem ddh_compat_ok
  assuming DDH(G)
  claim: EG_Real ~=_c EG_Ideal
  bound: Adv(DDH(G))
proof:
  EG_Real ~> EG_Ideal by reduce DDH using Red_DDH | loss: Adv(DDH(G))
"#;
    let rep = compile_and_prove_strict(src);
    let diags = all_diags(&rep);
    assert!(
        !diags
            .iter()
            .any(|d| d.code == "E_PROVER_UNSAT_OBLIGATION" || d.code == "E_PROVER_UNKNOWN_ASSUMPTION"),
        "DDH(G) should still match parameterless DDH when one side omits params: {diags:?}"
    );
    assert_eq!(rep.verdict, OvenVerdict::Baked, "diags: {diags:?}");
}

// ============================================================================
// 3. L2 Fail-Closed Unknown Assumptions & `refine estimators:` Soundness
// ============================================================================

#[test]
fn l2_unknown_assumption_with_pollard_rho_estimator_override_is_rejected_underbaked() {
    let src = r#"
level L2
import std.assump.{DDH, CDH}

module ElGamalProof(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  theorem elgamal_ind_cpa
    assuming PPHH(G)
    threat   passive (1-of-2, PPT)
    claim:   ElGamal_Real ~= ElGamal_Ideal
    bound:   Adv(PPHH(G))
  proof:
    ElGamal_Real
      ~> ElGamal_Ideal by reduce PPHH(G) using Red_ElGamal | loss: Adv(PPHH(G))

  refine elgamal_ind_cpa:
    profile: q_H = 1, metric = br-fixed
    target: classical 128 bits
    params: G = P256
    estimators:
      PPHH(G) = PollardRho
"#;
    let rep = compile_and_prove(src, &ProverConfig::default());
    let diags = all_diags(&rep);
    assert_eq!(
        rep.verdict,
        OvenVerdict::Underbaked,
        "L2 arbitrary assumption PPHH(G) with estimators override MUST fail closed as Underbaked: {diags:?}"
    );
    let unk = diags
        .iter()
        .find(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION" && d.message.contains("PPHH"))
        .unwrap_or_else(|| panic!("expected E_PROVER_UNKNOWN_ASSUMPTION for PPHH(G), got: {diags:?}"));
    assert_eq!(unk.severity, Severity::Error);
    assert_eq!(unk.verdict_impact, OvenVerdict::Underbaked);

    let thm = &rep.theorems[0];
    let est = thm.complexity.as_ref().expect("complexity estimate");
    assert_eq!(est.components[0].estimator, "UnknownAssumption(unmodeled)");
    assert_eq!(est.components[0].direct_classical_bits, 0.0);
}

#[test]
fn l2_unknown_assumption_without_estimators_is_rejected_underbaked() {
    let src = r#"
level L2
import std.assump.{DDH, CDH}

module ElGamalProof(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  theorem elgamal_ind_cpa
    assuming PPHH(G)
    threat   passive (1-of-2, PPT)
    claim:   ElGamal_Real ~= ElGamal_Ideal
    bound:   Adv(PPHH(G))
  proof:
    ElGamal_Real
      ~> ElGamal_Ideal by reduce PPHH(G) using Red_ElGamal | loss: Adv(PPHH(G))

  refine elgamal_ind_cpa:
    profile: q_H = 1, metric = br-fixed
    target: classical 128 bits
    params: G = P256
"#;
    let rep = compile_and_prove(src, &ProverConfig::default());
    let diags = all_diags(&rep);
    assert_eq!(
        rep.verdict,
        OvenVerdict::Underbaked,
        "L2 arbitrary assumption PPHH(G) without estimators MUST fail closed as Underbaked: {diags:?}"
    );
    assert!(
        diags
            .iter()
            .any(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION" && d.verdict_impact == OvenVerdict::Underbaked),
        "expected E_PROVER_UNKNOWN_ASSUMPTION (Underbaked), got: {diags:?}"
    );
    let est = rep.theorems[0].complexity.as_ref().expect("complexity estimate");
    assert_eq!(est.components[0].estimator, "UnknownAssumption(unmodeled)");
    assert_eq!(est.components[0].direct_classical_bits, 0.0);
}

#[test]
fn refine_estimators_mismatched_family_emits_e_refine_param_mismatch() {
    let src = r#"
level L2
import std.assump.DDH

module MismatchDemo(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  theorem ddh_with_coresvp
    assuming DDH(G)
    threat   passive (1-of-2, PPT)
    claim:   ElGamal_Real ~= ElGamal_Ideal
    bound:   Adv(DDH(G))
  proof:
    ElGamal_Real
      ~> ElGamal_Ideal by reduce DDH(G) using Red_ElGamal | loss: Adv(DDH(G))

  refine ddh_with_coresvp:
    target: classical 128 bits
    params: G = P256
    estimators:
      DDH(G) = CoreSVP

  theorem mlwe_with_pollard_rho
    assuming MLWE
    threat   passive (1-of-2, PPT)
    claim:   Lat_Real ~= Lat_Ideal
    bound:   Adv(MLWE)
  proof:
    Lat_Real
      ~> Lat_Ideal by reduce MLWE using Red_Lat | loss: Adv(MLWE)

  refine mlwe_with_pollard_rho:
    target: classical 128 bits
    estimators:
      MLWE = PollardRho
"#;
    let rep = compile_and_prove(src, &ProverConfig::default());
    assert_eq!(rep.verdict, OvenVerdict::Underbaked);

    for thm_name in ["ddh_with_coresvp", "mlwe_with_pollard_rho"] {
        let thm = rep
            .theorems
            .iter()
            .find(|t| t.theorem_name == thm_name)
            .unwrap();
        assert_eq!(
            thm.verdict,
            OvenVerdict::Underbaked,
            "{thm_name}: {:?}",
            thm.diagnostics
        );
        assert!(
            thm.diagnostics
                .iter()
                .any(|d| d.code == "E_REFINE_PARAM_MISMATCH"),
            "{thm_name} expected E_REFINE_PARAM_MISMATCH, got: {:?}",
            thm.diagnostics
        );
    }
}

#[test]
fn l2_explicitly_declared_custom_assumption_is_accepted_cleanly() {
    let src = r#"
level L2
module CustomDemo(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)

  assumption MyCustomAssump(G):
    game Real:
      x <-$ Z_q
      return x
    game Ideal:
      x <-$ Z_q
      return x

  theorem custom_ok
    assuming MyCustomAssump(G)
    threat   passive (1-of-2, PPT)
    claim:   Real_C ~= Ideal_C
    bound:   Adv(MyCustomAssump(G))
  proof:
    Real_C
      ~> Ideal_C by reduce MyCustomAssump(G) using Red_C | loss: Adv(MyCustomAssump(G))

  refine custom_ok:
    target: classical 128 bits
    params: G = P256
"#;
    let rep = compile_and_prove(src, &ProverConfig::default());
    let diags = all_diags(&rep);
    assert!(
        !diags.iter().any(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION"),
        "explicitly declared MyCustomAssump(G) must be accepted cleanly: {diags:?}"
    );
    assert_eq!(
        rep.verdict,
        OvenVerdict::ParBaked,
        "L2 opaque reduction with declared assumption should be ParBaked, got: {diags:?}"
    );

    // DEEP-LAT-03: an upward `estimators:` override on an unverified custom assumption
    // must be rejected with `E_REFINE_PARAM_MISMATCH`.
    let src_override = format!(
        "{src}\n"
    )
    .replace(
        "    params: G = P256\n",
        "    params: G = P256\n    estimators:\n      MyCustomAssump(G) = PollardRho\n",
    );
    let rep_ov = compile_and_prove(&src_override, &ProverConfig::default());
    let diags_ov = all_diags(&rep_ov);
    assert!(
        diags_ov.iter().any(|d| d.code == "E_REFINE_PARAM_MISMATCH"),
        "upward estimator override on custom assumption must fail DEEP-LAT-03: {diags_ov:?}"
    );
    assert_eq!(rep_ov.verdict, OvenVerdict::Underbaked);
}
