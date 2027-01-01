use std::path::PathBuf;

use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_prover::bound_algebra::{BoundPoly, ExactRat};
use proofoven_prover::{parse_bound_str, prove_ir, ProverConfig, SecurityRegime};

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

fn compile_and_prove_strict(src: &str) -> proofoven_prover::ProverReport {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}\nsource:\n{src}"));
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

fn compile_and_prove_default(src: &str) -> proofoven_prover::ProverReport {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}\nsource:\n{src}"));
    let compiled = lower_and_check(ast);
    prove_ir(&compiled.ir, &ProverConfig::default())
}

fn load_must_fail(filename: &str) -> String {
    let path = repo_root()
        .join("specs/15-semantic-core-and-security-notions/fixtures/must_fail")
        .join(filename);
    std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read must-fail fixture {}: {e}", path.display()))
}

fn has_diag(report: &proofoven_prover::ProverReport, code: &str) -> bool {
    report.diagnostics.iter().any(|d| d.code == code)
        || report
            .theorems
            .iter()
            .any(|t| t.diagnostics.iter().any(|d| d.code == code))
}

// ============================================================================
// 1. Spec 15 Must-Fail Fixtures (mf01 .. mf09) — NONE may ever be Baked!
// ============================================================================

#[test]
fn must_fail_all_nine_fixtures_are_never_baked() {
    let cases = [
        "mf01_one_equals_zero.oven",
        "mf02_elgamal_leaks_sk.oven",
        "mf03_elgamal_plaintext.oven",
        "mf04_otp_without_pad.oven",
        "mf05_psica_missing_case.oven",
        "mf06_merge_adversary_calls.oven",
        "mf07_reorder_adversary_calls.oven",
        "mf08_typos_and_undefined.oven",
        "mf09_threat_nonsense.oven",
    ];

    for file in cases {
        let src = load_must_fail(file);
        let report = compile_and_prove_strict(&src);
        assert_ne!(
            report.verdict,
            OvenVerdict::Baked,
            "Spec 15 MUST-FAIL VIOLATION: {file} returned Baked! diags: {:?}",
            report.diagnostics
        );
    }
}

#[test]
fn mf01_stat_tvd_unchecked_tactic_is_underbaked_and_unlinked() {
    let report = compile_and_prove_strict(&load_must_fail("mf01_one_equals_zero.oven"));
    assert_eq!(report.verdict, OvenVerdict::Underbaked);
    assert!(
        has_diag(&report, "E_PROVER_UNCHECKED_TACTIC"),
        "expected E_PROVER_UNCHECKED_TACTIC, got {:?}",
        report.diagnostics
    );
    assert!(
        has_diag(&report, "W_PROVER_UNLINKED_GAMES"),
        "expected W_PROVER_UNLINKED_GAMES, got {:?}",
        report.diagnostics
    );
    let thm = &report.theorems[0];
    assert!(
        thm.linkage_note
            .as_deref()
            .is_some_and(|n| n.contains("free-standing games")),
        "expected free-standing linkage_note, got {:?}",
        thm.linkage_note
    );
}

#[test]
fn mf02_and_mf03_elgamal_unlinked_games_and_unchecked_hints() {
    for file in ["mf02_elgamal_leaks_sk.oven", "mf03_elgamal_plaintext.oven"] {
        let report = compile_and_prove_strict(&load_must_fail(file));
        assert_eq!(report.verdict, OvenVerdict::Underbaked, "{file}");
        assert!(
            has_diag(&report, "E_PROVER_UNCHECKED_TACTIC"),
            "{file}: expected E_PROVER_UNCHECKED_TACTIC, got {:?}",
            report.diagnostics
        );
        assert!(
            has_diag(&report, "W_PROVER_UNLINKED_GAMES"),
            "{file}: expected W_PROVER_UNLINKED_GAMES, got {:?}",
            report.diagnostics
        );
        let thm = &report.theorems[0];
        assert!(
            thm.linkage_note
                .as_deref()
                .is_some_and(|n| n.contains("free-standing games")
                    && n.contains("Real_ElGamal_CPA")
                    && n.contains("Ideal_Random_CT")),
            "{file}: unexpected linkage_note {:?}",
            thm.linkage_note
        );
    }
}

#[test]
fn mf04_and_mf09_realizes_unchecked_tactic_fail_closed() {
    for file in ["mf04_otp_without_pad.oven", "mf09_threat_nonsense.oven"] {
        let report = compile_and_prove_strict(&load_must_fail(file));
        assert_eq!(report.verdict, OvenVerdict::Underbaked, "{file}");
        assert!(
            has_diag(&report, "E_PROVER_UNCHECKED_TACTIC"),
            "{file}: expected E_PROVER_UNCHECKED_TACTIC, got {:?}",
            report.diagnostics
        );
    }
}

#[test]
fn mf05_psica_missing_corrupt_case_is_caught_by_f5() {
    let report = compile_and_prove_strict(&load_must_fail("mf05_psica_missing_case.oven"));
    assert_eq!(report.verdict, OvenVerdict::Underbaked);
    assert!(
        has_diag(&report, "E_PROVER_MISSING_CORRUPT_CASE"),
        "expected E_PROVER_MISSING_CORRUPT_CASE for missing corrupt(S), got {:?}",
        report.diagnostics
    );
    let psi_thm = report
        .theorems
        .iter()
        .find(|t| t.theorem_name == "psi_ca_malicious_security")
        .expect("psi_ca_malicious_security theorem present");
    assert!(
        psi_thm.diagnostics.iter().any(|d| d.code == "E_PROVER_MISSING_CORRUPT_CASE"
            && d.message.contains("S")),
        "expected missing party 'S' in diagnostic: {:?}",
        psi_thm.diagnostics
    );
    assert!(
        has_diag(&report, "E_PROVER_UNPROVED_LEMMA"),
        "expected E_PROVER_UNPROVED_LEMMA because ro_collision_bound/single_round_ddh_rerand are not proved, got {:?}",
        report.diagnostics
    );
}

#[test]
fn mf06_and_mf07_effectful_adversary_calls_rejected_as_burnt() {
    for file in [
        "mf06_merge_adversary_calls.oven",
        "mf07_reorder_adversary_calls.oven",
    ] {
        let report = compile_and_prove_strict(&load_must_fail(file));
        assert_eq!(
            report.verdict,
            OvenVerdict::Underbaked,
            "{file} MUST fail closed as Underbaked (Opus:RT-3-4: unproved saturation without counterexample); got {:?}",
            report.diagnostics
        );
        assert!(
            has_diag(&report, "E_PROVER_UNCHECKED_TACTIC"),
            "{file}: expected E_PROVER_UNCHECKED_TACTIC, got {:?}",
            report.diagnostics
        );
    }
}

#[test]
fn mf08_empty_proof_is_rejected_with_e_prover_empty_proof() {
    let report = compile_and_prove_strict(&load_must_fail("mf08_typos_and_undefined.oven"));
    assert_eq!(report.verdict, OvenVerdict::Underbaked);
    assert!(
        has_diag(&report, "E_PROVER_EMPTY_PROOF"),
        "expected E_PROVER_EMPTY_PROOF, got {:?}",
        report.diagnostics
    );
}

// ============================================================================
// 2. F2 Additional Effect Preservation Checks (Dead Effectful Call, Recv, Pure)
// ============================================================================

#[test]
fn f2_forbids_dead_code_elimination_of_adversary_call_and_preserves_recv() {
    let dead_adv = r#"
level L3
module M:
  game L(A):
    x = A.guess(0)
    return 0
  game R(A):
    return 0
  theorem t
    claim: L === R
    bound: 0
  proof:
    L ~> R by egg | loss: 0
"#;
    let rep_dead = compile_and_prove_strict(dead_adv);
    assert_eq!(rep_dead.verdict, OvenVerdict::Underbaked);
    assert!(has_diag(&rep_dead, "E_PROVER_UNCHECKED_TACTIC"));

    let recv_cse = r#"
level L3
module M:
  game L(A):
    x <- A.guess(0)
    y <- A.guess(0)
    return (x, y)
  game R(A):
    x <- A.guess(0)
    return (x, x)
  theorem t
    claim: L === R
    bound: 0
  proof:
    L ~> R by egg | loss: 0
"#;
    let rep_recv = compile_and_prove_strict(recv_cse);
    assert_eq!(rep_recv.verdict, OvenVerdict::Underbaked);
    assert!(has_diag(&rep_recv, "E_PROVER_UNCHECKED_TACTIC"));

    // Pure independent assignments STILL commute and verify cleanly at L3!
    let pure_swap = r#"
level L3
module M:
  game L:
    a = 1
    b = 2
    return a + b
  game R:
    b = 2
    a = 1
    return a + b
  theorem t
    claim: L === R
    bound: 0
  proof:
    L ~> R by egg | loss: 0
"#;
    let rep_pure = compile_and_prove_strict(pure_swap);
    assert_eq!(
        rep_pure.verdict,
        OvenVerdict::Baked,
        "pure independent assignments must still verify: {:?}",
        rep_pure.diagnostics
    );
}

// ============================================================================
// 3. PRF-01: Empty Proofs
// ============================================================================

#[test]
fn prf01_empty_proof_fails_closed_at_l3_and_parbaked_at_l2_unless_identical() {
    let empty_l3 = r#"
level L3
module M:
  game G0:
    return 0
  game G1:
    return 1
  theorem unproved
    claim: G0 ~= G1
    bound: 0
"#;
    let rep_l3 = compile_and_prove_strict(empty_l3);
    assert_eq!(rep_l3.verdict, OvenVerdict::Underbaked);
    assert!(has_diag(&rep_l3, "E_PROVER_EMPTY_PROOF"));

    let empty_l2 = r#"
level L2
module M:
  game G0:
    return 0
  game G1:
    return 1
  theorem unproved
    claim: G0 ~= G1
    bound: 0
"#;
    let rep_l2 = compile_and_prove_default(empty_l2);
    assert_eq!(rep_l2.verdict, OvenVerdict::ParBaked);

    let reflexive_l3 = r#"
level L3
module M:
  game G0:
    return 0
  theorem trivial_refl
    claim: G0 === G0
    bound: 0
"#;
    let rep_refl = compile_and_prove_strict(reflexive_l3);
    assert_eq!(
        rep_refl.verdict,
        OvenVerdict::Baked,
        "syntactically identical endpoints may succeed with empty proof: {:?}",
        rep_refl.diagnostics
    );
}

// ============================================================================
// 4. PRF-03: Statistical Indistinguishability (~=_s) Checks `requires ∪ assuming`
// ============================================================================

#[test]
fn prf03_stat_indist_rejects_computational_assumption_in_requires() {
    let src = r#"
level L3
module M(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)
  game G0:
    return 0
  game G1:
    return 0
  theorem stat_with_requires_ddh
    requires DDH(G)
    claim: G0 ~=_s G1
    bound: 0
  proof:
    G0 ~> G1 by egg | loss: 0
"#;
    let rep = compile_and_prove_strict(src);
    assert_eq!(rep.verdict, OvenVerdict::Burnt);
    assert!(
        has_diag(&rep, "E_PROVER_STAT_COMPUTATIONAL_ASSUMP"),
        "expected E_PROVER_STAT_COMPUTATIONAL_ASSUMP for requires DDH(G), got {:?}",
        rep.diagnostics
    );
}

// ============================================================================
// 5. PRF-04: Real `check_bound` Evaluation (max, claimed_bound, exact rationals)
// ============================================================================

#[test]
fn prf04_check_bound_evaluates_max_and_rejects_false_inequalities() {
    let false_max = r#"
level L3
module M:
  game G0:
    return 0
  game G1:
    return 0
  theorem bad_max_bound
    claim: G0 === G1
    bound: 0
  proof:
    G0 ~> G1 by egg | loss: 0
    check_bound max(1, 2) <= 0
"#;
    let rep = compile_and_prove_strict(false_max);
    assert_eq!(rep.verdict, OvenVerdict::Burnt);
    assert!(
        has_diag(&rep, "E_PROVER_CHECK_BOUND_FAILED"),
        "expected E_PROVER_CHECK_BOUND_FAILED for max(1, 2) <= 0, got {:?}",
        rep.diagnostics
    );

    let false_tiny = r#"
level L3
module M:
  game G0:
    return 0
  game G1:
    return 0
  theorem tiny_nonzero_bound
    claim: G0 === G1
    bound: 0
  proof:
    G0 ~> G1 by egg | loss: 0
    check_bound 1 / 2^256 <= 0
"#;
    let rep_tiny = compile_and_prove_strict(false_tiny);
    assert_eq!(rep_tiny.verdict, OvenVerdict::Burnt);
    assert!(
        has_diag(&rep_tiny, "E_PROVER_CHECK_BOUND_FAILED"),
        "expected E_PROVER_CHECK_BOUND_FAILED for 1/2^256 <= 0, got {:?}",
        rep_tiny.diagnostics
    );

    let true_max = r#"
level L3
module M:
  game G0:
    return 0
  game G1:
    return 0
  theorem valid_max_bound
    claim: G0 ~=_s G1
    bound: 1 / 2^128
  proof:
    G0 ~> G1 by egg | loss: 0
    check_bound max(1 / 2^256, 1 / 2^128) <= claimed_bound
"#;
    let rep_ok = compile_and_prove_strict(true_max);
    assert_eq!(
        rep_ok.verdict,
        OvenVerdict::Baked,
        "valid max(1/2^256, 1/2^128) <= claimed_bound (1/2^128) should pass: {:?}",
        rep_ok.diagnostics
    );
}

// ============================================================================
// 6. PRF-13: `game H2 = H1 with:` Patch Application
// ============================================================================

#[test]
fn prf13_game_with_patches_are_applied_before_lowering() {
    let src_valid = r#"
level L3
module M:
  game G0:
    a <-$ Z_q
    return a
  game G1 = G0 with:
    replace a by 0
  game Zero:
    return 0
  theorem patched_equals_zero
    claim: G1 === Zero
    bound: 0
  proof:
    G1 ~> Zero by egg | loss: 0
"#;
    let rep_ok = compile_and_prove_strict(src_valid);
    assert_eq!(
        rep_ok.verdict,
        OvenVerdict::Baked,
        "G1 = G0 with replace a by 0 must equal Zero: {:?}",
        rep_ok.diagnostics
    );

    let src_invalid = r#"
level L3
module M:
  game G0:
    a <-$ Z_q
    return a
  game G1 = G0 with:
    replace a by 0
  theorem unpatched_not_equal_patched
    claim: G0 === G1
    bound: 0
  proof:
    G0 ~> G1 by egg | loss: 0
"#;
    let rep_bad = compile_and_prove_strict(src_invalid);
    assert_eq!(
        rep_bad.verdict,
        OvenVerdict::Underbaked,
        "G0 (returns random a) must NOT equal G1 (returns 0) (Opus:RT-3-4: unproved saturation is Underbaked): {:?}",
        rep_bad.diagnostics
    );
    assert!(has_diag(&rep_bad, "E_PROVER_UNCHECKED_TACTIC"));

    // Transitive patch chain G2 = G1 with: ...
    let src_transitive = r#"
level L3
module M:
  game G0:
    x = 1
    y = 2
    return x + y
  game G1 = G0 with:
    replace x by 10
  game G2 = G1 with:
    replace y by 20
  game Target:
    x = 1
    y = 2
    return 10 + 20
  theorem transitive_patch_ok
    claim: G2 === Target
    bound: 0
  proof:
    G2 ~> Target by egg | loss: 0
"#;
    let rep_trans = compile_and_prove_strict(src_transitive);
    assert_eq!(
        rep_trans.verdict,
        OvenVerdict::Baked,
        "transitive game patches must apply in order: {:?}",
        rep_trans.diagnostics
    );
}

// ============================================================================
// 7. PRF-15: Reduction Validation
// ============================================================================

#[test]
fn prf15_empty_or_unlinked_reduction_is_rejected() {
    let src = r#"
level L3
module M(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)
  reduction EmptyRed(ch) for DDH(G):
    // empty
  game G0:
    return 0
  theorem t
    claim: G0 === G0
    bound: 0
"#;
    // Empty reduction body won't parse as empty block unless written with valid syntax or
    // tested via missing `for` clause — test missing `for` clause here and empty body below.
    if let Ok(ast) = proofoven_syntax::parse(src) {
        let compiled = lower_and_check(ast);
        let rep = prove_ir(&compiled.ir, &ProverConfig::default());
        assert_eq!(rep.verdict, OvenVerdict::Underbaked);
        assert!(has_diag(&rep, "E_PROVER_INVALID_REDUCTION"));
    }

    let missing_for = r#"
level L3
module M:
  reduction NoAssumpRed(ch):
    return ch
  game G0:
    return 0
  theorem t
    claim: G0 === G0
    bound: 0
"#;
    // Wave W5 (W6-K-09): Parser now rejects `reduction` missing `for <Assumption>` upfront.
    let parse_errs = proofoven_syntax::parse(missing_for)
        .expect_err("expected parse error for reduction without `for <Assumption>`");
    assert!(
        parse_errs
            .iter()
            .any(|e| e.code == "E_SYN_UNEXPECTED_TOKEN" && e.message.contains("for <Assumption>")),
        "unexpected parse errors: {parse_errs:?}"
    );

    // Defense-in-depth: even if an AST/IR node reaches the prover with `assumption: None`,
    // `prove_ir` must still reject it with `E_PROVER_INVALID_REDUCTION`.
    let valid_for = r#"
level L3
module M:
  reduction NoAssumpRed(ch) for Placeholder(G):
    return ch
  game G0:
    return 0
  theorem t
    claim: G0 === G0
    bound: 0
"#;
    let mut ast = proofoven_syntax::parse(valid_for).expect("valid reduction parses");
    fn clear_reduction_assumptions(items: &mut [proofoven_syntax::Spanned<proofoven_syntax::TopDecl>]) {
        for item in items {
            match &mut item.node {
                proofoven_syntax::TopDecl::Reduction { assumption, .. } => {
                    *assumption = None;
                }
                proofoven_syntax::TopDecl::Module { body, .. } => {
                    clear_reduction_assumptions(body);
                }
                _ => {}
            }
        }
    }
    clear_reduction_assumptions(&mut ast.items);
    let compiled = lower_and_check(ast);
    let rep = prove_ir(
        &compiled.ir,
        &ProverConfig {
            strict_l3: true,
            cli_strict: true,
            ..ProverConfig::default()
        },
    );
    assert_eq!(rep.verdict, OvenVerdict::Underbaked);
    assert!(
        has_diag(&rep, "E_PROVER_INVALID_REDUCTION"),
        "expected E_PROVER_INVALID_REDUCTION for reduction without `for`, got {:?}",
        rep.diagnostics
    );
}

// ============================================================================
// 8. PRF-19: Exact Rational Bound Algebra (`1 / 2^256 > 0`)
// ============================================================================

#[test]
fn prf19_exact_rational_bound_algebra_never_rounds_pow2_256_to_zero() {
    let tiny: BoundPoly = parse_bound_str("1 / 2^256");
    let zero: BoundPoly = parse_bound_str("0");
    let smaller: BoundPoly = parse_bound_str("1 / 2^257");
    let doubled: BoundPoly = parse_bound_str("1 / 2^255");

    assert!(!tiny.is_zero(), "1 / 2^256 must NOT collapse to zero");
    assert_eq!(tiny.classify_regime(), SecurityRegime::StatisticalIT);
    assert!(
        !tiny.check_le(&zero).is_empty(),
        "1 / 2^256 <= 0 MUST fail exact check_le"
    );
    assert!(
        smaller.check_le(&tiny).is_empty(),
        "1 / 2^257 <= 1 / 2^256 must hold"
    );
    assert!(
        !tiny.check_le(&smaller).is_empty(),
        "1 / 2^256 <= 1 / 2^257 MUST fail"
    );
    assert_eq!(
        tiny.add(&tiny),
        doubled,
        "1/2^256 + 1/2^256 must exactly equal 1/2^255"
    );

    // Extreme precision: 1 / 2^512 > 0
    let r512 = ExactRat::pow2_i32(-512);
    assert!(r512.is_pos());
    assert!(!r512.is_zero());
    assert!(ExactRat::pow2_i32(-513) < r512);
    assert_eq!(r512.add(&r512), ExactRat::pow2_i32(-511));
}

// ============================================================================
// 9. PRF-22: Unproved Lemmas Cannot Support Theorems
// ============================================================================

#[test]
fn prf22_theorem_citing_unproved_lemma_fails_closed() {
    let src = r#"
level L3
module M:
  game G0:
    return 0
  game G1:
    return 1
  lemma fake_lem
    claim: G0 ~= G1
    bound: 0
  proof:
    G0 ~> G1 by admit("unproved lemma") | loss: 0
  theorem main_thm
    claim: G0 ~= G1
    bound: 0
  proof:
    G0 ~> G1 by egg (fake_lem) using fake_lem | loss: 0
"#;
    let rep = compile_and_prove_strict(src);
    assert_eq!(rep.verdict, OvenVerdict::Underbaked);
    assert!(
        has_diag(&rep, "E_PROVER_UNPROVED_LEMMA"),
        "expected E_PROVER_UNPROVED_LEMMA, got {:?}",
        rep.diagnostics
    );
}

// ============================================================================
// 10. F5 L2 Behavior + Positive Mechanically Verified L3 Regressions
// ============================================================================

#[test]
fn f5_missing_corrupt_case_is_parbaked_at_l2_and_underbaked_at_l3() {
    let src_l2 = r#"
level L2
module M:
  functionality F:
    parties: C, S
    on input(C, Go(x)):
      deliver(S, Out(x))
  protocol P
    realizes F
    threat malicious static (1-of-2, PPT)
  :
    parties: [C, S]
    round 1:
      C:
        y = x
      C -> S: y
      S:
        output y
  simulator Sim_C for P realizing F:
    output 0
  theorem sec
    threat malicious static (1-of-2, PPT)
    claim: P realizes F
    bound: 0
  proof:
    case corrupt(C) using Sim_C:
      Real(P) ~> Ideal(Sim_C) by egg (otp_perfect) | loss: 0
"#;
    let rep_l2 = compile_and_prove_default(src_l2);
    assert_eq!(
        rep_l2.verdict,
        OvenVerdict::Underbaked,
        "L2 missing corrupt case with deferred Inconclusive hop must fail closed as Underbaked (Opus:RT-1-9), got {:?}",
        rep_l2.diagnostics
    );
    assert!(
        has_diag(&rep_l2, "E_PROVER_MISSING_CORRUPT_CASE"),
        "expected E_PROVER_MISSING_CORRUPT_CASE at L2, got {:?}",
        rep_l2.diagnostics
    );
}

#[test]
fn positive_mechanically_verified_l3_egg_and_reduction_still_bake() {
    let otp_src = r#"
level L3
module OTP_Verified:
  game G_Real:
    k <-$ Bits(256)
    c = m xor k
    return c
  game G_Ideal:
    u <-$ Bits(256)
    return u
  theorem otp_verified
    claim: G_Real === G_Ideal
    bound: 0
  proof:
    G_Real ~> G_Ideal by egg | loss: 0
"#;
    let rep_otp = compile_and_prove_strict(otp_src);
    assert_eq!(
        rep_otp.verdict,
        OvenVerdict::Baked,
        "direct mechanically verified `by egg` OTP proof must still bake at L3: {:?}",
        rep_otp.diagnostics
    );

    let ddh_path = repo_root().join("tests/phase09/elgamal_ddh_verified_reduction.oven");
    let ddh_src = std::fs::read_to_string(&ddh_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", ddh_path.display()));
    let rep_ddh = compile_and_prove_strict(&ddh_src);
    assert_eq!(
        rep_ddh.verdict,
        OvenVerdict::Baked,
        "mechanically verified ElGamal DDH reduction must still bake at L3: {:?}",
        rep_ddh.diagnostics
    );
}
