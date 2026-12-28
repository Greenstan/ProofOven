//! Spec 15 Slice 1 — End-to-End `.oven -> CoreV3` Lowering, Automatic V3 Proof Synthesis,
//! Live Lean 4 V3 Certification, All 6 Adversarial Mutants, and 50-Program Rust↔Lean
//! Exact Finite-Group Evaluator Differential Oracle.

use proofoven_certcheck::core_v3::{
    eval_prog_fin_rust, prog_well_typed, CoreExpr, CoreProg, CoreStmt, FinAdvStrategy,
    FinAdversary,
};
use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_lean_bridge::{
    certify_v3_with_lean, emit_lean_core_prog, run_lake_env_lean_source,
    synthesize_v3_for_theorem, V3_ALLOWED_AXIOMS,
};
use proofoven_prover::{prove_ir, ProverConfig};
use proofoven_syntax::parse;
use std::collections::BTreeMap;

/// Exact Spec 15 §3.2 `ElGamalDemo` `.oven` program.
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

fn is_valid_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn compile_prove_and_synthesize(src: &str) -> (OvenVerdict, proofoven_lean_bridge::V3SynthesisOutcome) {
    let ast = parse(src).expect("source must parse");
    let compiled = lower_and_check(ast);
    let report = prove_ir(&compiled.ir, &ProverConfig::default());
    assert!(
        !report.theorems.is_empty(),
        "expected at least 1 theorem report"
    );
    let outcome = synthesize_v3_for_theorem(&compiled.ir, &report.theorems[0]);
    (report.verdict, outcome)
}

// ============================================================================
// Test 1: End-to-End Honest ElGamalDemo (Rust V3 + Live Lean 4 < 5s)
// ============================================================================

#[test]
fn slice1_elgamal_end_to_end_rust_and_live_lean_under_5s() {
    let ast = parse(ELGAMAL_DEMO_SRC).expect("ElGamalDemo must parse cleanly");
    let compiled = lower_and_check(ast);
    assert!(
        compiled.diagnostics.is_empty(),
        "ElGamalDemo must pass lower_and_check with 0 diagnostics, got: {:#?}",
        compiled.diagnostics
    );

    let report = prove_ir(&compiled.ir, &ProverConfig::default());
    assert_eq!(
        report.verdict,
        OvenVerdict::Baked,
        "ElGamalDemo must pass prove_ir, diags: {:#?}",
        report.diagnostics
    );
    assert_eq!(report.theorems.len(), 1);

    let outcome = synthesize_v3_for_theorem(&compiled.ir, &report.theorems[0]);
    assert!(
        outcome.failure_reason.is_none(),
        "honest ElGamalDemo V3 synthesis must succeed, got failure: {:?}",
        outcome.failure_reason
    );
    let cert = outcome
        .certificate
        .as_ref()
        .expect("certificate must be present");
    let check_res = outcome
        .check_result
        .as_ref()
        .expect("check_result must be present");
    assert!(
        check_res.accepted,
        "proofoven-certcheck V3 must accept certificate: {:?}",
        check_res.error
    );

    let digest = outcome
        .core_blake3
        .as_deref()
        .expect("core_blake3 must be present");
    assert!(
        is_valid_hex64(digest),
        "core_blake3 must be valid 64-hex, got `{digest}`"
    );
    assert_eq!(digest, cert.core_blake3);
    assert_eq!(
        cert.trusted_instance.as_deref(),
        Some("Curve.P256 satisfies PrimeOrderGroup")
    );
    assert_eq!(
        cert.cost_summary,
        "R calls A once (1 choose + 1 guess, +1 group mul)"
    );
    assert_eq!(
        outcome.proved_statement.as_deref(),
        Some(
            "∀A. Adv_IND_CPA(MyElGamal, A) ≤ Adv_DDH(G, R(A)); R calls A once (1 choose + 1 guess, +1 group mul)"
        )
    );
    assert!(
        outcome
            .trusted_base
            .iter()
            .any(|s| s == "Lean 4 kernel (ProofOven.Kernel.CoreV3)"),
        "trusted_base missing Lean 4 kernel entry: {:?}",
        outcome.trusted_base
    );
    assert!(
        outcome
            .trusted_base
            .iter()
            .any(|s| s == &format!(".oven -> CoreV3 lowering (blake3:{digest})")),
        "trusted_base missing CoreV3 lowering digest entry: {:?}",
        outcome.trusted_base
    );
    assert!(
        outcome
            .trusted_base
            .iter()
            .any(|s| s == "trusted instance: Curve.P256 satisfies PrimeOrderGroup"),
        "trusted_base missing P-256 trusted instance entry: {:?}",
        outcome.trusted_base
    );

    // Live Lean 4 kernel certification against `ProofOven.Kernel.CoreV3`.
    let lean_res = certify_v3_with_lean(cert, None);
    assert!(
        lean_res.accepted,
        "Lean 4 CoreV3 kernel must accept honest ElGamalDemo cert!\nerror: {:?}\nstdout:\n{}\nstderr:\n{}\nlean_source:\n{}",
        lean_res.error, lean_res.stdout, lean_res.stderr, lean_res.lean_source
    );
    assert!(
        lean_res.forbidden_axioms.is_empty(),
        "forbidden axioms detected: {:?}",
        lean_res.forbidden_axioms
    );
    for ax in &lean_res.axioms {
        assert!(
            V3_ALLOWED_AXIOMS.contains(&ax.as_str()),
            "axiom `{ax}` outside strict CoreV3 whitelist {:?}",
            V3_ALLOWED_AXIOMS
        );
    }
    assert!(
        lean_res.elapsed_ms < 5_000,
        "live Lean 4 CoreV3 certification must complete under 5000 ms, took {} ms",
        lean_res.elapsed_ms
    );

    eprintln!(
        "[slice1_elgamal_end_to_end] Lean 4 certified in {} ms | axioms={:?} | real_steps={} | ideal_steps={} | blake3={}",
        lean_res.elapsed_ms,
        lean_res.axioms,
        cert.real_steps.len(),
        cert.ideal_steps.len(),
        digest
    );
}

// ============================================================================
// Test 2: All Six Adversarial Slice 1 Mutants Rejected
// ============================================================================

#[test]
fn slice1_all_six_mutants_rejected() {
    // Mutant 1: Mask dropped (`return (G.g ^ r, m)`) -> rejected + non-shrinking ~0.500 attack!
    {
        let src = ELGAMAL_DEMO_SRC.replace("return (G.g ^ r, m * pk ^ r)", "return (G.g ^ r, m)");
        assert_ne!(src, ELGAMAL_DEMO_SRC);
        let (_verdict, outcome) = compile_prove_and_synthesize(&src);
        assert!(
            outcome.certificate.is_none(),
            "Mutant #1 (mask dropped) MUST be rejected!"
        );
        assert!(outcome.failure_reason.is_some());
        let curve = outcome
            .advantage_curve
            .as_ref()
            .expect("Mutant #1 must emit an advantage_curve");
        assert!(
            curve.non_shrinking_attack,
            "Mutant #1 must detect non_shrinking_attack=true, got: {:#?}",
            curve
        );
        assert_eq!(curve.points.len(), 3);
        for pt in &curve.points {
            assert!(
                (pt.advantage - 0.5).abs() < 1e-9,
                "Mutant #1 expected advantage ~0.500 at q={}, got {}",
                pt.q,
                pt.advantage
            );
        }
    }

    // Mutant 2a: `sk` leaked in pair (`return ((G.g ^ sk, sk), sk)`) -> rejected + attack!
    {
        let src = ELGAMAL_DEMO_SRC.replace(
            "return (G.g ^ sk, sk)",
            "return ((G.g ^ sk, sk), sk)",
        );
        assert_ne!(src, ELGAMAL_DEMO_SRC);
        let (_verdict, outcome) = compile_prove_and_synthesize(&src);
        assert!(
            outcome.certificate.is_none(),
            "Mutant #2a (sk leaked in pk pair) MUST be rejected!"
        );
        assert!(outcome.failure_reason.is_some());
        let curve = outcome
            .advantage_curve
            .as_ref()
            .expect("Mutant #2a must emit an advantage_curve");
        assert!(
            curve.non_shrinking_attack,
            "Mutant #2a (sk leaked) must detect non_shrinking_attack=true, got: {:#?}",
            curve
        );
    }

    // Mutant 2b: `sk` leaked directly (`return (sk, sk)`) -> rejected!
    {
        let src = ELGAMAL_DEMO_SRC.replace("return (G.g ^ sk, sk)", "return (sk, sk)");
        assert_ne!(src, ELGAMAL_DEMO_SRC);
        let (_verdict, outcome) = compile_prove_and_synthesize(&src);
        assert!(
            outcome.certificate.is_none(),
            "Mutant #2b (sk leaked directly as pk) MUST be rejected!"
        );
        assert!(outcome.failure_reason.is_some());
    }

    // Mutant 3: Reduction drops `m` (`b2 <- A.guess((Y, Z))`) -> rejected!
    {
        let src = ELGAMAL_DEMO_SRC.replace(
            "b2 <- A.guess((Y, (if b then m1 else m0) * Z))",
            "b2 <- A.guess((Y, Z))",
        );
        assert_ne!(src, ELGAMAL_DEMO_SRC);
        let (_verdict, outcome) = compile_prove_and_synthesize(&src);
        assert!(
            outcome.certificate.is_none(),
            "Mutant #3 (reduction drops m) MUST be rejected!"
        );
        assert!(outcome.failure_reason.is_some());
    }

    // Mutant 4: `m * pk ^ r` replaced by `m + pk ^ r` -> lowered to NatAdd and rejected!
    {
        let src = ELGAMAL_DEMO_SRC.replace(
            "return (G.g ^ r, m * pk ^ r)",
            "return (G.g ^ r, m + pk ^ r)",
        );
        assert_ne!(src, ELGAMAL_DEMO_SRC);
        let (_verdict, outcome) = compile_prove_and_synthesize(&src);
        assert!(
            outcome.certificate.is_none(),
            "Mutant #4 (`m + pk ^ r` instead of `m * pk ^ r`) MUST be rejected!"
        );
        assert!(outcome.failure_reason.is_some());
    }

    // Mutant 5: Two `A.guess` calls in `R` -> rejected!
    {
        let src = ELGAMAL_DEMO_SRC.replace(
            "b2 <- A.guess((Y, (if b then m1 else m0) * Z))\n      return b2 == b",
            "b2 <- A.guess((Y, (if b then m1 else m0) * Z))\n      b3 <- A.guess((Y, (if b then m1 else m0) * Z))\n      return b3 == b",
        );
        assert_ne!(src, ELGAMAL_DEMO_SRC);
        let (_verdict, outcome) = compile_prove_and_synthesize(&src);
        assert!(
            outcome.certificate.is_none(),
            "Mutant #5 (two A.guess calls in R) MUST be rejected!"
        );
        assert!(outcome.failure_reason.is_some());
    }

    // Mutant 6a: `A.choose` / `A.guess` swapped in `R` (well-scoped variant) -> rejected!
    {
        let src = ELGAMAL_DEMO_SRC.replace(
            "(m0, m1) <- A.choose(X)\n      b <-$ Bool\n      b2 <- A.guess((Y, (if b then m1 else m0) * Z))",
            "b <-$ Bool\n      b2 <- A.guess((Y, Z))\n      (m0, m1) <- A.choose(X)",
        );
        assert_ne!(src, ELGAMAL_DEMO_SRC);
        let (_verdict, outcome) = compile_prove_and_synthesize(&src);
        assert!(
            outcome.certificate.is_none(),
            "Mutant #6a (A.choose / A.guess swapped in R) MUST be rejected!"
        );
        assert!(outcome.failure_reason.is_some());
    }

    // Mutant 6b: `A.choose` / `A.guess` swapped in `R` (raw swap referencing m0/m1 early) -> rejected!
    {
        let src = ELGAMAL_DEMO_SRC.replace(
            "(m0, m1) <- A.choose(X)\n      b <-$ Bool\n      b2 <- A.guess((Y, (if b then m1 else m0) * Z))",
            "b <-$ Bool\n      b2 <- A.guess((Y, (if b then m1 else m0) * Z))\n      (m0, m1) <- A.choose(X)",
        );
        assert_ne!(src, ELGAMAL_DEMO_SRC);
        let (_verdict, outcome) = compile_prove_and_synthesize(&src);
        assert!(
            outcome.certificate.is_none(),
            "Mutant #6b (raw swapped A.choose / A.guess) MUST be rejected!"
        );
        assert!(outcome.failure_reason.is_some());
    }
}

// ============================================================================
// Test 3: 50-Program Rust <-> Lean 4 CoreV3 Exact Evaluator Differential Test
// ============================================================================

fn v(s: &str) -> CoreExpr {
    CoreExpr::Var(s.to_string())
}
fn g_exp(e: CoreExpr) -> CoreExpr {
    CoreExpr::GExp(Box::new(e))
}
fn g_mul(a: CoreExpr, b: CoreExpr) -> CoreExpr {
    CoreExpr::GMul(Box::new(a), Box::new(b))
}
fn g_pow(a: CoreExpr, b: CoreExpr) -> CoreExpr {
    CoreExpr::GPow(Box::new(a), Box::new(b))
}
fn g_inv(a: CoreExpr) -> CoreExpr {
    CoreExpr::GInv(Box::new(a))
}
fn nat_add(a: CoreExpr, b: CoreExpr) -> CoreExpr {
    CoreExpr::NatAdd(Box::new(a), Box::new(b))
}
fn nat_mul(a: CoreExpr, b: CoreExpr) -> CoreExpr {
    CoreExpr::NatMul(Box::new(a), Box::new(b))
}
fn pair(a: CoreExpr, b: CoreExpr) -> CoreExpr {
    CoreExpr::Pair(Box::new(a), Box::new(b))
}
fn fst(a: CoreExpr) -> CoreExpr {
    CoreExpr::Fst(Box::new(a))
}
fn snd(a: CoreExpr) -> CoreExpr {
    CoreExpr::Snd(Box::new(a))
}
fn ite(c: CoreExpr, t: CoreExpr, f: CoreExpr) -> CoreExpr {
    CoreExpr::Ite(Box::new(c), Box::new(t), Box::new(f))
}
fn eq_bool(a: CoreExpr, b: CoreExpr) -> CoreExpr {
    CoreExpr::EqBool(Box::new(a), Box::new(b))
}
fn eq_group(a: CoreExpr, b: CoreExpr) -> CoreExpr {
    CoreExpr::EqGroup(Box::new(a), Box::new(b))
}

struct DiffCase {
    q: u64,
    adv: FinAdversary,
    prog: CoreProg,
}

fn lean_adv_expr(q: u64, strategy: &FinAdvStrategy) -> String {
    match strategy {
        FinAdvStrategy::MaskDropDistinguisher => format!("(advMaskDrop {q} (by decide))"),
        FinAdvStrategy::CiphertextMatchDistinguisher => format!("(advCtMatch {q} (by decide))"),
        FinAdvStrategy::KeyRecoveryDistinguisher => format!("(advKeyRec {q} (by decide))"),
        FinAdvStrategy::DeterministicConstant {
            m0,
            m1,
            guess_if_c2,
        } => format!("(advDetConst {q} (by decide) {m0} {m1} {guess_if_c2})"),
    }
}

fn build_50_differential_cases() -> Vec<DiffCase> {
    let qs: [u64; 3] = [3, 5, 7];
    let mut cases = Vec::with_capacity(50);

    for idx in 0usize..50 {
        let q = qs[idx % qs.len()];
        let strategy = match idx % 4 {
            0 => FinAdvStrategy::MaskDropDistinguisher,
            1 => FinAdvStrategy::CiphertextMatchDistinguisher,
            2 => FinAdvStrategy::KeyRecoveryDistinguisher,
            _ => FinAdvStrategy::DeterministicConstant {
                m0: (idx as u64) % q,
                m1: ((idx as u64) + 1) % q,
                guess_if_c2: ((idx as u64) + 2) % q,
            },
        };
        let adv = FinAdversary {
            name: format!("adv_{idx}"),
            coins: 1,
            strategy,
        };

        let prog: CoreProg = match idx % 10 {
            // 0: Honest ElGamal real game (GPow(GGen, sk), GPow(pk, r), Pair/Fst/Snd, Ite, AdvChoose, AdvGuess, EqBool)
            0 => vec![
                CoreStmt::SampleScalar { var: "sk".into() },
                CoreStmt::LetBind {
                    var: "kp".into(),
                    expr: pair(g_pow(CoreExpr::GGen, v("sk")), v("sk")),
                },
                CoreStmt::LetBind {
                    var: "pk".into(),
                    expr: fst(v("kp")),
                },
                CoreStmt::AdvChoose {
                    m0: "m0".into(),
                    m1: "m1".into(),
                    st_out: "st1".into(),
                    st_in: CoreExpr::AdvInit,
                    arg: v("pk"),
                },
                CoreStmt::SampleBool { var: "b".into() },
                CoreStmt::SampleScalar { var: "r".into() },
                CoreStmt::LetBind {
                    var: "ct".into(),
                    expr: pair(
                        g_pow(CoreExpr::GGen, v("r")),
                        g_mul(ite(v("b"), v("m1"), v("m0")), g_pow(v("pk"), v("r"))),
                    ),
                },
                CoreStmt::AdvGuess {
                    out: "g".into(),
                    st_out: "st2".into(),
                    st_in: v("st1"),
                    c1: fst(v("ct")),
                    c2: snd(v("ct")),
                },
                CoreStmt::ReturnBool {
                    expr: eq_bool(v("g"), v("b")),
                },
            ],

            // 1: Mask-dropped ElGamal (non-trivial 100% or biased win rate)
            1 => vec![
                CoreStmt::SampleScalar { var: "sk".into() },
                CoreStmt::AdvChoose {
                    m0: "m0".into(),
                    m1: "m1".into(),
                    st_out: "st1".into(),
                    st_in: CoreExpr::AdvInit,
                    arg: g_exp(v("sk")),
                },
                CoreStmt::SampleBool { var: "b".into() },
                CoreStmt::SampleScalar { var: "r".into() },
                CoreStmt::AdvGuess {
                    out: "g".into(),
                    st_out: "st2".into(),
                    st_in: v("st1"),
                    c1: g_exp(v("r")),
                    c2: ite(v("b"), v("m1"), v("m0")),
                },
                CoreStmt::ReturnBool {
                    expr: eq_bool(v("g"), v("b")),
                },
            ],

            // 2: GInv & EqGroup cancellation test: g^(a+b) * (g^a)^-1 == g^b
            2 => vec![
                CoreStmt::SampleScalar { var: "a".into() },
                CoreStmt::SampleScalar { var: "b".into() },
                CoreStmt::LetBind {
                    var: "lhs".into(),
                    expr: g_mul(g_exp(nat_add(v("a"), v("b"))), g_inv(g_exp(v("a")))),
                },
                CoreStmt::LetBind {
                    var: "rhs".into(),
                    expr: g_exp(nat_add(v("b"), CoreExpr::NatLit((idx % 2) as u64))),
                },
                CoreStmt::ReturnBool {
                    expr: eq_group(v("lhs"), v("rhs")),
                },
            ],

            // 3: NatMul & GPow law test: (g^a)^b == g^(a*b + k)
            3 => vec![
                CoreStmt::SampleScalar { var: "a".into() },
                CoreStmt::SampleScalar { var: "b".into() },
                CoreStmt::LetBind {
                    var: "x".into(),
                    expr: g_pow(g_exp(v("a")), v("b")),
                },
                CoreStmt::LetBind {
                    var: "y".into(),
                    expr: g_exp(nat_add(nat_mul(v("a"), v("b")), CoreExpr::NatLit((idx % 3) as u64))),
                },
                CoreStmt::ReturnBool {
                    expr: eq_group(v("x"), v("y")),
                },
            ],

            // 4: DDH.Ideal composed (3 scalars + coin + AdvChoose + AdvGuess)
            4 => vec![
                CoreStmt::SampleScalar { var: "a".into() },
                CoreStmt::SampleScalar { var: "r".into() },
                CoreStmt::SampleScalar { var: "c".into() },
                CoreStmt::AdvChoose {
                    m0: "m0".into(),
                    m1: "m1".into(),
                    st_out: "st1".into(),
                    st_in: CoreExpr::AdvInit,
                    arg: g_exp(v("a")),
                },
                CoreStmt::SampleBool { var: "b".into() },
                CoreStmt::AdvGuess {
                    out: "g".into(),
                    st_out: "st2".into(),
                    st_in: v("st1"),
                    c1: g_exp(v("r")),
                    c2: g_mul(ite(v("b"), v("m1"), v("m0")), g_exp(v("c"))),
                },
                CoreStmt::ReturnBool {
                    expr: eq_bool(v("g"), v("b")),
                },
            ],

            // 5: Broken encryption `c2 = m * c1` (caught by CiphertextMatchDistinguisher)
            5 => vec![
                CoreStmt::SampleScalar { var: "sk".into() },
                CoreStmt::AdvChoose {
                    m0: "m0".into(),
                    m1: "m1".into(),
                    st_out: "st1".into(),
                    st_in: CoreExpr::AdvInit,
                    arg: g_pow(CoreExpr::GGen, v("sk")),
                },
                CoreStmt::SampleBool { var: "b".into() },
                CoreStmt::SampleScalar { var: "r".into() },
                CoreStmt::LetBind {
                    var: "c1".into(),
                    expr: g_exp(v("r")),
                },
                CoreStmt::AdvGuess {
                    out: "g".into(),
                    st_out: "st2".into(),
                    st_in: v("st1"),
                    c1: v("c1"),
                    c2: g_mul(ite(v("b"), v("m1"), v("m0")), v("c1")),
                },
                CoreStmt::ReturnBool {
                    expr: eq_bool(v("g"), v("b")),
                },
            ],

            // 6: Broken encryption dropping `r` (`c2 = m * pk`, caught by KeyRecoveryDistinguisher!)
            6 => vec![
                CoreStmt::SampleScalar { var: "sk".into() },
                CoreStmt::LetBind {
                    var: "pk".into(),
                    expr: g_exp(v("sk")),
                },
                CoreStmt::AdvChoose {
                    m0: "m0".into(),
                    m1: "m1".into(),
                    st_out: "st1".into(),
                    st_in: CoreExpr::AdvInit,
                    arg: v("pk"),
                },
                CoreStmt::SampleBool { var: "b".into() },
                CoreStmt::AdvGuess {
                    out: "g".into(),
                    st_out: "st2".into(),
                    st_in: v("st1"),
                    c1: CoreExpr::GGen,
                    c2: g_mul(ite(v("b"), v("m1"), v("m0")), v("pk")),
                },
                CoreStmt::ReturnBool {
                    expr: eq_bool(v("g"), v("b")),
                },
            ],

            // 7: Nested Pair/Fst/Snd + BoolLit + Ite on Bool + EqBool
            7 => vec![
                CoreStmt::SampleBool { var: "b1".into() },
                CoreStmt::SampleBool { var: "b2".into() },
                CoreStmt::SampleScalar { var: "x".into() },
                CoreStmt::LetBind {
                    var: "p".into(),
                    expr: pair(
                        pair(v("b1"), eq_group(g_exp(v("x")), CoreExpr::GGen)),
                        v("b2"),
                    ),
                },
                CoreStmt::LetBind {
                    var: "u".into(),
                    expr: fst(fst(v("p"))),
                },
                CoreStmt::LetBind {
                    var: "w".into(),
                    expr: snd(fst(v("p"))),
                },
                CoreStmt::ReturnBool {
                    expr: ite(
                        v("u"),
                        eq_bool(v("w"), CoreExpr::BoolLit(idx % 2 == 0)),
                        eq_bool(snd(v("p")), v("w")),
                    ),
                },
            ],

            // 8: Two sequential AdvGuess calls threading state `AdvInit -> st1 -> st2 -> st3`
            8 => vec![
                CoreStmt::SampleScalar { var: "a".into() },
                CoreStmt::AdvChoose {
                    m0: "m0".into(),
                    m1: "m1".into(),
                    st_out: "st1".into(),
                    st_in: CoreExpr::AdvInit,
                    arg: g_exp(v("a")),
                },
                CoreStmt::SampleBool { var: "b".into() },
                CoreStmt::AdvGuess {
                    out: "g1".into(),
                    st_out: "st2".into(),
                    st_in: v("st1"),
                    c1: g_exp(v("a")),
                    c2: g_mul(v("m0"), g_inv(g_exp(CoreExpr::NatLit(idx as u64)))),
                },
                CoreStmt::AdvGuess {
                    out: "g2".into(),
                    st_out: "st3".into(),
                    st_in: v("st2"),
                    c1: CoreExpr::GGen,
                    c2: ite(v("b"), v("m1"), v("m0")),
                },
                CoreStmt::ReturnBool {
                    expr: eq_bool(v("g1"), v("g2")),
                },
            ],

            // 9: Variable shadowing + NatAdd/NatMul/GInv/GPow + EqGroup + BoolLit
            _ => vec![
                CoreStmt::SampleScalar { var: "x".into() },
                CoreStmt::SampleScalar { var: "y".into() },
                CoreStmt::LetBind {
                    var: "s".into(),
                    expr: nat_add(nat_mul(v("x"), CoreExpr::NatLit(2)), v("y")),
                },
                CoreStmt::LetBind {
                    var: "g1".into(),
                    expr: g_mul(g_pow(CoreExpr::GGen, v("s")), g_inv(g_exp(v("y")))),
                },
                CoreStmt::LetBind {
                    var: "x".into(),
                    expr: g_pow(g_exp(v("x")), CoreExpr::NatLit(2)),
                },
                CoreStmt::ReturnBool {
                    expr: eq_bool(
                        eq_group(v("g1"), v("x")),
                        CoreExpr::BoolLit(idx % 3 != 0),
                    ),
                },
            ],
        };

        assert!(
            prog_well_typed(&prog).is_ok(),
            "differential case {idx} must be well-typed: {:?}",
            prog_well_typed(&prog)
        );

        cases.push(DiffCase { q, adv, prog });
    }

    assert_eq!(cases.len(), 50);
    cases
}

#[test]
fn slice1_rust_vs_lean_eval_differential_50_programs() {
    let cases = build_50_differential_cases();

    // 1. Evaluate all 50 programs in Rust via `eval_prog_fin_rust`.
    let rust_results: Vec<(u128, u128)> = cases
        .iter()
        .map(|c| eval_prog_fin_rust(c.q, &c.adv, &c.prog))
        .collect();

    // 2. Emit ONE batched Lean 4 `#eval` file evaluating all 50 programs via
    //    `ProofOven.Kernel.CoreV3.evalProg` and `totalOutcomes` on `finGroup q`.
    let mut lean = String::new();
    lean.push_str("import ProofOven.Kernel.CoreV3\n\n");
    lean.push_str("open ProofOven.Kernel.CoreV3\n\n");
    lean.push_str(
        r#"
def advMaskDrop (q : Nat) (hq : 0 < q) : CoreAdversary (finGroup q hq) where
  S := Unit
  R := 1
  hR := by decide
  initState := ()
  choose _ _ _ := (⟨0, hq⟩, ⟨1 % q, Nat.mod_lt _ hq⟩, ())
  guess _ _ c2 _ := (c2.val == 1 % q, ())

def advCtMatch (q : Nat) (hq : 0 < q) : CoreAdversary (finGroup q hq) where
  S := Unit
  R := 1
  hR := by decide
  initState := ()
  choose _ _ _ := (⟨0, hq⟩, ⟨1 % q, Nat.mod_lt _ hq⟩, ())
  guess _ c1 c2 _ := (c2.val == (c1.val + 1 % q) % q, ())

def advKeyRec (q : Nat) (hq : 0 < q) : CoreAdversary (finGroup q hq) where
  S := Option (Fin q)
  R := 1
  hR := by decide
  initState := none
  choose _ arg _ := (⟨0, hq⟩, ⟨1 % q, Nat.mod_lt _ hq⟩, some arg)
  guess st _ c2 _ :=
    match st with
    | some pk => (c2.val == (pk.val + 1 % q) % q, st)
    | none => (c2.val == 1 % q, st)

def advDetConst (q : Nat) (hq : 0 < q) (m0 m1 g : Nat) : CoreAdversary (finGroup q hq) where
  S := Unit
  R := 1
  hR := by decide
  initState := ()
  choose _ _ _ := (⟨m0 % q, Nat.mod_lt _ hq⟩, ⟨m1 % q, Nat.mod_lt _ hq⟩, ())
  guess _ _ c2 _ := (c2.val == g % q, ())

def evalCase (q : Nat) (hq : 0 < q) (adv : CoreAdversary (finGroup q hq)) (p : CoreProg) : Nat × Nat :=
  (evalProg (finGroup q hq) adv emptyEnv p, totalOutcomes (finGroup q hq) adv p)

"#,
    );

    for (idx, c) in cases.iter().enumerate() {
        let prog_lean = emit_lean_core_prog(&c.prog);
        let adv_lean = lean_adv_expr(c.q, &c.adv.strategy);
        lean.push_str(&format!(
            "def res{idx} : Nat × Nat := evalCase {} (by decide) {adv_lean} {prog_lean}\n",
            c.q
        ));
    }

    let entries: Vec<String> = (0..cases.len())
        .map(|idx| format!("({idx}, res{idx}.1, res{idx}.2)"))
        .collect();
    lean.push_str(&format!(
        "\ndef allDiffResults : List (Nat × Nat × Nat) := [{}]\n\n\
         #eval do\n\
         \x20 for (idx, w, t) in allDiffResults do\n\
         \x20   IO.println s!\"DIFF_RESULT {{idx}} {{w}} {{t}}\"\n",
        entries.join(", ")
    ));

    let (exit_ok, stdout, stderr, elapsed_ms) =
        run_lake_env_lean_source(&lean, None, "v3_diff50")
            .expect("failed to invoke `lake env lean` for 50-program differential batch");
    assert!(
        exit_ok,
        "Lean 4 differential batch failed!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );

    // 3. Parse all 50 `DIFF_RESULT <idx> <wins> <total>` lines from Lean output.
    let mut lean_results: BTreeMap<usize, (u128, u128)> = BTreeMap::new();
    for line in stdout.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("DIFF_RESULT ") {
            let parts: Vec<&str> = rest.split_whitespace().collect();
            if parts.len() == 3 {
                if let (Ok(idx), Ok(w), Ok(t)) = (
                    parts[0].parse::<usize>(),
                    parts[1].parse::<u128>(),
                    parts[2].parse::<u128>(),
                ) {
                    lean_results.insert(idx, (w, t));
                }
            }
        }
    }

    assert_eq!(
        lean_results.len(),
        50,
        "expected 50 DIFF_RESULT lines from Lean, got {} (stdout:\n{stdout}\nstderr:\n{stderr})",
        lean_results.len()
    );

    let mut divergences = 0usize;
    for idx in 0..50 {
        let r = rust_results[idx];
        let l = lean_results[&idx];
        if r != l {
            divergences += 1;
            eprintln!(
                "DIVERGENCE at case {idx} (q={}): rust={r:?}, lean={l:?}",
                cases[idx].q
            );
        }
    }

    assert_eq!(
        divergences, 0,
        "Rust eval_prog_fin_rust vs Lean 4 CoreV3.evalProg had {divergences} divergence(s) out of 50 programs!"
    );

    eprintln!(
        "[slice1_rust_vs_lean_eval_differential_50_programs] 50/50 exact matches (0 divergences) in {} ms",
        elapsed_ms
    );
}
