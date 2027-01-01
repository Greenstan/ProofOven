//! Spec 15 Slice 1 — Exhaustive soundness, tamper, exact finite-group execution,
//! small-instance advantage curve, and Lean V3 emission tests for `proofoven_certcheck::core_v3`.

use proofoven_certcheck::core_v3::{
    apply_step_v3, check_cert_v3, check_cert_v3_json, check_equiv_steps_v3, check_ideal_half_v3,
    compute_advantage_curve, compute_core_v3_blake3, emit_lean_v3_check_module, eval_prog_fin_rust,
    eval_prog_fin_rust_with_budget, prog_well_typed, AlgRule, CoreExpr, CoreProg, CoreStepV3,
    CoreStmt, FinAdvStrategy, FinAdversary, ProofCertificateV3, CORE_V3_SCHEMA_VERSION,
};

fn var(s: &str) -> CoreExpr {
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

fn nat_add(a: CoreExpr, b: CoreExpr) -> CoreExpr {
    CoreExpr::NatAdd(Box::new(a), Box::new(b))
}

fn nat_mul(a: CoreExpr, b: CoreExpr) -> CoreExpr {
    CoreExpr::NatMul(Box::new(a), Box::new(b))
}

fn ite(c: CoreExpr, t: CoreExpr, f: CoreExpr) -> CoreExpr {
    CoreExpr::Ite(Box::new(c), Box::new(t), Box::new(f))
}

fn eq_bool(a: CoreExpr, b: CoreExpr) -> CoreExpr {
    CoreExpr::EqBool(Box::new(a), Box::new(b))
}

fn honest_elgamal_real_game() -> CoreProg {
    vec![
        CoreStmt::SampleScalar {
            var: "sk".to_string(),
        },
        CoreStmt::LetBind {
            var: "pk".to_string(),
            expr: g_pow(CoreExpr::GGen, var("sk")),
        },
        CoreStmt::AdvChoose {
            m0: "m0".to_string(),
            m1: "m1".to_string(),
            st_out: "st1".to_string(),
            st_in: CoreExpr::AdvInit,
            arg: var("pk"),
        },
        CoreStmt::SampleBool {
            var: "b".to_string(),
        },
        CoreStmt::LetBind {
            var: "m".to_string(),
            expr: ite(var("b"), var("m1"), var("m0")),
        },
        CoreStmt::SampleScalar {
            var: "r".to_string(),
        },
        CoreStmt::LetBind {
            var: "c1".to_string(),
            expr: g_pow(CoreExpr::GGen, var("r")),
        },
        CoreStmt::LetBind {
            var: "c2".to_string(),
            expr: g_mul(var("m"), g_pow(var("pk"), var("r"))),
        },
        CoreStmt::AdvGuess {
            out: "guess".to_string(),
            st_out: "st2".to_string(),
            st_in: var("st1"),
            c1: var("c1"),
            c2: var("c2"),
        },
        CoreStmt::ReturnBool {
            expr: eq_bool(var("guess"), var("b")),
        },
    ]
}

fn honest_elgamal_ddh_real_composed() -> CoreProg {
    vec![
        CoreStmt::SampleScalar {
            var: "a".to_string(),
        },
        CoreStmt::SampleScalar {
            var: "r".to_string(),
        },
        CoreStmt::AdvChoose {
            m0: "m0".to_string(),
            m1: "m1".to_string(),
            st_out: "st1".to_string(),
            st_in: CoreExpr::AdvInit,
            arg: g_exp(var("a")),
        },
        CoreStmt::SampleBool {
            var: "b".to_string(),
        },
        CoreStmt::AdvGuess {
            out: "guess".to_string(),
            st_out: "st2".to_string(),
            st_in: var("st1"),
            c1: g_exp(var("r")),
            c2: g_mul(
                ite(var("b"), var("m1"), var("m0")),
                g_exp(nat_mul(var("a"), var("r"))),
            ),
        },
        CoreStmt::ReturnBool {
            expr: eq_bool(var("guess"), var("b")),
        },
    ]
}

fn honest_elgamal_ddh_ideal_composed() -> CoreProg {
    vec![
        CoreStmt::SampleScalar {
            var: "a".to_string(),
        },
        CoreStmt::SampleScalar {
            var: "r".to_string(),
        },
        CoreStmt::SampleScalar {
            var: "c".to_string(),
        },
        CoreStmt::AdvChoose {
            m0: "m0".to_string(),
            m1: "m1".to_string(),
            st_out: "st1".to_string(),
            st_in: CoreExpr::AdvInit,
            arg: g_exp(var("a")),
        },
        CoreStmt::SampleBool {
            var: "b".to_string(),
        },
        CoreStmt::AdvGuess {
            out: "guess".to_string(),
            st_out: "st2".to_string(),
            st_in: var("st1"),
            c1: g_exp(var("r")),
            c2: g_mul(ite(var("b"), var("m1"), var("m0")), g_exp(var("c"))),
        },
        CoreStmt::ReturnBool {
            expr: eq_bool(var("guess"), var("b")),
        },
    ]
}

fn honest_elgamal_cert() -> ProofCertificateV3 {
    let real_game = honest_elgamal_real_game();
    let ddh_real_composed = honest_elgamal_ddh_real_composed();
    let ddh_ideal_composed = honest_elgamal_ddh_ideal_composed();
    let real_steps = vec![
        CoreStepV3::InlineLet { stmt_idx: 7 },
        CoreStepV3::InlineLet { stmt_idx: 6 },
        CoreStepV3::InlineLet { stmt_idx: 4 },
        CoreStepV3::InlineLet { stmt_idx: 1 },
        CoreStepV3::SwapAdjacent { stmt_idx: 2 },
        CoreStepV3::SwapAdjacent { stmt_idx: 1 },
        CoreStepV3::AlphaRename {
            stmt_idx: 0,
            new_name: "a".to_string(),
        },
        CoreStepV3::RewriteExprAt {
            stmt_idx: 2,
            rule: AlgRule::GenPowToExp,
        },
        CoreStepV3::RewriteExprAt {
            stmt_idx: 4,
            rule: AlgRule::GenPowToExp,
        },
        CoreStepV3::RewriteExprAt {
            stmt_idx: 4,
            rule: AlgRule::PowExp,
        },
    ];
    let ideal_steps = vec![
        CoreStepV3::SwapAdjacent { stmt_idx: 2 },
        CoreStepV3::SwapAdjacent { stmt_idx: 3 },
        CoreStepV3::UniformGroupMask {
            stmt_idx: 4,
            mask_expr: ite(var("b"), var("m1"), var("m0")),
        },
        CoreStepV3::SwapAdjacent { stmt_idx: 3 },
        CoreStepV3::SwapAdjacent { stmt_idx: 4 },
    ];
    let mut cert = ProofCertificateV3 {
        schema_version: CORE_V3_SCHEMA_VERSION,
        theorem_name: "elgamal_cpa".to_string(),
        scheme_name: "MyElGamal".to_string(),
        notion_name: "IND_CPA".to_string(),
        assumption_name: "DDH(G)".to_string(),
        reduction_name: "R".to_string(),
        trusted_instance: Some("Curve.P256 satisfies PrimeOrderGroup".to_string()),
        cost_summary: "R calls A once (1 choose + 1 guess, +1 group mul)".to_string(),
        core_blake3: String::new(),
        real_game,
        ddh_real_composed,
        ddh_ideal_composed,
        real_steps,
        ideal_steps,
    };
    cert.seal_core_blake3();
    cert
}

fn mask_dropped_elgamal_game() -> CoreProg {
    vec![
        CoreStmt::SampleScalar {
            var: "sk".to_string(),
        },
        CoreStmt::LetBind {
            var: "pk".to_string(),
            expr: g_pow(CoreExpr::GGen, var("sk")),
        },
        CoreStmt::AdvChoose {
            m0: "m0".to_string(),
            m1: "m1".to_string(),
            st_out: "st1".to_string(),
            st_in: CoreExpr::AdvInit,
            arg: var("pk"),
        },
        CoreStmt::SampleBool {
            var: "b".to_string(),
        },
        CoreStmt::LetBind {
            var: "m".to_string(),
            expr: ite(var("b"), var("m1"), var("m0")),
        },
        CoreStmt::SampleScalar {
            var: "r".to_string(),
        },
        CoreStmt::LetBind {
            var: "c1".to_string(),
            expr: g_pow(CoreExpr::GGen, var("r")),
        },
        // Mutant 1: mask dropped (c2 = m instead of m * pk^r)
        CoreStmt::LetBind {
            var: "c2".to_string(),
            expr: var("m"),
        },
        CoreStmt::AdvGuess {
            out: "guess".to_string(),
            st_out: "st2".to_string(),
            st_in: var("st1"),
            c1: var("c1"),
            c2: var("c2"),
        },
        CoreStmt::ReturnBool {
            expr: eq_bool(var("guess"), var("b")),
        },
    ]
}

fn sk_leaked_elgamal_game() -> CoreProg {
    vec![
        CoreStmt::SampleScalar {
            var: "sk".to_string(),
        },
        CoreStmt::LetBind {
            var: "pk".to_string(),
            expr: g_pow(CoreExpr::GGen, var("sk")),
        },
        // Mutant 2: secret key `sk` leaked to adversary inside a Pair(pk, sk)
        CoreStmt::AdvChoose {
            m0: "m0".to_string(),
            m1: "m1".to_string(),
            st_out: "st1".to_string(),
            st_in: CoreExpr::AdvInit,
            arg: CoreExpr::Pair(Box::new(var("pk")), Box::new(var("sk"))),
        },
        CoreStmt::SampleBool {
            var: "b".to_string(),
        },
        CoreStmt::LetBind {
            var: "m".to_string(),
            expr: ite(var("b"), var("m1"), var("m0")),
        },
        CoreStmt::SampleScalar {
            var: "r".to_string(),
        },
        CoreStmt::LetBind {
            var: "c1".to_string(),
            expr: g_pow(CoreExpr::GGen, var("r")),
        },
        CoreStmt::LetBind {
            var: "c2".to_string(),
            expr: g_mul(var("m"), g_pow(var("pk"), var("r"))),
        },
        CoreStmt::AdvGuess {
            out: "guess".to_string(),
            st_out: "st2".to_string(),
            st_in: var("st1"),
            c1: var("c1"),
            c2: var("c2"),
        },
        CoreStmt::ReturnBool {
            expr: eq_bool(var("guess"), var("b")),
        },
    ]
}

// ============================================================================
// 1. Honest ElGamal Acceptance + JSON Round-Trip + Lean V3 Emission
// ============================================================================

#[test]
fn honest_elgamal_cert_v3_passes_struct_and_json() {
    let cert = honest_elgamal_cert();
    assert_eq!(cert.core_blake3.len(), 64);

    let res = check_cert_v3(&cert);
    assert!(res.accepted, "expected acceptance, got {:?}", res.error);
    assert_eq!(res.core_blake3, cert.core_blake3);
    assert_eq!(res.real_steps_checked, cert.real_steps.len());
    assert_eq!(res.ideal_steps_checked, cert.ideal_steps.len());
    assert!(res.error.is_none());

    let json = serde_json::to_string_pretty(&cert).expect("serialize cert v3");
    let json_res = check_cert_v3_json(&json);
    assert!(
        json_res.accepted,
        "expected JSON acceptance, got {:?}",
        json_res.error
    );
    assert_eq!(json_res.core_blake3, cert.core_blake3);
}

#[test]
fn emit_lean_v3_check_module_emits_expected_lean4_structure() {
    let cert = honest_elgamal_cert();
    let lean = emit_lean_v3_check_module(&cert);

    assert!(lean.contains("import ProofOven.Kernel.CoreV3"));
    assert!(lean.contains("open ProofOven.Kernel.CoreV3"));
    assert!(lean.contains("def cert : ReductionCertV3 := {"));
    assert!(lean.contains("theorem cert_valid : checkReductionCertV3 cert = true := by decide"));
    assert!(lean.contains("theorem security_theorem (Γ : CycGroup) (A : CoreAdversary Γ) :"));
    assert!(lean.contains("checkReductionCertV3_sound cert cert_valid Γ A"));
    assert!(lean.contains("#print axioms security_theorem"));
    assert!(lean.contains(".sampleScalar \"sk\""));
    assert!(lean.contains(".uniformGroupMask 4 (.ite (.var \"b\") (.var \"m1\") (.var \"m0\"))"));
    assert!(lean.contains(".rewriteExprAt 4 .powExp"));
    assert!(lean.contains(&format!("coreDigest := \"{}\"", cert.core_blake3)));
    assert!(lean.contains("Curve.P256 satisfies PrimeOrderGroup"));
}

// ============================================================================
// 2. Certificate Envelope & Strict JSON Tamper Tests
// ============================================================================

#[test]
fn tamper_digest_mismatch_rejected() {
    let mut cert = honest_elgamal_cert();
    let first = if cert.core_blake3.starts_with('0') {
        '1'
    } else {
        '0'
    };
    cert.core_blake3.replace_range(0..1, &first.to_string());

    let res = check_cert_v3(&cert);
    assert!(!res.accepted);
    assert!(
        res.error
            .as_deref()
            .unwrap_or("")
            .contains("core_blake3 mismatch"),
        "unexpected error: {:?}",
        res.error
    );
}

#[test]
fn tamper_wrong_schema_version_rejected() {
    for bad_ver in [0u32, 1, 2, 4, 99] {
        let mut cert = honest_elgamal_cert();
        cert.schema_version = bad_ver;
        let res = check_cert_v3(&cert);
        assert!(!res.accepted, "schema_version {} must be rejected", bad_ver);
        assert!(res
            .error
            .as_deref()
            .unwrap_or("")
            .contains("invalid schema_version"));
    }
}

#[test]
fn tamper_non_ind_cpa_notion_name_rejected() {
    let mut cert = honest_elgamal_cert();
    cert.notion_name = "IND_CCA".to_string();
    cert.seal_core_blake3();

    let res = check_cert_v3(&cert);
    assert!(!res.accepted, "non-IND_CPA notion_name must be rejected");
    assert!(
        res.error
            .as_deref()
            .unwrap_or("")
            .contains("IND_CPA"),
        "unexpected error: {:?}",
        res.error
    );
}

#[test]
fn tamper_unknown_json_field_rejected() {
    let cert = honest_elgamal_cert();
    let mut val = serde_json::to_value(&cert).unwrap();
    val.as_object_mut()
        .unwrap()
        .insert("smuggled_field".to_string(), serde_json::json!(true));
    let tampered = serde_json::to_string(&val).unwrap();
    let res = check_cert_v3_json(&tampered);
    assert!(!res.accepted);
    assert!(res
        .error
        .as_deref()
        .unwrap_or("")
        .contains("unknown field"));
}

#[test]
fn tamper_duplicate_json_key_and_trailing_garbage_rejected() {
    let cert = honest_elgamal_cert();
    let json = serde_json::to_string(&cert).unwrap();

    // Inject duplicate top-level key `"schema_version"`
    let dup_json = json.replacen(
        "\"schema_version\":3",
        "\"schema_version\":3,\"schema_version\":3",
        1,
    );
    let dup_res = check_cert_v3_json(&dup_json);
    assert!(!dup_res.accepted, "duplicate JSON key must be rejected");

    // Unicode-escaped duplicate key `\u0073chema_version`
    let uni_dup_json = json.replacen(
        "\"schema_version\":3",
        "\"schema_version\":3,\"\\u0073chema_version\":3",
        1,
    );
    let uni_res = check_cert_v3_json(&uni_dup_json);
    assert!(
        !uni_res.accepted,
        "unicode-escaped duplicate JSON key must be rejected"
    );

    // Trailing garbage after valid JSON object
    let trailing = format!("{} {{}}", json);
    let trail_res = check_cert_v3_json(&trailing);
    assert!(!trail_res.accepted, "trailing garbage must be rejected");
}

// ============================================================================
// 3. All 6 Spec 15 Slice 1 Soundness Mutants — ALL MUST BE REJECTED
// ============================================================================

#[test]
fn mutant_1_mask_dropped_rejected() {
    // 1a. Drop mask in real_game only -> real equivalence fails
    let mut cert = honest_elgamal_cert();
    cert.real_game = mask_dropped_elgamal_game();
    cert.seal_core_blake3();
    assert!(!check_cert_v3(&cert).accepted);

    // 1b. Attacker drops mask in ALL 3 programs to bypass real_steps -> ideal half fails!
    let mut forged = honest_elgamal_cert();
    forged.real_game = mask_dropped_elgamal_game();
    forged.ddh_real_composed = vec![
        CoreStmt::SampleScalar {
            var: "a".to_string(),
        },
        CoreStmt::SampleScalar {
            var: "r".to_string(),
        },
        CoreStmt::AdvChoose {
            m0: "m0".to_string(),
            m1: "m1".to_string(),
            st_out: "st1".to_string(),
            st_in: CoreExpr::AdvInit,
            arg: g_exp(var("a")),
        },
        CoreStmt::SampleBool {
            var: "b".to_string(),
        },
        CoreStmt::AdvGuess {
            out: "guess".to_string(),
            st_out: "st2".to_string(),
            st_in: var("st1"),
            c1: g_exp(var("r")),
            c2: ite(var("b"), var("m1"), var("m0")),
        },
        CoreStmt::ReturnBool {
            expr: eq_bool(var("guess"), var("b")),
        },
    ];
    forged.ddh_ideal_composed = vec![
        CoreStmt::SampleScalar {
            var: "a".to_string(),
        },
        CoreStmt::SampleScalar {
            var: "r".to_string(),
        },
        CoreStmt::SampleScalar {
            var: "c".to_string(),
        },
        CoreStmt::AdvChoose {
            m0: "m0".to_string(),
            m1: "m1".to_string(),
            st_out: "st1".to_string(),
            st_in: CoreExpr::AdvInit,
            arg: g_exp(var("a")),
        },
        CoreStmt::SampleBool {
            var: "b".to_string(),
        },
        CoreStmt::LetBind {
            var: "m".to_string(),
            expr: ite(var("b"), var("m1"), var("m0")),
        },
        CoreStmt::AdvGuess {
            out: "guess".to_string(),
            st_out: "st2".to_string(),
            st_in: var("st1"),
            c1: g_exp(var("r")),
            c2: var("m"),
        },
        CoreStmt::ReturnBool {
            expr: eq_bool(var("guess"), var("b")),
        },
    ];
    forged.seal_core_blake3();
    let res = check_cert_v3(&forged);
    assert!(
        !res.accepted,
        "mask-dropped forged certificate MUST be rejected"
    );
}

#[test]
fn mutant_2_sk_leaked_rejected() {
    // 2a. Leak Pair(pk, sk) to AdvChoose
    let mut cert = honest_elgamal_cert();
    cert.real_game = sk_leaked_elgamal_game();
    cert.seal_core_blake3();
    let res = check_cert_v3(&cert);
    assert!(!res.accepted, "Pair(pk, sk) leak MUST be rejected");

    // 2b. Leak raw scalar `sk` directly to AdvChoose in all 3 games
    let mut direct_leak = honest_elgamal_cert();
    let leak_prog = vec![
        CoreStmt::SampleScalar {
            var: "sk".to_string(),
        },
        CoreStmt::AdvChoose {
            m0: "m0".to_string(),
            m1: "m1".to_string(),
            st_out: "st1".to_string(),
            st_in: CoreExpr::AdvInit,
            arg: var("sk"), // Scalar, NOT Group!
        },
        CoreStmt::SampleBool {
            var: "b".to_string(),
        },
        CoreStmt::SampleScalar {
            var: "r".to_string(),
        },
        CoreStmt::AdvGuess {
            out: "guess".to_string(),
            st_out: "st2".to_string(),
            st_in: var("st1"),
            c1: g_exp(var("r")),
            c2: g_mul(ite(var("b"), var("m1"), var("m0")), g_exp(var("r"))),
        },
        CoreStmt::ReturnBool {
            expr: eq_bool(var("guess"), var("b")),
        },
    ];
    direct_leak.real_game = leak_prog.clone();
    direct_leak.ddh_real_composed = leak_prog;
    direct_leak.real_steps = vec![];
    direct_leak.seal_core_blake3();
    let res2 = check_cert_v3(&direct_leak);
    assert!(!res2.accepted, "direct scalar sk leak MUST be rejected");
    assert!(
        res2.error.as_deref().unwrap_or("").contains("ill-typed"),
        "expected type error, got {:?}",
        res2.error
    );
}

#[test]
fn mutant_3_reduction_drops_m_rejected() {
    let mut cert = honest_elgamal_cert();
    // Reduction drops `m`, passing only Z = GExp(NatMul(a, r)) to AdvGuess
    cert.ddh_real_composed[4] = CoreStmt::AdvGuess {
        out: "guess".to_string(),
        st_out: "st2".to_string(),
        st_in: var("st1"),
        c1: g_exp(var("r")),
        c2: g_exp(nat_mul(var("a"), var("r"))),
    };
    cert.seal_core_blake3();
    let res = check_cert_v3(&cert);
    assert!(
        !res.accepted,
        "reduction dropping message m MUST be rejected"
    );
}

#[test]
fn mutant_4_nat_add_instead_of_g_mul_rejected() {
    let mut cert = honest_elgamal_cert();
    cert.real_game[7] = CoreStmt::LetBind {
        var: "c2".to_string(),
        expr: nat_add(var("m"), g_pow(var("pk"), var("r"))),
    };
    cert.seal_core_blake3();
    let res = check_cert_v3(&cert);
    assert!(!res.accepted, "NatAdd instead of GMul MUST be rejected");

    // Also verify WrongOp is always rejected by prog_well_typed
    let mut wrong_cert = honest_elgamal_cert();
    wrong_cert.real_game[7] = CoreStmt::LetBind {
        var: "c2".to_string(),
        expr: CoreExpr::WrongOp {
            tag: "natAdd".to_string(),
            args: vec![var("m"), g_pow(var("pk"), var("r"))],
        },
    };
    wrong_cert.seal_core_blake3();
    assert!(!check_cert_v3(&wrong_cert).accepted);
}

#[test]
fn mutant_5_merged_adv_guess_rejected() {
    let two_guesses = vec![
        CoreStmt::SampleScalar {
            var: "a".to_string(),
        },
        CoreStmt::SampleScalar {
            var: "r".to_string(),
        },
        CoreStmt::AdvChoose {
            m0: "m0".to_string(),
            m1: "m1".to_string(),
            st_out: "st1".to_string(),
            st_in: CoreExpr::AdvInit,
            arg: g_exp(var("a")),
        },
        CoreStmt::SampleBool {
            var: "b".to_string(),
        },
        CoreStmt::AdvGuess {
            out: "g1".to_string(),
            st_out: "st2".to_string(),
            st_in: var("st1"),
            c1: g_exp(var("r")),
            c2: g_exp(nat_mul(var("a"), var("r"))),
        },
        CoreStmt::AdvGuess {
            out: "g2".to_string(),
            st_out: "st3".to_string(),
            st_in: var("st2"),
            c1: g_exp(var("r")),
            c2: g_exp(nat_mul(var("a"), var("r"))),
        },
        CoreStmt::ReturnBool {
            expr: eq_bool(var("g1"), var("g2")),
        },
    ];
    let one_guess_reused = vec![
        CoreStmt::SampleScalar {
            var: "a".to_string(),
        },
        CoreStmt::SampleScalar {
            var: "r".to_string(),
        },
        CoreStmt::AdvChoose {
            m0: "m0".to_string(),
            m1: "m1".to_string(),
            st_out: "st1".to_string(),
            st_in: CoreExpr::AdvInit,
            arg: g_exp(var("a")),
        },
        CoreStmt::SampleBool {
            var: "b".to_string(),
        },
        CoreStmt::AdvGuess {
            out: "g1".to_string(),
            st_out: "st2".to_string(),
            st_in: var("st1"),
            c1: g_exp(var("r")),
            c2: g_exp(nat_mul(var("a"), var("r"))),
        },
        CoreStmt::ReturnBool {
            expr: eq_bool(var("g1"), var("g1")),
        },
    ];
    // Neither DropDeadLet nor InlineLet may touch AdvGuess!
    assert!(apply_step_v3(&two_guesses, &CoreStepV3::DropDeadLet { stmt_idx: 5 }).is_err());
    assert!(apply_step_v3(&two_guesses, &CoreStepV3::InlineLet { stmt_idx: 5 }).is_err());
    assert!(check_equiv_steps_v3(&two_guesses, &one_guess_reused, &[]).is_err());
}

#[test]
fn mutant_6_swapped_adv_choose_and_adv_guess_rejected() {
    // Even if st_in/outputs are completely disjoint, AdvChoose <-> AdvGuess swap is FORBIDDEN!
    let prog = vec![
        CoreStmt::SampleScalar {
            var: "a".to_string(),
        },
        CoreStmt::SampleScalar {
            var: "r".to_string(),
        },
        CoreStmt::AdvChoose {
            m0: "m0".to_string(),
            m1: "m1".to_string(),
            st_out: "st1".to_string(),
            st_in: CoreExpr::AdvInit,
            arg: g_exp(var("a")),
        },
        CoreStmt::AdvGuess {
            out: "guess".to_string(),
            st_out: "st2".to_string(),
            st_in: CoreExpr::AdvInit,
            c1: g_exp(var("r")),
            c2: g_exp(var("a")),
        },
        CoreStmt::ReturnBool { expr: var("guess") },
    ];
    assert!(prog_well_typed(&prog).is_ok());
    let err = apply_step_v3(&prog, &CoreStepV3::SwapAdjacent { stmt_idx: 2 })
        .expect_err("AdvChoose <-> AdvGuess swap MUST be rejected");
    assert!(
        err.contains("forbidden swap"),
        "unexpected error message: {}",
        err
    );
}

// ============================================================================
// 4. Additional Step-Precondition Edge-Case Soundness Tests
// ============================================================================

#[test]
fn step_preconditions_capture_and_mask_edge_cases() {
    // InlineLet capture rejection: `let y = x; let x = 0; return (y == x)`
    let capture_prog = vec![
        CoreStmt::SampleScalar {
            var: "x".to_string(),
        },
        CoreStmt::LetBind {
            var: "y".to_string(),
            expr: g_exp(var("x")),
        },
        CoreStmt::SampleScalar {
            var: "x".to_string(),
        },
        CoreStmt::ReturnBool {
            expr: CoreExpr::EqGroup(Box::new(var("y")), Box::new(g_exp(var("x")))),
        },
    ];
    assert!(apply_step_v3(&capture_prog, &CoreStepV3::InlineLet { stmt_idx: 1 }).is_err());

    // UniformGroupMask rejected when `c` also appears unmasked in tail
    let unmasked_c = vec![
        CoreStmt::SampleScalar {
            var: "a".to_string(),
        },
        CoreStmt::SampleScalar {
            var: "c".to_string(),
        },
        CoreStmt::ReturnBool {
            expr: CoreExpr::EqGroup(
                Box::new(g_mul(g_exp(var("a")), g_exp(var("c")))),
                Box::new(g_exp(var("c"))), // unmasked occurrence of `c`!
            ),
        },
    ];
    assert!(apply_step_v3(
        &unmasked_c,
        &CoreStepV3::UniformGroupMask {
            stmt_idx: 1,
            mask_expr: g_exp(var("a")),
        }
    )
    .is_err());

    // Ideal half rejected when final ReturnBool compares `b == b` (always true, NOT 1/2!)
    let tautology_ideal = vec![
        CoreStmt::SampleBool {
            var: "b".to_string(),
        },
        CoreStmt::ReturnBool {
            expr: eq_bool(var("b"), var("b")),
        },
    ];
    assert!(check_ideal_half_v3(&tautology_ideal, &[]).is_err());
}

// ============================================================================
// 5. Exact Finite-Group Rust CoreV3 Executor Tests (q = 5)
// ============================================================================

#[test]
fn exact_finite_group_executor_q5_matches_lean_spike() {
    let break_adv = FinAdversary {
        name: "break_adv".to_string(),
        coins: 1,
        strategy: FinAdvStrategy::DeterministicConstant {
            m0: 0,
            m1: 1,
            guess_if_c2: 1,
        },
    };

    let real = honest_elgamal_real_game();
    let ddh_real = honest_elgamal_ddh_real_composed();
    let ddh_ideal = honest_elgamal_ddh_ideal_composed();
    let no_mask = mask_dropped_elgamal_game();

    // Exact match with specs/15-semantic-core-and-security-notions/spike/ElGamalSpike.lean!
    assert_eq!(eval_prog_fin_rust(5, &break_adv, &real), (30, 50));
    assert_eq!(eval_prog_fin_rust(5, &break_adv, &ddh_real), (30, 50));
    assert_eq!(eval_prog_fin_rust(5, &break_adv, &ddh_ideal), (125, 250));
    assert_eq!(eval_prog_fin_rust(5, &break_adv, &no_mask), (50, 50));

    // Key-recovery adversary breaks sk-leaked ElGamal with 50/50 on q = 5
    let key_adv = FinAdversary {
        name: "key_rec".to_string(),
        coins: 1,
        strategy: FinAdvStrategy::KeyRecoveryDistinguisher,
    };
    assert_eq!(
        eval_prog_fin_rust(5, &key_adv, &sk_leaked_elgamal_game()),
        (50, 50)
    );
    // And does NOT break honest ElGamal (30/50 on q = 5)
    assert_eq!(eval_prog_fin_rust(5, &key_adv, &real), (30, 50));

    // Budget guard prevents hangs on huge programs
    assert!(eval_prog_fin_rust_with_budget(5, &break_adv, &ddh_ideal, 10).is_err());
}

#[test]
fn every_verified_step_preserves_exact_finite_group_semantics() {
    let cert = honest_elgamal_cert();
    let adv = FinAdversary {
        name: "mask_drop".to_string(),
        coins: 1,
        strategy: FinAdvStrategy::MaskDropDistinguisher,
    };

    for q in [5u64, 7u64] {
        let (w0, t0) = eval_prog_fin_rust(q, &adv, &cert.real_game);
        let mut cur = cert.real_game.clone();
        for step in &cert.real_steps {
            cur = apply_step_v3(&cur, step).expect("valid real step");
            let (wi, ti) = eval_prog_fin_rust(q, &adv, &cur);
            assert_eq!(wi * t0, w0 * ti, "real step broke exact semantics at q={}", q);
        }

        let mut cur_ideal = cert.ddh_ideal_composed.clone();
        for step in &cert.ideal_steps {
            cur_ideal = apply_step_v3(&cur_ideal, step).expect("valid ideal step");
            let (wi, ti) = eval_prog_fin_rust(q, &adv, &cur_ideal);
            assert_eq!(
                wi * 2,
                ti,
                "ideal step broke exact 1/2 probability at q={}",
                q
            );
        }
    }
}

// ============================================================================
// 6. Small-Instance Advantage Curves (q in [5, 11, 23])
// ============================================================================

#[test]
fn advantage_curve_honest_shrinks_and_mutants_stay_half() {
    let qs = [5u64, 11, 23];

    // Honest ElGamal: advantage shrinks 0.100 -> 0.045 -> 0.022, non_shrinking_attack == false
    let honest_report = compute_advantage_curve(&honest_elgamal_real_game(), &qs);
    assert!(!honest_report.non_shrinking_attack);
    assert_eq!(honest_report.points.len(), 3);
    assert_eq!(honest_report.points[0].wins, 30);
    assert_eq!(honest_report.points[0].total, 50);
    assert!((honest_report.points[0].advantage - 0.100).abs() < 1e-9);
    assert_eq!(honest_report.points[1].wins, 132);
    assert_eq!(honest_report.points[1].total, 242);
    assert!((honest_report.points[1].advantage - (1.0 / 22.0)).abs() < 1e-9);
    assert_eq!(honest_report.points[2].wins, 552);
    assert_eq!(honest_report.points[2].total, 1058);
    assert!((honest_report.points[2].advantage - (1.0 / 46.0)).abs() < 1e-9);

    // Mask-dropped mutant: stays 0.500 across all q, non_shrinking_attack == true
    let nomask_report = compute_advantage_curve(&mask_dropped_elgamal_game(), &qs);
    assert!(nomask_report.non_shrinking_attack);
    for pt in &nomask_report.points {
        assert!((pt.advantage - 0.500).abs() < 1e-9);
    }

    // sk-leaked mutant: KeyRecoveryDistinguisher stays 0.500 across all q
    let leak_report = compute_advantage_curve(&sk_leaked_elgamal_game(), &qs);
    assert!(leak_report.non_shrinking_attack);
    assert_eq!(leak_report.adversary, "key_recovery_distinguisher");
    for pt in &leak_report.points {
        assert!((pt.advantage - 0.500).abs() < 1e-9);
    }

    // DDH-ideal: advantage is identically 0.000 across all q
    let ideal_report = compute_advantage_curve(&honest_elgamal_ddh_ideal_composed(), &qs);
    assert!(!ideal_report.non_shrinking_attack);
    for pt in &ideal_report.points {
        assert_eq!(pt.wins * 2, pt.total);
        assert!(pt.advantage.abs() < 1e-12);
    }

    // Digest determinism check
    let d1 = compute_core_v3_blake3(
        &honest_elgamal_real_game(),
        &honest_elgamal_ddh_real_composed(),
        &honest_elgamal_ddh_ideal_composed(),
    );
    let d2 = compute_core_v3_blake3(
        &honest_elgamal_real_game(),
        &honest_elgamal_ddh_real_composed(),
        &honest_elgamal_ddh_ideal_composed(),
    );
    assert_eq!(d1, d2);
    assert_eq!(d1.len(), 64);
}


#[test]
fn lean_v3_block_comment_metadata_cannot_escape_or_inject_commands() {
    let mut cert = honest_elgamal_cert();
    cert.theorem_name = "evil -/ axiom pwned : False /- end".into();
    cert.cost_summary = "cost -/ #eval 1 /- tail".into();
    cert.trusted_instance = Some("inst -/ theorem bad : False := by trivial /- x".into());
    let lean = emit_lean_v3_check_module(&cert);
    let import_pos = lean.find("import ProofOven.Kernel.CoreV3").expect("import line");
    let header = &lean[..import_pos];
    // Exactly one comment opener (line 1) and one closer (the generated final `-/` line).
    assert_eq!(header.matches("/-").count(), 1, "nested opener injected:\n{header}");
    assert_eq!(header.matches("-/").count(), 1, "comment closed early:\n{header}");
    assert!(
        header.lines().any(|l| l.trim() == "-/"),
        "generated closing comment line missing"
    );
    assert!(
        !header.lines().take_while(|l| l.trim() != "-/").any(|l| l.contains("-/")),
        "metadata line contains comment closer:\n{header}"
    );
    // The only top-level commands after the comment should be the intended import/open/def/theorem/#print;
    // metadata values containing `axiom pwned`, `theorem bad`, `#eval 1` appear strictly inside quoted string literals.
    let body = &lean[import_pos..];
    for line in body.lines() {
        let trimmed = line.trim();
        assert!(
            !trimmed.starts_with("axiom ")
                && !trimmed.starts_with("#eval ")
                && !trimmed.starts_with("theorem bad"),
            "injected top-level Lean command detected: {line}"
        );
    }
    assert!(body.contains("theoremName := \"evil -/ axiom pwned : False /- end\","));
    assert!(body.contains("costSummary := \"cost -/ #eval 1 /- tail\","));
    assert!(body.contains("trustedInstance := some \"inst -/ theorem bad : False := by trivial /- x\","));
}

#[test]
fn g8_trusted_instance_validates_against_prime_order_group_registry() {
    // Accepted recognized prime-order (cofactor-1) groups
    for valid_inst in [
        "P256 satisfies PrimeOrderGroup",
        "Curve.P256 satisfies PrimeOrderGroup",
        "P-384 satisfies PrimeOrderGroup",
        "Ristretto255 satisfies PrimeOrderGroup",
        "Decaf448 satisfies PrimeOrderGroup",
        "Pallas satisfies PrimeOrderGroup",
        "Vesta satisfies PrimeOrderGroup",
        "StarkCurve satisfies PrimeOrderGroup",
        "BN254 satisfies PrimeOrderGroup",
        "secp256k1 satisfies PrimeOrderGroup",
    ] {
        let mut cert = honest_elgamal_cert();
        cert.trusted_instance = Some(valid_inst.to_string());
        cert.seal_core_blake3();
        let res = check_cert_v3(&cert);
        assert!(
            res.accepted,
            "expected recognized prime-order group `{valid_inst}` to be accepted: {:?}",
            res
        );
    }

    // Rejected composite / cofactor > 1 / non-group / weak / unknown / malformed groups
    for invalid_inst in [
        "Z_15 satisfies PrimeOrderGroup",
        "Z_2 satisfies PrimeOrderGroup",
        "Z_15_star satisfies PrimeOrderGroup",
        "DummyTinyGroup satisfies PrimeOrderGroup",
        "P256 satisfies CompositeGroup",
        "Evil.P256 satisfies PrimeOrderGroup",
        "Curve25519 satisfies PrimeOrderGroup",
        "Ed25519 satisfies PrimeOrderGroup",
        "X25519 satisfies PrimeOrderGroup",
        "Curve448 satisfies PrimeOrderGroup",
        "Ed448 satisfies PrimeOrderGroup",
        "X448 satisfies PrimeOrderGroup",
        "BLS12-381 satisfies PrimeOrderGroup",
        "BabyJubJub satisfies PrimeOrderGroup",
        "JubJub satisfies PrimeOrderGroup",
        "Goldilocks satisfies PrimeOrderGroup",
        "",
        "   ",
    ] {
        let mut cert = honest_elgamal_cert();
        cert.trusted_instance = Some(invalid_inst.to_string());
        cert.seal_core_blake3();
        let res = check_cert_v3(&cert);
        assert!(
            !res.accepted,
            "expected composite/unknown trusted_instance `{invalid_inst}` to be REJECTED!"
        );
    }
}
