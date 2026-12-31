//! Spec 17 G-W5 Phase 2 (`B1-B`): Failing-first regression tests for
//! `DS:EXT-GW5-130`, `Opus:RT-2-1`, and `Opus:RT-4-7` (Lean 4 V3 metadata parity).

use proofoven_certcheck::core_v3::{
    apply_step_v3, check_cert_v3, emit_lean_v3_check_module, validate_trusted_instance_v3,
    CoreExpr, CoreProg, CoreStepV3, CoreStmt, ProofCertificateV3, CORE_V3_SCHEMA_VERSION,
};
use proofoven_certcheck::core_v3_correct::{
    emit_lean_v3_correct_module, CExpr, CCKind, CCMethod, CCScheme, CDomain, CorrectProof,
    ProofCertificateV3Correct, CORE_V3_CORRECT_KIND, CORE_V3_CORRECT_SCHEMA_VERSION,
};
use proofoven_certcheck::core_v3_hybrid::{
    emit_lean_v3_hybrid_module, HybridExpr, ProofCertificateV3Hybrid, CORE_V3_HYBRID_KIND,
    CORE_V3_HYBRID_SCHEMA_VERSION,
};
use proofoven_certcheck::core_v3_mac::{
    canonical_prf_tag_expr, canonical_prf_verify_expr, emit_lean_v3_mac_module,
    ProofCertificateV3Mac, CORE_V3_MAC_KIND, CORE_V3_MAC_SCHEMA_VERSION,
};
use proofoven_certcheck::core_v3_sim::{
    emit_lean_v3_sim_module, CorruptionCaseCert, ProofCertificateV3Sim, SimExpr, SimStepV3,
    SIM_V3_KIND, SIM_V3_SCHEMA_VERSION,
};
use std::path::PathBuf;
use std::process::Command;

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

fn nat_mul(a: CoreExpr, b: CoreExpr) -> CoreExpr {
    CoreExpr::NatMul(Box::new(a), Box::new(b))
}

fn ite(c: CoreExpr, t: CoreExpr, f: CoreExpr) -> CoreExpr {
    CoreExpr::Ite(Box::new(c), Box::new(t), Box::new(f))
}

fn eq_bool(a: CoreExpr, b: CoreExpr) -> CoreExpr {
    CoreExpr::EqBool(Box::new(a), Box::new(b))
}

fn honest_slice1_cert() -> ProofCertificateV3 {
    let real_game: CoreProg = vec![
        CoreStmt::SampleScalar { var: "sk".into() },
        CoreStmt::LetBind {
            var: "pk".into(),
            expr: g_pow(CoreExpr::GGen, var("sk")),
        },
        CoreStmt::AdvChoose {
            m0: "m0".into(),
            m1: "m1".into(),
            st_out: "st1".into(),
            st_in: CoreExpr::AdvInit,
            arg: var("pk"),
        },
        CoreStmt::SampleBool { var: "b".into() },
        CoreStmt::LetBind {
            var: "m".into(),
            expr: ite(var("b"), var("m1"), var("m0")),
        },
        CoreStmt::SampleScalar { var: "r".into() },
        CoreStmt::LetBind {
            var: "c1".into(),
            expr: g_pow(CoreExpr::GGen, var("r")),
        },
        CoreStmt::LetBind {
            var: "c2".into(),
            expr: g_mul(var("m"), g_pow(var("pk"), var("r"))),
        },
        CoreStmt::AdvGuess {
            out: "guess".into(),
            st_out: "st2".into(),
            st_in: var("st1"),
            c1: var("c1"),
            c2: var("c2"),
        },
        CoreStmt::ReturnBool {
            expr: eq_bool(var("guess"), var("b")),
        },
    ];
    let ddh_real_composed: CoreProg = vec![
        CoreStmt::SampleScalar { var: "a".into() },
        CoreStmt::SampleScalar { var: "b_s".into() },
        CoreStmt::AdvChoose {
            m0: "m0".into(),
            m1: "m1".into(),
            st_out: "st1".into(),
            st_in: CoreExpr::AdvInit,
            arg: g_exp(var("a")),
        },
        CoreStmt::SampleBool { var: "b".into() },
        CoreStmt::AdvGuess {
            out: "guess".into(),
            st_out: "st2".into(),
            st_in: var("st1"),
            c1: g_exp(var("b_s")),
            c2: g_mul(ite(var("b"), var("m1"), var("m0")), g_exp(nat_mul(var("a"), var("b_s")))),
        },
        CoreStmt::ReturnBool {
            expr: eq_bool(var("guess"), var("b")),
        },
    ];
    let ddh_ideal_composed: CoreProg = vec![
        CoreStmt::SampleScalar { var: "a".into() },
        CoreStmt::SampleScalar { var: "b_s".into() },
        CoreStmt::SampleScalar { var: "c".into() },
        CoreStmt::AdvChoose {
            m0: "m0".into(),
            m1: "m1".into(),
            st_out: "st1".into(),
            st_in: CoreExpr::AdvInit,
            arg: g_exp(var("a")),
        },
        CoreStmt::SampleBool { var: "b".into() },
        CoreStmt::AdvGuess {
            out: "guess".into(),
            st_out: "st2".into(),
            st_in: var("st1"),
            c1: g_exp(var("b_s")),
            c2: g_mul(ite(var("b"), var("m1"), var("m0")), g_exp(var("c"))),
        },
        CoreStmt::ReturnBool {
            expr: eq_bool(var("guess"), var("b")),
        },
    ];
    let real_steps = vec![
        CoreStepV3::RewriteExprAt { stmt_idx: 1, rule: proofoven_certcheck::core_v3::AlgRule::GenPowToExp },
        CoreStepV3::InlineLet { stmt_idx: 1 },
        CoreStepV3::RewriteExprAt { stmt_idx: 5, rule: proofoven_certcheck::core_v3::AlgRule::GenPowToExp },
        CoreStepV3::InlineLet { stmt_idx: 5 },
        CoreStepV3::RewriteExprAt { stmt_idx: 5, rule: proofoven_certcheck::core_v3::AlgRule::PowExp },
        CoreStepV3::InlineLet { stmt_idx: 5 },
        CoreStepV3::InlineLet { stmt_idx: 3 },
        CoreStepV3::SwapAdjacent { stmt_idx: 2 },
        CoreStepV3::SwapAdjacent { stmt_idx: 1 },
        CoreStepV3::AlphaRename { stmt_idx: 0, new_name: "a".into() },
        CoreStepV3::AlphaRename { stmt_idx: 1, new_name: "b_s".into() },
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
        theorem_name: "elgamal_cpa".into(),
        scheme_name: "MyElGamal".into(),
        notion_name: "IND_CPA".into(),
        assumption_name: "DDH(G)".into(),
        reduction_name: "R".into(),
        trusted_instance: Some("P256 satisfies PrimeOrderGroup".into()),
        cost_summary: "t(R) = t(A)".into(),
        real_game,
        ddh_real_composed,
        ddh_ideal_composed,
        real_steps,
        ideal_steps,
        core_blake3: String::new(),
    };
    cert.seal_core_blake3();
    cert
}

fn honest_slice2_cert() -> ProofCertificateV3Mac {
    let mut cert = ProofCertificateV3Mac {
        schema_version: CORE_V3_MAC_SCHEMA_VERSION,
        kind: CORE_V3_MAC_KIND.into(),
        theorem_name: "prf_mac_euf".into(),
        scheme_name: "PrfMac".into(),
        notion_name: "EUF_CMA".into(),
        assumption_name: "PRF(F)".into(),
        reduction_name: "R_Mac".into(),
        tag_expr: canonical_prf_tag_expr(),
        verify_expr: canonical_prf_verify_expr(),
        checks_fresh_msg: true,
        tag_bits: 128,
        q_t: 16,
        q_v: 1,
        claimed_guess_num: "1".into(),
        claimed_guess_den: (1u128 << 127).saturating_mul(2).to_string(),
        core_blake3: String::new(),
    };
    // Exact 2^128
    cert.claimed_guess_den = "340282366920938463463374607431768211456".into();
    cert.seal_core_blake3();
    cert
}

fn honest_slice3_cert() -> ProofCertificateV3Sim {
    let mut cert = ProofCertificateV3Sim {
        schema_version: SIM_V3_SCHEMA_VERSION,
        kind: SIM_V3_KIND.into(),
        theorem_name: "otp_realizes_f_smt".into(),
        protocol_name: "OTPChannel".into(),
        functionality_name: "F_SMT".into(),
        modulus: 257,
        total_parties: 2,
        threshold: 0,
        declared_leakage: vec!["msg_len".into()],
        cases: vec![CorruptionCaseCert {
            case_name: "passive".into(),
            corrupted_parties: vec![],
            real_sample_var: "pad".into(),
            sim_sample_var: "sim_ct".into(),
            real_view: SimExpr::Pair {
                a: Box::new(SimExpr::Leakage { name: "msg_len".into() }),
                b: Box::new(SimExpr::ModAdd {
                    a: Box::new(SimExpr::HonestInput { party: "Sender".into() }),
                    b: Box::new(SimExpr::SampleVar { name: "pad".into() }),
                }),
            },
            sim_view: SimExpr::Pair {
                a: Box::new(SimExpr::Leakage { name: "msg_len".into() }),
                b: Box::new(SimExpr::SampleVar { name: "sim_ct".into() }),
            },
            step: SimStepV3::PairRight {
                step: Box::new(SimStepV3::OtpUniformMask {
                    honest_party: "Sender".into(),
                }),
            },
        }],
        sim_blake3: String::new(),
    };
    cert.seal_sim_blake3();
    cert
}

fn honest_slice4_cert() -> ProofCertificateV3Hybrid {
    let mut cert = ProofCertificateV3Hybrid {
        schema_version: CORE_V3_HYBRID_SCHEMA_VERSION,
        kind: CORE_V3_HYBRID_KIND.into(),
        theorem_name: "hybrid_ind_cpa".into(),
        scheme_name: "HybridPKE".into(),
        notion_name: "IND_CPA".into(),
        kem_param: "KEM_IND_CPA(K)".into(),
        dem_param: "DEM_IND_CPA(D)".into(),
        real_cipher_expr: HybridExpr::canonical_real(),
        h1_cipher_expr: HybridExpr::canonical_h1(),
        ideal_cipher_expr: HybridExpr::canonical_ideal(),
        assumptions: vec!["KEM_IND_CPA(K)".into(), "DEM_IND_CPA(D)".into()],
        claimed_kem_coeff: 1,
        claimed_dem_coeff: 1,
        core_blake3: String::new(),
    };
    cert.seal_core_blake3();
    cert
}

fn honest_slice5_cert() -> ProofCertificateV3Correct {
    let core = CCScheme {
        scheme_name: "ShiftZ5".into(),
        kind: CCKind::SymEnc,
        key_domain: CDomain::Nat(5),
        msg_domain: CDomain::Nat(5),
        encrypt: CCMethod {
            params: vec!["m".into(), "k".into()],
            body: CExpr::ModAdd(
                Box::new(CExpr::Var("k".into())),
                Box::new(CExpr::Var("m".into())),
                5,
            ),
            precondition: None,
        },
        decrypt: CCMethod {
            params: vec!["c".into(), "k".into()],
            body: CExpr::ModSub(
                Box::new(CExpr::Var("c".into())),
                Box::new(CExpr::Var("k".into())),
                5,
            ),
            precondition: None,
        },
    };
    let mut cert = ProofCertificateV3Correct {
        schema_version: CORE_V3_CORRECT_SCHEMA_VERSION,
        kind: CORE_V3_CORRECT_KIND.into(),
        theorem_name: "ShiftZ5_correct".into(),
        scheme_name: "ShiftZ5".into(),
        scheme_kind: "SymEnc".into(),
        core,
        proof: CorrectProof::Exhaustive,
        core_blake3: String::new(),
    };
    cert.seal_core_blake3();
    cert
}

fn run_lean_snippet(name: &str, src: &str) -> (bool, String) {
    let lean_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../lean");
    let tmp = std::env::temp_dir().join(format!("proofoven_gw5_b1b_{name}_{}.lean", std::process::id()));
    std::fs::write(&tmp, src).expect("write temp lean file");
    let out = Command::new("lake")
        .args(["env", "lean", tmp.to_str().unwrap()])
        .current_dir(&lean_dir)
        .output()
        .expect("run lake env lean");
    let _ = std::fs::remove_file(&tmp);
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.success(), combined)
}

#[test]
fn ext_gw5_130_rejects_non_prime_order_trusted_instances() {
    for bad in [
        "curve25519 satisfies PrimeOrderGroup",
        "ed25519 satisfies PrimeOrderGroup",
        "x25519 satisfies PrimeOrderGroup",
        "curve448 satisfies PrimeOrderGroup",
        "ed448 satisfies PrimeOrderGroup",
        "x448 satisfies PrimeOrderGroup",
        "BabyJubJub satisfies PrimeOrderGroup",
        "JubJub satisfies PrimeOrderGroup",
        "Goldilocks satisfies PrimeOrderGroup",
        "BLS12-381 satisfies PrimeOrderGroup",
        "Curve.Ed25519 satisfies PrimeOrderGroup",
    ] {
        assert!(
            validate_trusted_instance_v3(bad).is_err(),
            "EXT-GW5-130: expected `{bad}` to be rejected by validate_trusted_instance_v3"
        );
        let mut cert = honest_slice1_cert();
        cert.trusted_instance = Some(bad.into());
        cert.seal_core_blake3();
        assert!(
            !check_cert_v3(&cert).accepted,
            "EXT-GW5-130: expected check_cert_v3 to reject `{bad}`"
        );
    }

    for good in [
        "P192 satisfies PrimeOrderGroup",
        "P224 satisfies PrimeOrderGroup",
        "P256 satisfies PrimeOrderGroup",
        "Curve.P256 satisfies PrimeOrderGroup",
        "P-384 satisfies PrimeOrderGroup",
        "P521 satisfies PrimeOrderGroup",
        "secp256k1 satisfies PrimeOrderGroup",
        "Ristretto255 satisfies PrimeOrderGroup",
        "Decaf448 satisfies PrimeOrderGroup",
        "Pallas satisfies PrimeOrderGroup",
        "Vesta satisfies PrimeOrderGroup",
        "StarkCurve satisfies PrimeOrderGroup",
        "BN254 satisfies PrimeOrderGroup",
    ] {
        assert!(
            validate_trusted_instance_v3(good).is_ok(),
            "EXT-GW5-130: expected genuine prime-order group `{good}` to be accepted"
        );
    }
}

#[test]
fn opus_rt_2_1_swap_adjacent_usize_max_returns_err_without_panic() {
    let cert = honest_slice1_cert();
    let res = apply_step_v3(
        &cert.real_game,
        &CoreStepV3::SwapAdjacent { stmt_idx: usize::MAX },
    );
    assert!(res.is_err(), "expected Err for SwapAdjacent usize::MAX");

    let mut bad_cert = cert.clone();
    bad_cert.real_steps = vec![CoreStepV3::SwapAdjacent { stmt_idx: usize::MAX }];
    bad_cert.seal_core_blake3();
    let chk = check_cert_v3(&bad_cert);
    assert!(!chk.accepted, "expected check_cert_v3 rejection for usize::MAX");
}

#[test]
fn opus_rt_4_7_lean_v3_checkers_reject_tampered_metadata() {
    // Slice 1: wrong schemaVersion, wrong assumptionName, bad trustedInstance
    let mut s1 = honest_slice1_cert();
    s1.trusted_instance = Some("BabyJubJub satisfies PrimeOrderGroup".into());
    s1.seal_core_blake3();
    let s1_lean = emit_lean_v3_check_module(&s1);
    assert!(s1_lean.contains("schemaVersion"), "Slice 1 Lean emitter must emit schemaVersion");
    assert!(s1_lean.contains("trustedInstance"), "Slice 1 Lean emitter must emit trustedInstance");
    let (ok, out) = run_lean_snippet("s1_bad_inst", &s1_lean);
    assert!(!ok, "Slice 1 Lean accepted BabyJubJub trustedInstance!\n{out}");

    // Slice 2: assumptionName = "EUF_CMA" (exact Opus RT-4-7 repro!)
    let mut s2 = honest_slice2_cert();
    s2.assumption_name = "EUF_CMA".into();
    s2.seal_core_blake3();
    let s2_lean = emit_lean_v3_mac_module(&s2);
    assert!(s2_lean.contains("assumptionName"), "Slice 2 Lean emitter must emit assumptionName");
    let (ok, out) = run_lean_snippet("s2_bad_assump", &s2_lean);
    assert!(!ok, "Slice 2 Lean accepted assumptionName=EUF_CMA!\n{out}");

    // Slice 3: wrong schemaVersion
    let mut s3 = honest_slice3_cert();
    s3.schema_version = 2;
    s3.seal_sim_blake3();
    let s3_lean = emit_lean_v3_sim_module(&s3);
    assert!(s3_lean.contains("schemaVersion"), "Slice 3 Lean emitter must emit schemaVersion");
    let (ok, out) = run_lean_snippet("s3_bad_schema", &s3_lean);
    assert!(!ok, "Slice 3 Lean accepted schemaVersion=2!\n{out}");

    // Slice 4: wrong kind
    let mut s4 = honest_slice4_cert();
    s4.kind = "forged_kind".into();
    s4.seal_core_blake3();
    let s4_lean = emit_lean_v3_hybrid_module(&s4);
    assert!(s4_lean.contains("schemaVersion"), "Slice 4 Lean emitter must emit schemaVersion");
    assert!(s4_lean.contains("kind :="), "Slice 4 Lean emitter must emit kind");
    let (ok, out) = run_lean_snippet("s4_bad_kind", &s4_lean);
    assert!(!ok, "Slice 4 Lean accepted forged kind!\n{out}");

    // Slice 5: wrong schemaVersion
    let mut s5 = honest_slice5_cert();
    s5.schema_version = 9;
    s5.seal_core_blake3();
    let s5_lean = emit_lean_v3_correct_module(&s5);
    assert!(s5_lean.contains("CorrectCertV3"), "Slice 5 Lean emitter must emit CorrectCertV3");
    let (ok, out) = run_lean_snippet("s5_bad_schema", &s5_lean);
    assert!(!ok, "Slice 5 Lean accepted schemaVersion=9!\n{out}");
}

#[test]
fn b1_review_core_v3_unicode_whitespace_parity() {
    // Non-breaking space (\u{00A0}) must be rejected as blank identically in Rust and Lean.
    let mut s1 = honest_slice1_cert();
    s1.theorem_name = "\u{00A0}".into();
    s1.seal_core_blake3();
    assert!(
        !proofoven_certcheck::core_v3::check_cert_v3(&s1).accepted,
        "Rust must reject U+00A0 blank theorem_name"
    );
    let (ok, out) = run_lean_snippet("s1_nbsp_blank", &emit_lean_v3_check_module(&s1));
    assert!(!ok, "Lean must reject U+00A0 blank theorem_name!\n{out}");

    // Leading/trailing U+00A0 around valid prime-order group must match Rust `str::trim()`.
    let mut s1_trim = honest_slice1_cert();
    s1_trim.trusted_instance = Some("\u{00A0}P-256\u{2003}".into());
    s1_trim.seal_core_blake3();
    assert!(
        proofoven_certcheck::core_v3::check_cert_v3(&s1_trim).accepted,
        "Rust must accept U+00A0/U+2003-padded P-256"
    );
    let (ok, out) = run_lean_snippet("s1_nbsp_trim", &emit_lean_v3_check_module(&s1_trim));
    assert!(ok, "Lean must accept U+00A0/U+2003-padded P-256!\n{out}");
}
