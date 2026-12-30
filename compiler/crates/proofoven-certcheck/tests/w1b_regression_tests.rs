//! Wave W1-B regression tests for `proofoven-certcheck`.

use num_bigint::BigUint;
use proofoven_certcheck::core_v3_correct::{
    check_correct_cert_v3, CCMethod, CCScheme, CCKind, CDomain, CExpr, CorrectProof,
    ProofCertificateV3Correct, CORE_V3_CORRECT_KIND, CORE_V3_CORRECT_SCHEMA_VERSION,
};
use proofoven_certcheck::core_v3_hybrid::{
    check_hybrid_cert_v3, HybridExpr, ProofCertificateV3Hybrid, CORE_V3_HYBRID_KIND,
    CORE_V3_HYBRID_SCHEMA_VERSION,
};
use proofoven_certcheck::core_v3_mac::{
    check_mac_cert_v3, MacExpr, ProofCertificateV3Mac, CORE_V3_MAC_KIND,
    CORE_V3_MAC_SCHEMA_VERSION,
};
use proofoven_certcheck::core_v3_sim::{
    check_sim_cert_v3, ProofCertificateV3Sim, SIM_V3_KIND, SIM_V3_SCHEMA_VERSION,
};
use proofoven_certcheck::{
    apply_prhl_step, check_certificate, check_certificate_json, check_certificate_v2,
    check_certificate_v2_json, inline_all_oracle_calls, is_identical_until_bad,
    replay_crypto_expr_steps, CheckLimits, CryptoBinOp, CryptoConst, CryptoExpr, CryptoExprStep,
    ExprPath, GameIr, GameStmt, HopEvidence, HopEvidenceV2, HopProof, HopProofV2, LratStep,
    NonNegRat, PrhlStep, ProofCertificateV1, ProofCertificateV2, RatBound, RejectReason,
    RewriteDir, RigorLevel,
};
use std::collections::BTreeMap;

const VALID_BLAKE3: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

fn v(s: &str) -> CryptoExpr {
    CryptoExpr::Var(s.to_string())
}

fn c0() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::Zero)
}

fn c1() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::One)
}

fn simple_game(name: &str, stmts: Vec<GameStmt>) -> GameIr {
    GameIr {
        name: name.to_string(),
        params: vec![],
        private_state: vec![],
        stmts,
    }
}

#[test]
fn r3_brg_07_serde_rejects_duplicate_keys_in_rat_bound_terms_and_v2_games() {
    let v1_dup_terms = r#"{
        "schema_version": 1,
        "rigor_level": "L3",
        "protocol_name": "P",
        "theorem_name": "T",
        "typed_ir_blake3": "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
        "proof_pure_digest": "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
        "claim_start": "G0",
        "claim_end": "G0",
        "declared_assumptions": [],
        "claimed_bound": {
            "const_part": {"num": "0", "den": "1"},
            "terms": {
                "Adv_DDH": {"num": "1", "den": "1"},
                "Adv_DDH": {"num": "0", "den": "1"}
            }
        },
        "hops": [],
        "axioms": ["propext"],
        "lrat_proofs": []
    }"#;
    assert!(
        serde_json::from_str::<ProofCertificateV1>(v1_dup_terms).is_err(),
        "serde_json::from_str::<ProofCertificateV1> must reject duplicate keys in RatBound::terms"
    );
    assert!(!check_certificate_json(v1_dup_terms).accepted);

    let v2_dup_games = r#"{
        "schema_version": 2,
        "rigor_level": "L3",
        "protocol_name": "P",
        "theorem_name": "T",
        "typed_ir_blake3": "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
        "proof_pure_digest": "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
        "claim_start": "G0",
        "claim_end": "G0",
        "declared_assumptions": [],
        "claimed_bound": {"const_part": {"num": "0", "den": "1"}, "terms": {}},
        "games": {
            "G0": {"name": "G0", "params": [], "private_state": [], "stmts": [{"Return": {"expr": {"Const": "Zero"}}}]},
            "G0": {"name": "G0", "params": [], "private_state": [], "stmts": [{"Return": {"expr": {"Const": "One"}}}]}
        },
        "hops": [],
        "axioms": ["propext"]
    }"#;
    assert!(
        serde_json::from_str::<ProofCertificateV2>(v2_dup_games).is_err(),
        "serde_json::from_str::<ProofCertificateV2> must reject duplicate keys in games map"
    );
    assert!(!check_certificate_v2_json(v2_dup_games).accepted);
}

#[test]
fn r3_brg_06_nbsp_blank_strings_and_zero_coeff_reduction_terms_rejected() {
    let mut cert = ProofCertificateV1 {
        schema_version: 1,
        rigor_level: RigorLevel::L3,
        protocol_name: "\u{00A0}".into(),
        theorem_name: "thm".into(),
        typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G0".into(),
        declared_assumptions: vec![],
        claimed_bound: RatBound::zero(),
        hops: vec![],
        axioms: vec!["propext".into()],
        lrat_proofs: vec![],
    };
    cert.seal_pure_digest();
    assert!(
        !check_certificate(&cert, &CheckLimits::default()).accepted,
        "NBSP-only protocol_name must be rejected"
    );

    // ReductionV2 with explicit zero-coeff term and custom_assumption_games rejected.
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: c0() }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
    let mut bad_terms = BTreeMap::new();
    bad_terms.insert("Adv(DDH)".to_string(), NonNegRat::zero());
    bad_terms.insert("Adv(PRF)".to_string(), NonNegRat::one());
    let loss_with_zero = RatBound {
        const_part: NonNegRat::zero(),
        terms: bad_terms,
    };
    let mut games = BTreeMap::new();
    games.insert("G0".into(), g0.clone());
    games.insert("G1".into(), g1.clone());
    let mut cert_v2 = ProofCertificateV2 {
        schema_version: 2,
        rigor_level: RigorLevel::L3,
        protocol_name: "P".into(),
        theorem_name: "T".into(),
        typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G1".into(),
        declared_assumptions: vec!["DDH".into()],
        claimed_bound: loss_with_zero.clone(),
        games: games.clone(),
        hops: vec![HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: loss_with_zero.clone(),
            evidence: HopEvidenceV2::ReductionV2 {
                assumption_name: "DDH".into(),
                reduction_ctx: simple_game(
                    "R",
                    vec![
                        GameStmt::OracleCall {
                            dst: "t".into(),
                            oracle_name: "O".into(),
                            args: vec![],
                        },
                        GameStmt::Return { expr: v("t") },
                    ],
                ),
                oracle_name: "O".into(),
                real_steps: vec![],
                ideal_steps: vec![],
                advantage_factor: NonNegRat::one(),
                reduction_loss_term: loss_with_zero,
                custom_assumption_games: None,
            },
        }],
        axioms: vec!["propext".into()],
        lrat_proofs: vec![],
    };
    cert_v2.seal_pure_digest();
    assert!(
        !check_certificate_v2(&cert_v2, &CheckLimits::default()).accepted,
        "ReductionV2 with zero-coeff term must be rejected"
    );

    // AUD-CERT-36: custom_assumption_games must be rejected even with matching endpoints.
    let valid_loss = RatBound::of_term("Adv(FakeAssump)".to_string(), NonNegRat::one());
    let mut cert_custom = ProofCertificateV2 {
        schema_version: 2,
        rigor_level: RigorLevel::L3,
        protocol_name: "P".into(),
        theorem_name: "T".into(),
        typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G1".into(),
        declared_assumptions: vec!["FakeAssump".into()],
        claimed_bound: valid_loss.clone(),
        games,
        hops: vec![HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: valid_loss.clone(),
            evidence: HopEvidenceV2::ReductionV2 {
                assumption_name: "FakeAssump".into(),
                reduction_ctx: simple_game(
                    "R",
                    vec![
                        GameStmt::OracleCall {
                            dst: "t".into(),
                            oracle_name: "O".into(),
                            args: vec![],
                        },
                        GameStmt::Return { expr: v("t") },
                    ],
                ),
                oracle_name: "O".into(),
                real_steps: vec![],
                ideal_steps: vec![],
                advantage_factor: NonNegRat::one(),
                reduction_loss_term: valid_loss,
                custom_assumption_games: Some((g0, g1)),
            },
        }],
        axioms: vec!["propext".into()],
        lrat_proofs: vec![],
    };
    cert_custom.seal_pure_digest();
    assert!(
        !check_certificate_v2(&cert_custom, &CheckLimits::default()).accepted,
        "AUD-CERT-36: custom_assumption_games must fail closed"
    );
}

#[test]
fn deep_slv_01_v1_lrat_unsat_hop_rejected_fail_closed() {
    let mut cert = ProofCertificateV1 {
        schema_version: 1,
        rigor_level: RigorLevel::L3,
        protocol_name: "P".into(),
        theorem_name: "T".into(),
        typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G1".into(),
        declared_assumptions: vec![],
        claimed_bound: RatBound::zero(),
        hops: vec![HopProof {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: RatBound::zero(),
            evidence: HopEvidence::LratUnsat {
                cnf: vec![vec![1], vec![-1]],
                steps: vec![LratStep::Add {
                    cid: 3,
                    lits: vec![],
                    hints: vec![1, 2],
                }],
            },
        }],
        axioms: vec!["propext".into()],
        lrat_proofs: vec![],
    };
    cert.seal_pure_digest();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(res.reject_reason, Some(RejectReason::LratInvalid { .. })));
}

#[test]
fn r4_prv_01_to_06_game_ir_soundness_regressions() {
    let lim = CheckLimits::default();

    // R4-PRV-05: SwapIndependent with stmt_idx = usize::MAX must return Err, never panic!
    let g_swap = simple_game(
        "G",
        vec![
            GameStmt::Assign { var: "a".into(), expr: c0() },
            GameStmt::Assign { var: "b".into(), expr: c1() },
            GameStmt::Return { expr: v("a") },
        ],
    );
    assert!(apply_prhl_step(&g_swap, &PrhlStep::SwapIndependent { stmt_idx: usize::MAX }, &lim).is_err());

    // R4-PRV-03: AlphaRename must reject renaming an unbound/free variable.
    let g_free = simple_game("G", vec![GameStmt::Return { expr: v("free_secret") }]);
    assert!(
        apply_prhl_step(
            &g_free,
            &PrhlStep::AlphaRename {
                old_var: "free_secret".into(),
                new_var: "other".into(),
            },
            &lim
        )
        .is_err(),
        "R4-PRV-03: AlphaRename of free variable must be rejected"
    );

    // R4-PRV-04: LoopUnroll must respect shadowing by SetFlag / If and reject mutating idx_var.
    let g_loop_mut = simple_game(
        "G",
        vec![
            GameStmt::Loop {
                idx_var: "i".into(),
                bound_expr: "2".into(),
                bound_val: 2,
                body: vec![GameStmt::Assign { var: "i".into(), expr: c1() }],
            },
            GameStmt::Return { expr: c0() },
        ],
    );
    assert!(
        apply_prhl_step(&g_loop_mut, &PrhlStep::LoopUnroll { stmt_idx: 0 }, &lim).is_err(),
        "R4-PRV-04: LoopUnroll mutating idx_var must be rejected"
    );

    // R4-PRV-01: InlineCall must enforce callee.name == oracle_name and reject arg clobbering.
    let g_call = simple_game(
        "G",
        vec![
            GameStmt::Assign { var: "m0".into(), expr: c0() },
            GameStmt::Assign { var: "m1".into(), expr: c1() },
            GameStmt::OracleCall {
                dst: "r".into(),
                oracle_name: "O_CPA".into(),
                args: vec![v("m1"), v("m0")],
            },
            GameStmt::Return { expr: v("r") },
        ],
    );
    let wrong_name_callee = GameIr {
        name: "EvilCallee".into(),
        params: vec!["a".into(), "b".into()],
        private_state: vec![],
        stmts: vec![GameStmt::Return { expr: v("a") }],
    };
    assert!(
        apply_prhl_step(
            &g_call,
            &PrhlStep::InlineCall {
                stmt_idx: 2,
                callee: wrong_name_callee,
            },
            &lim
        )
        .is_err(),
        "R4-PRV-01: mismatched callee.name != oracle_name must be rejected"
    );
    let clobber_callee = GameIr {
        name: "O_CPA".into(),
        params: vec!["m0".into(), "m1".into()],
        private_state: vec![],
        stmts: vec![GameStmt::Return { expr: v("m1") }],
    };
    assert!(
        apply_prhl_step(
            &g_call,
            &PrhlStep::InlineCall {
                stmt_idx: 2,
                callee: clobber_callee,
            },
            &lim
        )
        .is_err(),
        "R4-PRV-01: sequential arg clobbering O_CPA(m1, m0) must be rejected"
    );

    // R4-PRV-02: inline_all_oracle_calls must reject inlining inside Loop or >1 oracle calls.
    let g_loop_call = simple_game(
        "G",
        vec![
            GameStmt::Loop {
                idx_var: "i".into(),
                bound_expr: "2".into(),
                bound_val: 2,
                body: vec![GameStmt::OracleCall {
                    dst: "y".into(),
                    oracle_name: "O".into(),
                    args: vec![],
                }],
            },
            GameStmt::Return { expr: c0() },
        ],
    );
    let oracle = simple_game("O", vec![GameStmt::Return { expr: c1() }]);
    assert!(
        inline_all_oracle_calls(&g_loop_call, "O", &oracle).is_err(),
        "R4-PRV-02: oracle call inside Loop must be rejected"
    );

    // R4-PRV-06: is_identical_until_bad must reject bad_flag in params and dead SetFlag after Return.
    let g_param_flag = GameIr {
        name: "G0".into(),
        params: vec!["bad".into()],
        private_state: vec![],
        stmts: vec![
            GameStmt::SetFlag { bad_flag: "bad".into() },
            GameStmt::Return { expr: c0() },
        ],
    };
    let g_param_flag_2 = GameIr {
        name: "G1".into(),
        params: vec!["bad".into()],
        private_state: vec![],
        stmts: vec![
            GameStmt::SetFlag { bad_flag: "bad".into() },
            GameStmt::Return { expr: c1() },
        ],
    };
    assert!(
        is_identical_until_bad(&g_param_flag, &g_param_flag_2, "bad").is_err(),
        "R4-PRV-06: bad_flag in params must be rejected"
    );

    let g_dead0 = simple_game(
        "G0",
        vec![
            GameStmt::Return { expr: c0() },
            GameStmt::SetFlag { bad_flag: "bad".into() },
        ],
    );
    let g_dead1 = simple_game(
        "G1",
        vec![
            GameStmt::Return { expr: c1() },
            GameStmt::SetFlag { bad_flag: "bad".into() },
        ],
    );
    assert!(
        is_identical_until_bad(&g_dead0, &g_dead1, "bad").is_err(),
        "R4-PRV-06: dead SetFlag after Return must not justify earlier Return diff"
    );
}

#[test]
fn r3_brg_02_and_r3_prv_10_crypto_expr_parity() {
    // R3-BRG-02: rw_sample_commute must preserve bound variables `x` and `y`.
    let lhs = CryptoExpr::Sample(
        "x".into(),
        "D1".into(),
        Box::new(CryptoExpr::Sample(
            "y".into(),
            "D2".into(),
            Box::new(CryptoExpr::BinOp(
                CryptoBinOp::Xor,
                Box::new(v("x")),
                Box::new(v("y")),
            )),
        )),
    );
    let expected_rhs = CryptoExpr::Sample(
        "y".into(),
        "D2".into(),
        Box::new(CryptoExpr::Sample(
            "x".into(),
            "D1".into(),
            Box::new(CryptoExpr::BinOp(
                CryptoBinOp::Xor,
                Box::new(v("x")),
                Box::new(v("y")),
            )),
        )),
    );
    replay_crypto_expr_steps(
        &lhs,
        &expected_rhs,
        &[CryptoExprStep {
            rule_id: "rw_sample_commute".into(),
            dir: RewriteDir::Forward,
            path: ExprPath::Here,
        }],
        64,
        1024,
    )
    .expect("rw_sample_commute must preserve bound variables x/y");

    // R3-PRV-10: rw_aead_enc_dec_roundtrip rewrites to Var("m").
    let aead_lhs = CryptoExpr::App(
        "aead_dec".into(),
        vec![
            v("k"),
            v("n"),
            v("ad"),
            CryptoExpr::App("aead_enc".into(), vec![v("k"), v("n"), v("ad"), v("m")]),
        ],
    );
    replay_crypto_expr_steps(
        &aead_lhs,
        &v("m"),
        &[CryptoExprStep {
            rule_id: "rw_aead_enc_dec_roundtrip".into(),
            dir: RewriteDir::Forward,
            path: ExprPath::Here,
        }],
        64,
        1024,
    )
    .expect("rw_aead_enc_dec_roundtrip must rewrite to Var(\"m\")");
}

#[test]
fn core_v3_correct_and_slices_edge_cases() {
    // AUD-COR-42: ListOf(Nat(1), 10001) must NOT vacuously pass exhaustive check!
    let mut cert_10001 = ProofCertificateV3Correct {
        schema_version: CORE_V3_CORRECT_SCHEMA_VERSION,
        kind: CORE_V3_CORRECT_KIND.into(),
        theorem_name: "vacuous_10001".into(),
        scheme_name: "Vacuous".into(),
        scheme_kind: "SymEnc".into(),
        core_blake3: String::new(),
        core: CCScheme {
            scheme_name: "Vacuous".into(),
            kind: CCKind::SymEnc,
            key_domain: CDomain::Nat(1),
            msg_domain: CDomain::ListOf(Box::new(CDomain::Nat(1)), Some(10_001)),
            encrypt: CCMethod {
                params: vec!["m".into(), "k".into()],
                body: CExpr::ListNil,
                precondition: None,
            },
            decrypt: CCMethod {
                params: vec!["c".into(), "k".into()],
                body: CExpr::ListNil,
                precondition: None,
            },
        },
        proof: CorrectProof::Exhaustive,
    };
    cert_10001.seal_core_blake3();
    assert!(
        !check_correct_cert_v3(&cert_10001).accepted,
        "AUD-COR-42: n=10001 list_cartesian must fail closed"
    );

    // AUD-COR-44: MapRange with u64::MAX must fail closed without panicking!
    let mut cert_dos = ProofCertificateV3Correct {
        schema_version: CORE_V3_CORRECT_SCHEMA_VERSION,
        kind: CORE_V3_CORRECT_KIND.into(),
        theorem_name: "maprange_dos".into(),
        scheme_name: "Dos".into(),
        scheme_kind: "SymEnc".into(),
        core_blake3: String::new(),
        core: CCScheme {
            scheme_name: "Dos".into(),
            kind: CCKind::SymEnc,
            key_domain: CDomain::Nat(1),
            msg_domain: CDomain::Nat(1),
            encrypt: CCMethod {
                params: vec!["m".into(), "k".into()],
                body: CExpr::Len(Box::new(CExpr::MapRange {
                    var: "i".into(),
                    bound: Box::new(CExpr::NatLit(u64::MAX)),
                    body: Box::new(CExpr::Var("i".into())),
                })),
                precondition: None,
            },
            decrypt: CCMethod {
                params: vec!["c".into(), "k".into()],
                body: CExpr::Var("c".into()),
                precondition: None,
            },
        },
        proof: CorrectProof::Exhaustive,
    };
    cert_dos.seal_core_blake3();
    assert!(
        !check_correct_cert_v3(&cert_dos).accepted,
        "AUD-COR-44: MapRange u64::MAX must reject without panic"
    );

    // R3-BRG-04: Shr(1, 128) must be 0 (matching Lean Nat), NOT 1 (u128 mod-128 wrap)!
    let mut cert_shr = ProofCertificateV3Correct {
        schema_version: CORE_V3_CORRECT_SCHEMA_VERSION,
        kind: CORE_V3_CORRECT_KIND.into(),
        theorem_name: "shr_128".into(),
        scheme_name: "Shr128".into(),
        scheme_kind: "SymEnc".into(),
        core_blake3: String::new(),
        core: CCScheme {
            scheme_name: "Shr128".into(),
            kind: CCKind::SymEnc,
            key_domain: CDomain::Nat(1),
            msg_domain: CDomain::Nat(2),
            encrypt: CCMethod {
                params: vec!["m".into(), "k".into()],
                body: CExpr::Shr(Box::new(CExpr::Var("m".into())), Box::new(CExpr::NatLit(128))),
                precondition: None,
            },
            decrypt: CCMethod {
                params: vec!["c".into(), "k".into()],
                body: CExpr::Var("c".into()),
                precondition: None,
            },
        },
        proof: CorrectProof::Exhaustive,
    };
    cert_shr.seal_core_blake3();
    assert!(
        !check_correct_cert_v3(&cert_shr).accepted,
        "R3-BRG-04: Shr(1, 128) must equal 0 != 1"
    );

    // R2-LEAN-06: CDomain::Nat(0) rejected.
    let mut cert_nat0 = ProofCertificateV3Correct {
        schema_version: CORE_V3_CORRECT_SCHEMA_VERSION,
        kind: CORE_V3_CORRECT_KIND.into(),
        theorem_name: "nat0".into(),
        scheme_name: "Nat0".into(),
        scheme_kind: "SymEnc".into(),
        core_blake3: String::new(),
        core: CCScheme {
            scheme_name: "Nat0".into(),
            kind: CCKind::SymEnc,
            key_domain: CDomain::Nat(0),
            msg_domain: CDomain::Nat(2),
            encrypt: CCMethod {
                params: vec!["m".into(), "k".into()],
                body: CExpr::NatLit(0),
                precondition: None,
            },
            decrypt: CCMethod {
                params: vec!["c".into(), "k".into()],
                body: CExpr::NatLit(0),
                precondition: None,
            },
        },
        proof: CorrectProof::Exhaustive,
    };
    cert_nat0.seal_core_blake3();
    assert!(!check_correct_cert_v3(&cert_nat0).accepted);

    // DEEP-KRN-11: False precondition must fail closed instead of vacuously passing.
    let mut cert_pre_false = ProofCertificateV3Correct {
        schema_version: CORE_V3_CORRECT_SCHEMA_VERSION,
        kind: CORE_V3_CORRECT_KIND.into(),
        theorem_name: "pre_false".into(),
        scheme_name: "PreFalse".into(),
        scheme_kind: "SymEnc".into(),
        core_blake3: String::new(),
        core: CCScheme {
            scheme_name: "PreFalse".into(),
            kind: CCKind::SymEnc,
            key_domain: CDomain::Nat(4),
            msg_domain: CDomain::Nat(4),
            encrypt: CCMethod {
                params: vec!["m".into(), "k".into()],
                body: CExpr::Xor(Box::new(CExpr::Var("m".into())), Box::new(CExpr::Var("k".into()))),
                precondition: None,
            },
            decrypt: CCMethod {
                params: vec!["c".into(), "k".into()],
                body: CExpr::Xor(Box::new(CExpr::Var("c".into())), Box::new(CExpr::Var("k".into()))),
                precondition: Some(CExpr::BoolLit(false)),
            },
        },
        proof: CorrectProof::Exhaustive,
    };
    cert_pre_false.seal_core_blake3();
    assert!(!check_correct_cert_v3(&cert_pre_false).accepted);

    // CoreV3Mac tag_bits == 0 rejected
    let mut mac0 = ProofCertificateV3Mac {
        schema_version: CORE_V3_MAC_SCHEMA_VERSION,
        kind: CORE_V3_MAC_KIND.into(),
        theorem_name: "t".into(),
        scheme_name: "M".into(),
        notion_name: "EUF_CMA".into(),
        assumption_name: "PRF(F)".into(),
        reduction_name: "R".into(),
        tag_expr: MacExpr::PrfEval(Box::new(MacExpr::Key), Box::new(MacExpr::Msg)),
        verify_expr: MacExpr::EqTag(
            Box::new(MacExpr::TagArg),
            Box::new(MacExpr::PrfEval(
                Box::new(MacExpr::Key),
                Box::new(MacExpr::Msg),
            )),
        ),
        checks_fresh_msg: true,
        tag_bits: 0,
        q_t: 1,
        q_v: 1,
        claimed_guess_num: "1".into(),
        claimed_guess_den: "1".into(),
        core_blake3: String::new(),
    };
    mac0.seal_core_blake3();
    assert!(!check_mac_cert_v3(&mac0).accepted);

    // CoreV3Sim modulus < 2 rejected
    let mut sim1 = ProofCertificateV3Sim {
        schema_version: SIM_V3_SCHEMA_VERSION,
        kind: SIM_V3_KIND.into(),
        theorem_name: "t".into(),
        protocol_name: "P".into(),
        functionality_name: "F".into(),
        modulus: 1,
        total_parties: 2,
        threshold: 0,
        declared_leakage: vec![],
        cases: vec![],
        sim_blake3: String::new(),
    };
    sim1.seal_sim_blake3();
    assert!(!check_sim_cert_v3(&sim1).accepted);

    // CoreV3Hybrid kem_param == dem_param rejected
    let mut hyb_eq = ProofCertificateV3Hybrid {
        schema_version: CORE_V3_HYBRID_SCHEMA_VERSION,
        kind: CORE_V3_HYBRID_KIND.into(),
        theorem_name: "h_ind_cpa".into(),
        scheme_name: "H".into(),
        notion_name: "IND_CPA".into(),
        kem_param: "SAME".into(),
        dem_param: "SAME".into(),
        real_cipher_expr: HybridExpr::pair(
            HybridExpr::KemCt,
            HybridExpr::dem_encrypt(HybridExpr::KemSsReal, HybridExpr::PlainMsg),
        ),
        h1_cipher_expr: HybridExpr::pair(
            HybridExpr::KemCt,
            HybridExpr::dem_encrypt(HybridExpr::KemSsIdeal, HybridExpr::PlainMsg),
        ),
        ideal_cipher_expr: HybridExpr::pair(HybridExpr::KemCt, HybridExpr::DemIdealCt),
        assumptions: vec!["SAME".into()],
        claimed_kem_coeff: 1,
        claimed_dem_coeff: 1,
        core_blake3: String::new(),
    };
    hyb_eq.seal_core_blake3();
    assert!(!check_hybrid_cert_v3(&hyb_eq).accepted);
    let _ = BigUint::from(1u8);
}
