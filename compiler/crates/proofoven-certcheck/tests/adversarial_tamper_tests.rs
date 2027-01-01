//! 45+ distinct adversarial tamper vectors verifying that every single forgery,
//! bound violation, variable-capture trick, DoS attempt, axiom violation, and LRAT
//! corruption is rejected with the exact expected `RejectReason` and diagnostic code.

use num_bigint::BigUint;
use proofoven_certcheck::*;
use std::collections::BTreeMap;

const VALID_BLAKE3: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

fn rat(n: u64, d: u64) -> NonNegRat {
    NonNegRat::from_u64_ratio(n, d).unwrap()
}

fn bound_rat(n: u64, d: u64) -> RatBound {
    RatBound::of_rat(rat(n, d))
}

fn bound_term(key: &str, n: u64, d: u64) -> RatBound {
    RatBound::of_term(key, rat(n, d))
}

fn valid_unsat_lrat() -> (CnfFormula, Vec<LratStep>) {
    // Unsatisfiable 2-var CNF: (1 v 2), (1 v -2), (-1 v 2), (-1 v -2)
    let cnf = vec![vec![1, 2], vec![1, -2], vec![-1, 2], vec![-1, -2]];
    let steps = vec![
        LratStep::Add {
            cid: 5,
            lits: vec![1],
            hints: vec![1, 2],
        },
        LratStep::Add {
            cid: 6,
            lits: vec![],
            hints: vec![5, 3, 4],
        },
    ];
    (cnf, steps)
}

fn sample_valid_endpoint_trace() -> ReductionEndpointTrace {
    let lhs = CryptoExpr::BinOp(
        CryptoBinOp::Gexp,
        Box::new(CryptoExpr::Var("g".into())),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::ModAdd,
            Box::new(CryptoExpr::Var("a".into())),
            Box::new(CryptoExpr::Var("b".into())),
        )),
    );
    let rhs = CryptoExpr::BinOp(
        CryptoBinOp::Gexp,
        Box::new(CryptoExpr::Var("g".into())),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::ModAdd,
            Box::new(CryptoExpr::Var("b".into())),
            Box::new(CryptoExpr::Var("a".into())),
        )),
    );
    ReductionEndpointTrace {
        lhs,
        rhs,
        steps: vec![CryptoExprStep {
            rule_id: "rw_add_comm".into(),
            dir: RewriteDir::Forward,
            path: ExprPath::bin_r(ExprPath::Here),
        }],
    }
}

fn make_valid_base_cert() -> ProofCertificateV1 {
    // 3-hop chain: G0 -> G1 (CryptoExprEquiv) -> G2 (BadEvent 1/1000) -> G3 (Reduction DDH)
    let lhs = CryptoExpr::BinOp(
        CryptoBinOp::Gexp,
        Box::new(CryptoExpr::Var("g".into())),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::ModAdd,
            Box::new(CryptoExpr::Var("a".into())),
            Box::new(CryptoExpr::Var("b".into())),
        )),
    );
    let rhs = CryptoExpr::BinOp(
        CryptoBinOp::Gexp,
        Box::new(CryptoExpr::Var("g".into())),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::ModAdd,
            Box::new(CryptoExpr::Var("b".into())),
            Box::new(CryptoExpr::Var("a".into())),
        )),
    );

    let mut terms = BTreeMap::new();
    terms.insert("Adv_DDH".to_string(), rat(1, 1));
    let claimed_bound = RatBound {
        const_part: rat(1, 1000),
        terms,
    };

    let (cnf, lrat_steps) = valid_unsat_lrat();

    let mut cert = ProofCertificateV1 {
        schema_version: 1,
        rigor_level: RigorLevel::L3,
        protocol_name: "ElGamal_IND_CPA".into(),
        theorem_name: "elgamal_ind_cpa_l3".into(),
        typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G3".into(),
        declared_assumptions: vec!["DDH".into()],
        claimed_bound,
        hops: vec![
            HopProof {
                from_game: "G0".into(),
                to_game: "G1".into(),
                loss: RatBound::zero(),
                evidence: HopEvidence::CryptoExprEquiv {
                    lhs,
                    rhs,
                    steps: vec![CryptoExprStep {
                        rule_id: "rw_add_comm".into(),
                        dir: RewriteDir::Forward,
                        path: ExprPath::bin_r(ExprPath::Here),
                    }],
                    reversed: false,
                },
            },
            HopProof {
                from_game: "G1".into(),
                to_game: "G2".into(),
                loss: RatBound::zero(),
                evidence: HopEvidence::CryptoExprEquiv {
                    lhs: CryptoExpr::BinOp(
                        CryptoBinOp::Xor,
                        Box::new(CryptoExpr::Var("m".into())),
                        Box::new(CryptoExpr::Const(CryptoConst::Zero)),
                    ),
                    rhs: CryptoExpr::Var("m".into()),
                    steps: vec![CryptoExprStep {
                        rule_id: "rw_xor_zero_right".into(),
                        dir: RewriteDir::Forward,
                        path: ExprPath::Here,
                    }],
                    reversed: false,
                },
            },
            HopProof {
                from_game: "G2".into(),
                to_game: "G3".into(),
                loss: bound_term("Adv_DDH", 1, 1),
                evidence: HopEvidence::Reduction(ReductionEvidence {
                    assumption_name: "DDH".into(),
                    adversary_name: "B_ddh".into(),
                    advantage_factor: rat(1, 1),
                    reduction_loss_term: bound_term("Adv_DDH", 1, 1),
                    real_endpoint_trace: Some(sample_valid_endpoint_trace()),
                    ideal_endpoint_trace: Some(sample_valid_endpoint_trace()),
                }),
            },
        ],
        axioms: vec![
            "propext".into(),
            "Classical.choice".into(),
            "Quot.sound".into(),
        ],
        lrat_proofs: vec![AttachedLratProof {
            name: "sbox_diff_unsat".into(),
            cnf,
            steps: lrat_steps,
        }],
    };
    cert.seal_pure_digest();
    cert
}

fn single_hop_cert(
    assumptions: Vec<String>,
    hop_loss: RatBound,
    claimed: RatBound,
    evidence: HopEvidence,
) -> ProofCertificateV1 {
    let mut cert = ProofCertificateV1 {
        schema_version: 1,
        rigor_level: RigorLevel::L3,
        protocol_name: "TestProto".into(),
        theorem_name: "test_thm".into(),
        typed_ir_blake3: VALID_BLAKE3.into(),
        proof_pure_digest: String::new(),
        claim_start: "G0".into(),
        claim_end: "G1".into(),
        declared_assumptions: assumptions,
        claimed_bound: claimed,
        hops: vec![HopProof {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: hop_loss,
            evidence,
        }],
        axioms: vec!["propext".into()],
        lrat_proofs: vec![],
    };
    cert.seal_pure_digest();
    cert
}

// ============================================================================
// Positive controls: all valid variants + JSON round-trip + empty chain
// ============================================================================

#[test]
fn valid_full_certificate_and_all_evidence_variants_accept() {
    let cert = make_valid_base_cert();
    // Default CheckLimits MUST reject standalone unbound V1 `Reduction` hops.
    let default_res = check_certificate(&cert, &CheckLimits::default());
    assert!(!default_res.accepted, "default CheckLimits must reject unbound V1 Reduction");
    assert_eq!(default_res.diagnostic_code.as_deref(), Some("E_CERT_SOURCE_MISMATCH"));

    // With explicit VerifiedSourceBinding capability token, the structurally valid cert accepts.
    let binding = VerifiedSourceBinding::attest_verified_source(&cert.typed_ir_blake3).unwrap();
    let res = check_certificate_with_source_binding(&cert, &CheckLimits::default(), &binding);
    assert!(res.accepted, "expected accept, got: {:?}", res.reject_reason);
    assert_eq!(res.hops_checked, 3);
    assert_eq!(res.lrat_proofs_checked, 1);
    assert_eq!(res.cert_blake3.len(), 64);

    // JSON round-trip check (unbound V1 Reduction requires VerifiedSourceBinding per Kimi:RT-2-1)
    let json = serde_json::to_string(&cert).unwrap();
    let res_unbound = check_certificate_json(&json);
    assert!(!res_unbound.accepted);
    assert_eq!(res_unbound.diagnostic_code.as_deref(), Some("E_CERT_SOURCE_MISMATCH"));
    let res_json =
        check_certificate_json_with_source_binding(&json, &CheckLimits::default(), &binding);
    assert!(res_json.accepted);
    assert_eq!(res_json.cert_blake3, res.cert_blake3);

    // Empty hop chain with claim_start == claim_end is valid
    let mut empty = cert.clone();
    empty.claim_end = empty.claim_start.clone();
    empty.hops.clear();
    empty.lrat_proofs.clear();
    empty.seal_pure_digest();
    assert!(check_certificate(&empty, &CheckLimits::default()).accepted);

    // PC-04 (S1): V1 self-reported evidence forms now fail closed as unsupported.
    let stat = single_hop_cert(
        vec![],
        bound_rat(1, 512),
        bound_rat(1, 512),
        HopEvidence::Statistical(StatisticalEvidence {
            method: StatMethod::LeftoverHashLemma,
            detail: "universal hash entropy extraction".into(),
            distance_max: bound_rat(1, 512),
        }),
    );
    let res = check_certificate(&stat, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_STATISTICAL_INVALID"));

    let qrom = single_hop_cert(
        vec![],
        bound_rat(1, 64),
        bound_rat(1, 64),
        HopEvidence::QromO2h(QromO2hEvidence {
            variant: O2hVariant::SemiClassicalO2h,
            query_count: 1024,
            detail: "ML-KEM-768 FO transform O2H".into(),
            extract_bound: bound_rat(1, 64),
        }),
    );
    let res = check_certificate(&qrom, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_QROM_O2H_INVALID"));

    let hcoeff = single_hop_cert(
        vec![],
        bound_rat(3, 100),
        bound_rat(3, 100),
        HopEvidence::HCoeff(HCoeffEvidence {
            bad_flag: "key_mask_collision".into(),
            bad_prob_bound: bound_rat(2, 100),
            ratio_deficit_bound: bound_rat(1, 100),
        }),
    );
    let res = check_certificate(&hcoeff, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_HCOEFF_INVALID"));

    let indiff_sponge = single_hop_cert(
        vec![],
        bound_rat(1, 1024),
        bound_rat(1, 1024),
        HopEvidence::Indiff(IndiffEvidence {
            construction: "KeccakSponge".into(),
            ideal_primitive: "RandomPermutation".into(),
            simulator: "LazyPermSim".into(),
            sim_isolated: true,
            dist_bound: bound_rat(1, 1024),
        }),
    );
    let res = check_certificate(&indiff_sponge, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_INDIFF_INVALID"));

    let agm_classical = single_hop_cert(
        vec!["q-SDH".into()],
        bound_rat(1, 1024),
        bound_rat(1, 1024),
        HopEvidence::Agm(AgmEvidence {
            group_name: "BLS12-381".into(),
            assumption_name: "q-SDH".into(),
            poly_degree: 64,
            field_bits: 255,
            extract_bound: bound_rat(1, 1024),
            quantum_threat: false,
        }),
    );
    let res = check_certificate(&agm_classical, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_AGM_INVALID"));

    let lw = single_hop_cert(
        vec![],
        RatBound::zero(),
        RatBound::zero(),
        HopEvidence::LeanWitness(LeanWitnessEvidence {
            theorem_name: "ProofOven.Cert.OTP.otp_perfect".into(),
            axioms: vec!["propext".into(), "Classical.choice".into(), "Quot.sound".into()],
        }),
    );
    let res = check_certificate(&lw, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_LEAN_WITNESS_INVALID"));
}

// ============================================================================
// Tamper Vectors 1-8: CryptoExpr rewrites, paths, capture tricks, legacy L3
// ============================================================================

#[test]
fn tamper_01_forged_crypto_expr_rule_step() {
    let mut cert = make_valid_base_cert();
    // Claim g^(a+b) == g^a using rw_add_comm!
    cert.hops[0].evidence = HopEvidence::CryptoExprEquiv {
        lhs: CryptoExpr::BinOp(
            CryptoBinOp::Gexp,
            Box::new(CryptoExpr::Var("g".into())),
            Box::new(CryptoExpr::BinOp(
                CryptoBinOp::ModAdd,
                Box::new(CryptoExpr::Var("a".into())),
                Box::new(CryptoExpr::Var("b".into())),
            )),
        ),
        rhs: CryptoExpr::BinOp(
            CryptoBinOp::Gexp,
            Box::new(CryptoExpr::Var("g".into())),
            Box::new(CryptoExpr::Var("a".into())),
        ),
        steps: vec![CryptoExprStep {
            rule_id: "rw_add_comm".into(),
            dir: RewriteDir::Forward,
            path: ExprPath::bin_r(ExprPath::Here),
        }],
        reversed: false,
    };
    cert.seal_pure_digest();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::InvalidCryptoExprRewrite { hop_index: 0, .. })
    ));
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_REWRITE_REPLAY_FAILED"));
}

#[test]
fn tamper_02_wrong_expr_path() {
    let mut cert = make_valid_base_cert();
    if let HopEvidence::CryptoExprEquiv { steps, .. } = &mut cert.hops[0].evidence {
        // Point at BinL (which is Var("g")) instead of BinR (ModAdd(a, b))
        steps[0].path = ExprPath::bin_l(ExprPath::Here);
    }
    cert.seal_pure_digest();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::InvalidCryptoExprRewrite {
            hop_index: 0,
            step_index: Some(0),
            ..
        })
    ));
}

#[test]
fn tamper_03_sample_dist_expr_path_rejected() {
    let expr = CryptoExpr::Sample(
        "k".into(),
        "BitVec".into(),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::Xor,
            Box::new(CryptoExpr::Var("k".into())),
            Box::new(CryptoExpr::Var("m".into())),
        )),
    );
    let cert = single_hop_cert(
        vec![],
        RatBound::zero(),
        RatBound::zero(),
        HopEvidence::CryptoExprEquiv {
            lhs: expr.clone(),
            rhs: expr,
            steps: vec![CryptoExprStep {
                rule_id: "rw_xor_comm".into(),
                dir: RewriteDir::Forward,
                path: ExprPath::sample_dist(ExprPath::Here),
            }],
            reversed: false,
        },
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::InvalidCryptoExprRewrite {
            hop_index: 0,
            step_index: Some(0),
            ..
        })
    ));
}

#[test]
fn tamper_04_unknown_rule_id() {
    let mut cert = make_valid_base_cert();
    if let HopEvidence::CryptoExprEquiv { steps, .. } = &mut cert.hops[0].evidence {
        steps[0].rule_id = "rw_forged_magic_axiom".into();
    }
    cert.seal_pure_digest();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::UnknownRewriteRule {
            hop_index: 0,
            rule_id: "rw_forged_magic_axiom".into()
        })
    );
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_UNKNOWN_RULE"));
}

#[test]
fn tamper_05_variable_capture_otp_mask_self_xor() {
    // Attacker tries to prove `sample k : BitVec in k ^ k == sample k : BitVec in k`
    // (claiming 0 is uniform random!) via rw_otp_mask_elim with m := k!
    let lhs = CryptoExpr::Sample(
        "k".into(),
        "BitVec".into(),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::Xor,
            Box::new(CryptoExpr::Var("k".into())),
            Box::new(CryptoExpr::Var("k".into())),
        )),
    );
    let rhs = CryptoExpr::Sample(
        "k".into(),
        "BitVec".into(),
        Box::new(CryptoExpr::Var("k".into())),
    );
    let cert = single_hop_cert(
        vec![],
        RatBound::zero(),
        RatBound::zero(),
        HopEvidence::CryptoExprEquiv {
            lhs,
            rhs,
            steps: vec![CryptoExprStep {
                rule_id: "rw_otp_mask_elim".into(),
                dir: RewriteDir::Forward,
                path: ExprPath::Here,
            }],
            reversed: false,
        },
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::InvalidCryptoExprRewrite {
            hop_index: 0,
            step_index: Some(0),
            ..
        })
    ));
}

#[test]
fn tamper_06_variable_capture_dead_assign_escape() {
    // Attacker tries `let x = 0 in x == x` via rw_game_dead_assign_elim!
    let lhs = CryptoExpr::LetBind(
        "x".into(),
        Box::new(CryptoExpr::Const(CryptoConst::Zero)),
        Box::new(CryptoExpr::Var("x".into())),
    );
    let rhs = CryptoExpr::Var("x".into());
    let cert = single_hop_cert(
        vec![],
        RatBound::zero(),
        RatBound::zero(),
        HopEvidence::CryptoExprEquiv {
            lhs,
            rhs,
            steps: vec![CryptoExprStep {
                rule_id: "rw_game_dead_assign_elim".into(),
                dir: RewriteDir::Forward,
                path: ExprPath::Here,
            }],
            reversed: false,
        },
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::InvalidCryptoExprRewrite {
            hop_index: 0,
            step_index: Some(0),
            ..
        })
    ));

    // Also verify capture-avoiding subst_expr alpha-renames inner binder instead of capturing!
    let expr = CryptoExpr::LetBind(
        "x".into(),
        Box::new(CryptoExpr::Const(CryptoConst::One)),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::ModAdd,
            Box::new(CryptoExpr::Var("x".into())),
            Box::new(CryptoExpr::Var("y".into())),
        )),
    );
    let mut subst = BTreeMap::new();
    subst.insert("y".to_string(), CryptoExpr::Var("x".into()));
    let res_expr = subst_expr(&subst, &expr);
    if let CryptoExpr::LetBind(binder, _, body) = res_expr {
        assert_ne!(binder, "x", "binder must be alpha-renamed to avoid capturing free x");
        assert!(has_free_var("x", &body), "substituted free x must remain free");
    } else {
        panic!("expected LetBind");
    }
}

#[test]
fn tamper_07_nonzero_loss_on_crypto_expr_equiv() {
    let mut cert = make_valid_base_cert();
    cert.hops[0].loss = bound_rat(1, 1000);
    cert.claimed_bound = RatBound {
        const_part: rat(2, 1000),
        terms: cert.claimed_bound.terms.clone(),
    };
    cert.seal_pure_digest();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::InvalidCryptoExprRewrite { hop_index: 0, .. })
    ));
}

#[test]
fn tamper_08_legacy_raw_string_rewrite_forbidden_at_l3() {
    let cert = single_hop_cert(
        vec![],
        RatBound::zero(),
        RatBound::zero(),
        HopEvidence::LegacyRewriteEquiv {
            lhs: "(xor a b)".into(),
            rhs: "(xor b a)".into(),
            steps: vec![CryptoStep {
                rule_id: "rw_xor_comm".into(),
                direction: "forward".into(),
                before_exp: "(xor a b)".into(),
                after_exp: "(xor b a)".into(),
            }],
        },
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::LegacyRewriteForbiddenAtL3 { hop_index: 0 })
    );
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_LEGACY_REWRITE_L3"));
}

// ============================================================================
// Tamper Vectors 9-14: Hop continuity, empty chain, 1-ulp bound violation
// ============================================================================

#[test]
fn tamper_09_hop_discontinuity_skipped_game() {
    let mut cert = make_valid_base_cert();
    cert.hops[1].from_game = "G_FORGED".into();
    cert.seal_pure_digest();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::HopDiscontinuity {
            hop_index: 1,
            expected: "G1".into(),
            found: "G_FORGED".into(),
        })
    );
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_HOP_DISCONTINUITY"));
}

#[test]
fn tamper_10_hop_start_mismatch() {
    let mut cert = make_valid_base_cert();
    cert.claim_start = "G_WRONG_START".into();
    cert.seal_pure_digest();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::HopDiscontinuity {
            hop_index: 0,
            expected: "G_WRONG_START".into(),
            found: "G0".into(),
        })
    );
}

#[test]
fn tamper_11_hop_end_mismatch() {
    let mut cert = make_valid_base_cert();
    cert.claim_end = "G_WRONG_END".into();
    cert.seal_pure_digest();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::HopDiscontinuity {
            hop_index: 2,
            expected: "G_WRONG_END".into(),
            found: "G3".into(),
        })
    );
}

#[test]
fn tamper_12_empty_chain_start_neq_end() {
    let mut cert = make_valid_base_cert();
    cert.hops.clear();
    cert.seal_pure_digest();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::EmptyChainEndpointMismatch {
            claim_start: "G0".into(),
            claim_end: "G3".into(),
        })
    );
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_EMPTY_CHAIN_MISMATCH"));
}

#[test]
fn tamper_13_one_ulp_bound_violation() {
    // Hop loss is 1 * Adv_DDH + 1/1000000 + 1/1000001; claimed const_part is 1/1000000 (violated by 1/1000001!)
    let mut cert = make_valid_base_cert();
    cert.hops[2].loss.const_part = rat(1, 1_000_000).add_exact(&rat(1, 1_000_001));
    cert.claimed_bound.const_part = rat(1, 1_000_000);
    cert.seal_pure_digest();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::ClaimedBoundViolated { .. })
    ));
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_BOUND_EXCEEDED"));
}

#[test]
fn tamper_14_symbolic_term_bound_violation() {
    let mut cert = make_valid_base_cert();
    // Claim only 999999/1000000 * Adv_DDH while hop incurs 1 * Adv_DDH
    cert.claimed_bound
        .terms
        .insert("Adv_DDH".into(), rat(999_999, 1_000_000));
    cert.seal_pure_digest();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::ClaimedBoundViolated { .. })
    ));
}

// ============================================================================
// Tamper Vectors 15-17: Rational deserialization & constructor guards
// ============================================================================

#[test]
fn tamper_15_zero_denominator_rejected() {
    assert_eq!(
        NonNegRat::new(BigUint::from(1u32), BigUint::from(0u32)),
        Err(RatError::ZeroDenominator)
    );
    let cert = make_valid_base_cert();
    let mut json = serde_json::to_string(&cert).unwrap();
    json = json.replacen("\"den\":\"1000\"", "\"den\":\"0\"", 1);
    let res = check_certificate_json(&json);
    assert!(!res.accepted);
    assert!(matches!(res.reject_reason, Some(RejectReason::MalformedJson { .. })));
}

#[test]
fn tamper_16_negative_numeric_json_rejected() {
    let bad_json = r#"{"num": -1, "den": 5}"#;
    assert!(serde_json::from_str::<NonNegRat>(bad_json).is_err());

    let cert = make_valid_base_cert();
    let mut json = serde_json::to_string(&cert).unwrap();
    json = json.replacen("\"num\":\"1\"", "\"num\":-1", 1);
    let res = check_certificate_json(&json);
    assert!(!res.accepted);
    assert!(matches!(res.reject_reason, Some(RejectReason::MalformedJson { .. })));
}

#[test]
fn tamper_17_negative_string_or_float_json_rejected() {
    assert!(serde_json::from_str::<NonNegRat>(r#"{"num": "-1", "den": "5"}"#).is_err());
    assert!(serde_json::from_str::<NonNegRat>(r#"{"num": "1.5", "den": "5"}"#).is_err());
    assert!(serde_json::from_str::<NonNegRat>(r#"{"num": "NaN", "den": "1"}"#).is_err());
    assert!(serde_json::from_str::<NonNegRat>(r#"{"num": "", "den": "1"}"#).is_err());
}

// ============================================================================
// Tamper Vectors 18-32: All HopEvidence semantic invariants
// ============================================================================

#[test]
fn tamper_18_undeclared_assumption_in_reduction() {
    let cert = single_hop_cert(
        vec!["DDH".into()],
        bound_term("Adv_LWE", 1, 1),
        bound_term("Adv_LWE", 1, 1),
        HopEvidence::Reduction(ReductionEvidence {
            assumption_name: "LWE".into(),
            adversary_name: "B_lwe".into(),
            advantage_factor: rat(1, 1),
            reduction_loss_term: bound_term("Adv_LWE", 1, 1),
            real_endpoint_trace: None,
            ideal_endpoint_trace: None,
        }),
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::UndeclaredAssumption {
            hop_index: 0,
            assumption_name: "LWE".into()
        })
    );
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_UNDECLARED_ASSUMPTION"));
}

#[test]
fn tamper_19_zero_advantage_factor_in_reduction() {
    let cert = single_hop_cert(
        vec!["DDH".into()],
        bound_term("Adv_DDH", 1, 1),
        bound_term("Adv_DDH", 1, 1),
        HopEvidence::Reduction(ReductionEvidence {
            assumption_name: "DDH".into(),
            adversary_name: "B_ddh".into(),
            advantage_factor: NonNegRat::zero(),
            reduction_loss_term: bound_term("Adv_DDH", 1, 1),
            real_endpoint_trace: None,
            ideal_endpoint_trace: None,
        }),
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::ZeroAdvantageFactor { hop_index: 0 })
    );
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_ZERO_ADVANTAGE_FACTOR"));
}

#[test]
fn tamper_20_bad_event_identical_outside_false() {
    let cert = single_hop_cert(
        vec![],
        bound_rat(1, 100),
        bound_rat(1, 100),
        HopEvidence::BadEvent(BadEventEvidence {
            bad_flag: "bad_flag".into(),
            identical_outside: false,
            pr_bad_bound: bound_rat(1, 100),
        }),
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::BadEventNotIdenticalOutside { hop_index: 0 })
    );
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_BAD_EVENT_NOT_IDENTICAL"));
}

#[test]
fn tamper_21_bad_event_empty_bad_flag() {
    let cert = single_hop_cert(
        vec![],
        bound_rat(1, 100),
        bound_rat(1, 100),
        HopEvidence::BadEvent(BadEventEvidence {
            bad_flag: "   ".into(),
            identical_outside: true,
            pr_bad_bound: bound_rat(1, 100),
        }),
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(res.reject_reason, Some(RejectReason::EmptyBadFlag { hop_index: 0 }));
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_BAD_EVENT_EMPTY_FLAG"));
}

#[test]
fn tamper_22_statistical_empty_detail_and_custom_method() {
    let cert = single_hop_cert(
        vec![],
        bound_rat(1, 100),
        bound_rat(1, 100),
        HopEvidence::Statistical(StatisticalEvidence {
            method: StatMethod::Custom("".into()),
            detail: "valid".into(),
            distance_max: bound_rat(1, 100),
        }),
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::InvalidStatisticalEvidence { hop_index: 0, .. })
    ));

    let cert2 = single_hop_cert(
        vec![],
        bound_rat(1, 100),
        bound_rat(1, 100),
        HopEvidence::Statistical(StatisticalEvidence {
            method: StatMethod::BirthdayBound,
            detail: "".into(),
            distance_max: bound_rat(1, 100),
        }),
    );
    let res2 = check_certificate(&cert2, &CheckLimits::default());
    assert!(!res2.accepted);
    assert!(matches!(
        res2.reject_reason,
        Some(RejectReason::InvalidStatisticalEvidence { hop_index: 0, .. })
    ));
}

#[test]
fn tamper_23_qrom_o2h_zero_query_count() {
    let cert = single_hop_cert(
        vec![],
        bound_rat(1, 64),
        bound_rat(1, 64),
        HopEvidence::QromO2h(QromO2hEvidence {
            variant: O2hVariant::StandardO2h,
            query_count: 0,
            detail: "invalid zero queries".into(),
            extract_bound: bound_rat(1, 64),
        }),
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::InvalidQromO2h { hop_index: 0, .. })
    ));
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_QROM_O2H_INVALID"));
}

#[test]
fn tamper_24_hcoeff_vacuous_bound_ge_one() {
    let cert = single_hop_cert(
        vec![],
        bound_rat(1, 1),
        bound_rat(1, 1),
        HopEvidence::HCoeff(HCoeffEvidence {
            bad_flag: "bad_transcript".into(),
            bad_prob_bound: bound_rat(3, 5),
            ratio_deficit_bound: bound_rat(2, 5), // sums to 1/1 -> vacuous!
        }),
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::VacuousHCoeffBound { hop_index: 0 })
    );
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_HCOEFF_VACUOUS"));
}

#[test]
fn tamper_25_hcoeff_exceeds_hop_loss() {
    let cert = single_hop_cert(
        vec![],
        bound_rat(2, 100),
        bound_rat(2, 100),
        HopEvidence::HCoeff(HCoeffEvidence {
            bad_flag: "bad_transcript".into(),
            bad_prob_bound: bound_rat(2, 100),
            ratio_deficit_bound: bound_rat(1, 100), // 3/100 > 2/100
        }),
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::HopLossExceedsClaim { hop_index: 0, .. })
    ));
}

#[test]
fn tamper_26_indiff_unchopped_merkle_damgard() {
    for variant in ["MerkleDamgard", "merkle_damgard", "Merkle-Damgard", "MD"] {
        let cert = single_hop_cert(
            vec![],
            bound_rat(1, 1024),
            bound_rat(1, 1024),
            HopEvidence::Indiff(IndiffEvidence {
                construction: variant.into(),
                ideal_primitive: "IdealCompression".into(),
                simulator: "Sim".into(),
                sim_isolated: true,
                dist_bound: bound_rat(1, 1024),
            }),
        );
        let res = check_certificate(&cert, &CheckLimits::default());
        assert!(!res.accepted, "expected {variant} to be rejected");
        assert_eq!(
            res.reject_reason,
            Some(RejectReason::IndiffUnchoppedMerkleDamgard {
                hop_index: 0,
                construction: variant.into()
            })
        );
        assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_INDIFF_UNCHOPPED_MD"));
    }
}

#[test]
fn tamper_27_indiff_simulator_not_isolated() {
    let cert = single_hop_cert(
        vec![],
        bound_rat(1, 1024),
        bound_rat(1, 1024),
        HopEvidence::Indiff(IndiffEvidence {
            construction: "KeccakSponge".into(),
            ideal_primitive: "RandomPermutation".into(),
            simulator: "LeakySim".into(),
            sim_isolated: false,
            dist_bound: bound_rat(1, 1024),
        }),
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::IndiffSimulatorNotIsolated { hop_index: 0 })
    );
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_INDIFF_SIM_NOT_ISOLATED"));
}

#[test]
fn tamper_28_agm_quantum_threat_without_pq_hybrid() {
    let cert = single_hop_cert(
        vec!["q-SDH".into()],
        bound_rat(1, 1024),
        bound_rat(1, 1024),
        HopEvidence::Agm(AgmEvidence {
            group_name: "BLS12-381".into(),
            assumption_name: "q-SDH".into(),
            poly_degree: 32,
            field_bits: 255,
            extract_bound: bound_rat(1, 1024),
            quantum_threat: true,
        }),
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::AgmQuantumThreatWithoutPqHybrid { hop_index: 0 })
    );
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_AGM_QUANTUM_THREAT"));
}

#[test]
fn tamper_29_agm_poly_degree_zero() {
    let cert = single_hop_cert(
        vec!["q-SDH".into()],
        bound_rat(1, 1024),
        bound_rat(1, 1024),
        HopEvidence::Agm(AgmEvidence {
            group_name: "BLS12-381".into(),
            assumption_name: "q-SDH".into(),
            poly_degree: 0,
            field_bits: 255,
            extract_bound: bound_rat(1, 1024),
            quantum_threat: false,
        }),
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::InvalidAgm { hop_index: 0, .. })
    ));
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_AGM_INVALID"));
}

#[test]
fn tamper_30_agm_field_bits_under_128() {
    let cert = single_hop_cert(
        vec!["q-SDH".into()],
        bound_rat(1, 1024),
        bound_rat(1, 1024),
        HopEvidence::Agm(AgmEvidence {
            group_name: "WeakCurve64".into(),
            assumption_name: "q-SDH".into(),
            poly_degree: 8,
            field_bits: 127,
            extract_bound: bound_rat(1, 1024),
            quantum_threat: false,
        }),
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::InvalidAgm { hop_index: 0, .. })
    ));
}

#[test]
fn tamper_31_direct_admit_forbidden_at_l3() {
    let cert = single_hop_cert(
        vec![],
        RatBound::zero(),
        RatBound::zero(),
        HopEvidence::Admit {
            reason: "TODO prove later".into(),
        },
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::AdmitForbiddenAtL3 {
            hop_index: 0,
            reason: "TODO prove later".into()
        })
    );
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_ADMIT_FORBIDDEN_L3"));
}

#[test]
fn tamper_32_hidden_admit_in_branch_and_hybrid() {
    // Hidden Admit inside CaseSplit branch
    let cert_branch = single_hop_cert(
        vec![],
        RatBound::zero(),
        RatBound::zero(),
        HopEvidence::CaseSplit {
            branches: vec![
                HopEvidence::CryptoExprEquiv {
                    lhs: CryptoExpr::BinOp(
                        CryptoBinOp::Xor,
                        Box::new(CryptoExpr::Var("m".into())),
                        Box::new(CryptoExpr::Const(CryptoConst::Zero)),
                    ),
                    rhs: CryptoExpr::Var("m".into()),
                    steps: vec![CryptoExprStep {
                        rule_id: "rw_xor_zero_right".into(),
                        dir: RewriteDir::Forward,
                        path: ExprPath::Here,
                    }],
                    reversed: false,
                },
                HopEvidence::Admit {
                    reason: "sneaky branch gap".into(),
                },
            ],
        },
    );
    let res = check_certificate(&cert_branch, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::AdmitForbiddenAtL3 {
            hop_index: 0,
            reason: "sneaky branch gap".into()
        })
    );

    // Hidden Admit inside HybridLift
    let cert_hybrid = single_hop_cert(
        vec![],
        bound_rat(1, 100),
        bound_rat(1, 100),
        HopEvidence::HybridLift {
            count_expr: "q_queries".into(),
            inner: Box::new(HopEvidence::Admit {
                reason: "sneaky hybrid gap".into(),
            }),
        },
    );
    let res2 = check_certificate(&cert_hybrid, &CheckLimits::default());
    assert!(!res2.accepted);
    assert_eq!(
        res2.reject_reason,
        Some(RejectReason::AdmitForbiddenAtL3 {
            hop_index: 0,
            reason: "sneaky hybrid gap".into()
        })
    );
}

// ============================================================================
// Tamper Vectors 33-38: Axioms, Digests, Schema/Rigor, Malformed JSON
// ============================================================================

#[test]
fn tamper_33_forbidden_sorry_axiom_in_lean_witness() {
    let cert = single_hop_cert(
        vec![],
        RatBound::zero(),
        RatBound::zero(),
        HopEvidence::LeanWitness(LeanWitnessEvidence {
            theorem_name: "ProofOven.Cert.Forged".into(),
            axioms: vec!["propext".into(), "sorryAx".into()],
        }),
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::ForbiddenAxiom {
            axiom: "sorryAx".into()
        })
    );
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_FORBIDDEN_AXIOM"));
}

#[test]
fn tamper_34_custom_axiom_in_certificate_cone() {
    let mut cert = make_valid_base_cert();
    cert.axioms.push("ProofOven.Unsafe.trust_me_bro".into());
    cert.seal_pure_digest();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::ForbiddenAxiom {
            axiom: "ProofOven.Unsafe.trust_me_bro".into()
        })
    );
}

#[test]
fn tamper_35_invalid_or_short_typed_ir_blake3() {
    for bad in [
        "deadbeef",
        "0123456789ABCDEF0123456789abcdef0123456789abcdef0123456789abcdef", // uppercase
        "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz", // non-hex
    ] {
        let mut cert = make_valid_base_cert();
        cert.typed_ir_blake3 = bad.into();
        cert.seal_pure_digest();
        let res = check_certificate(&cert, &CheckLimits::default());
        assert!(!res.accepted);
        assert_eq!(
            res.reject_reason,
            Some(RejectReason::InvalidTypedIrDigest { digest: bad.into() })
        );
        assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_TYPED_IR_DIGEST"));
    }
}

#[test]
fn tamper_36_proof_pure_digest_mismatch() {
    let mut cert = make_valid_base_cert();
    // Flip a single character of proof_pure_digest
    let mut chars: Vec<char> = cert.proof_pure_digest.chars().collect();
    chars[0] = if chars[0] == 'a' { 'b' } else { 'a' };
    cert.proof_pure_digest = chars.into_iter().collect();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::ProofPureDigestMismatch { .. })
    ));
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_PURE_DIGEST_MISMATCH"));
}

#[test]
fn tamper_37_malformed_json() {
    let res = check_certificate_json("{ not valid json !!!");
    assert!(!res.accepted);
    assert!(matches!(res.reject_reason, Some(RejectReason::MalformedJson { .. })));
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_MALFORMED_JSON"));
}

#[test]
fn tamper_38_wrong_schema_version_and_rigor_level() {
    let mut cert = make_valid_base_cert();
    cert.schema_version = 2;
    cert.seal_pure_digest();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::InvalidSchemaVersion {
            found: 2,
            expected: 1
        })
    );

    let mut cert2 = make_valid_base_cert();
    cert2.rigor_level = RigorLevel::L2;
    cert2.seal_pure_digest();
    let res2 = check_certificate(&cert2, &CheckLimits::default());
    assert!(!res2.accepted);
    assert_eq!(
        res2.reject_reason,
        Some(RejectReason::UnsupportedRigorLevel {
            found: RigorLevel::L2
        })
    );
}

// ============================================================================
// Tamper Vectors 39-42: Resource Limit DoS Guards
// ============================================================================

#[test]
fn tamper_39_dos_max_expr_depth() {
    let mut deep = CryptoExpr::Var("x".into());
    for _ in 0..40 {
        deep = CryptoExpr::UnOp(CryptoUnOp::BvNot, Box::new(deep));
    }
    let cert = single_hop_cert(
        vec![],
        RatBound::zero(),
        RatBound::zero(),
        HopEvidence::CryptoExprEquiv {
            lhs: deep.clone(),
            rhs: deep,
            steps: vec![],
            reversed: false,
        },
    );
    let limits = CheckLimits {
        max_expr_depth: 16,
        ..CheckLimits::default()
    };
    let res = check_certificate(&cert, &limits);
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::ResourceLimitExceeded { ref resource, .. }) if resource == "max_expr_depth"
    ));
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_RESOURCE_LIMIT"));
}

#[test]
fn tamper_40_dos_max_expr_nodes() {
    let mut tree = CryptoExpr::Var("x".into());
    for _ in 0..7 {
        tree = CryptoExpr::BinOp(
            CryptoBinOp::Xor,
            Box::new(tree.clone()),
            Box::new(tree),
        );
    }
    let cert = single_hop_cert(
        vec![],
        RatBound::zero(),
        RatBound::zero(),
        HopEvidence::CryptoExprEquiv {
            lhs: tree.clone(),
            rhs: tree,
            steps: vec![],
            reversed: false,
        },
    );
    let limits = CheckLimits {
        max_expr_nodes: 64,
        ..CheckLimits::default()
    };
    let res = check_certificate(&cert, &limits);
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::ResourceLimitExceeded { ref resource, .. }) if resource == "max_expr_nodes"
    ));
}

#[test]
fn tamper_41_dos_max_rat_bits() {
    let huge_den = BigUint::from(1u32) << 2048usize;
    let huge_rat = NonNegRat::new(BigUint::from(1u32), huge_den).unwrap();
    let cert = single_hop_cert(
        vec![],
        RatBound::of_rat(huge_rat.clone()),
        RatBound::of_rat(huge_rat.clone()),
        HopEvidence::BadEvent(BadEventEvidence {
            bad_flag: "tiny".into(),
            identical_outside: true,
            pr_bad_bound: RatBound::of_rat(huge_rat),
        }),
    );
    let limits = CheckLimits {
        max_rat_bits: 512,
        ..CheckLimits::default()
    };
    let res = check_certificate(&cert, &limits);
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::ResourceLimitExceeded { ref resource, .. }) if resource == "max_rat_bits"
    ));
}

#[test]
fn tamper_42_dos_max_hops() {
    let cert = make_valid_base_cert(); // 3 hops
    let limits = CheckLimits {
        max_hops: 2,
        ..CheckLimits::default()
    };
    let res = check_certificate(&cert, &limits);
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::ResourceLimitExceeded {
            resource: "max_hops".into(),
            actual: 3,
            limit: 2
        })
    );
}

// ============================================================================
// Tamper Vectors 43-47: LRAT UNSAT Verification & Forgeries
// ============================================================================

#[test]
fn tamper_43_lrat_forged_hint_id() {
    let mut cert = make_valid_base_cert();
    cert.lrat_proofs[0].steps[0] = LratStep::Add {
        cid: 5,
        lits: vec![1],
        hints: vec![1, 999], // 999 does not exist!
    };
    cert.seal_pure_digest();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(res.reject_reason, Some(RejectReason::LratInvalid { .. })));
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_LRAT_INVALID"));
}

#[test]
fn tamper_44_lrat_non_rup_step() {
    // Clause [1, 2] is NOT unit under [-3] (open clause -> non-RUP!)
    let mut cert = make_valid_base_cert();
    cert.lrat_proofs[0].steps = vec![
        LratStep::Add {
            cid: 5,
            lits: vec![3],
            hints: vec![1],
        },
        LratStep::Add {
            cid: 6,
            lits: vec![],
            hints: vec![5, 3, 4],
        },
    ];
    cert.seal_pure_digest();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(res.reject_reason, Some(RejectReason::LratInvalid { .. })));
}

#[test]
fn tamper_45_lrat_missing_empty_clause() {
    let mut cert = make_valid_base_cert();
    // Valid RUP step [1], but proof stops before deriving []!
    cert.lrat_proofs[0].steps = vec![LratStep::Add {
        cid: 5,
        lits: vec![1],
        hints: vec![1, 2],
    }];
    cert.seal_pure_digest();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(res.reject_reason, Some(RejectReason::LratInvalid { .. })));
}

#[test]
fn tamper_46_lrat_empty_clause_forgery_on_sat_cnf() {
    // Satisfiable CNF: (1 v 2), (1 v -2) — satisfied by x1 = true!
    let sat_cnf = vec![vec![1, 2], vec![1, -2]];
    let forged_steps = vec![
        LratStep::Add {
            cid: 3,
            lits: vec![1],
            hints: vec![1, 2],
        },
        LratStep::Add {
            cid: 4,
            lits: vec![],
            hints: vec![3, 1, 2],
        },
    ];
    let cert = single_hop_cert(
        vec![],
        RatBound::zero(),
        RatBound::zero(),
        HopEvidence::LratUnsat {
            cnf: sat_cnf,
            steps: forged_steps,
        },
    );
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(res.reject_reason, Some(RejectReason::LratInvalid { .. })));
}

#[test]
fn tamper_47_lrat_dos_clause_limit() {
    let (cnf, steps) = valid_unsat_lrat();
    let cert = single_hop_cert(
        vec![],
        RatBound::zero(),
        RatBound::zero(),
        HopEvidence::LratUnsat { cnf, steps },
    );
    let limits = CheckLimits {
        max_lrat_clauses: 2, // cnf has 4 clauses
        ..CheckLimits::default()
    };
    let res = check_certificate(&cert, &limits);
    assert!(!res.accepted);
    assert!(matches!(res.reject_reason, Some(RejectReason::LratInvalid { .. })));
}

// ============================================================================
// Tamper Vectors 48-53: Canonical JSON Anti-Smuggling, Duplicate Keys, Bombs
// ============================================================================

#[test]
fn tamper_48_unknown_fields_smuggling_rejected_everywhere() {
    let cert = make_valid_base_cert();
    let base_json = serde_json::to_string(&cert).unwrap();
    let binding = VerifiedSourceBinding::attest_verified_source(&cert.typed_ir_blake3).unwrap();
    assert!(
        check_certificate_json_with_source_binding(&base_json, &CheckLimits::default(), &binding)
            .accepted
    );

    // 1. Top-level ProofCertificateV1 unknown field
    let smuggled_top = format!(
        "{},\"smuggled_flag\":true}}",
        &base_json[..base_json.len() - 1]
    );
    let res = check_certificate_json(&smuggled_top);
    assert!(!res.accepted);
    assert!(matches!(res.reject_reason, Some(RejectReason::MalformedJson { .. })));

    // 2. Unknown field inside HopProof
    let smuggled_hop = base_json.replacen(
        "\"from_game\":\"G0\"",
        "\"from_game\":\"G0\",\"evil_hop_field\":42",
        1,
    );
    assert!(!check_certificate_json(&smuggled_hop).accepted);

    // 3. Unknown field inside CryptoExprEquiv (struct variant of HopEvidence)
    let smuggled_ce = base_json.replacen(
        "\"kind\":\"crypto_expr_equiv\"",
        "\"kind\":\"crypto_expr_equiv\",\"extra_ce\":1",
        1,
    );
    assert!(!check_certificate_json(&smuggled_ce).accepted);

    // 4. Unknown field inside BadEvent (newtype variant of HopEvidence)
    let legacy_bad_json = serde_json::to_string(&single_hop_cert(
        vec![],
        bound_rat(1, 100),
        bound_rat(1, 100),
        HopEvidence::BadEvent(BadEventEvidence {
            bad_flag: "bad".into(),
            identical_outside: true,
            pr_bad_bound: bound_rat(1, 100),
        }),
    ))
    .unwrap();
    let smuggled_bad = legacy_bad_json.replacen(
        "\"kind\":\"bad_event\"",
        "\"kind\":\"bad_event\",\"extra_bad\":1",
        1,
    );
    assert!(!check_certificate_json(&smuggled_bad).accepted);

    // 5. Unknown field inside Reduction (newtype variant of HopEvidence)
    let smuggled_red = base_json.replacen(
        "\"kind\":\"reduction\"",
        "\"kind\":\"reduction\",\"extra_red\":\"oops\"",
        1,
    );
    assert!(!check_certificate_json(&smuggled_red).accepted);

    // 6. Unknown field inside CryptoExprStep
    let smuggled_step = base_json.replacen(
        "\"rule_id\":\"rw_add_comm\"",
        "\"rule_id\":\"rw_add_comm\",\"extra_step\":true",
        1,
    );
    assert!(!check_certificate_json(&smuggled_step).accepted);

    // 7. Unknown field inside CryptoExpr
    let smuggled_expr = base_json.replacen(
        "\"node\":\"var\"",
        "\"node\":\"var\",\"extra_node\":0",
        1,
    );
    assert!(!check_certificate_json(&smuggled_expr).accepted);

    // 8. Unknown field inside ExprPath
    let smuggled_path = base_json.replacen(
        "\"step\":\"bin_r\"",
        "\"step\":\"bin_r\",\"extra_path\":0",
        1,
    );
    assert!(!check_certificate_json(&smuggled_path).accepted);

    // 9. Unknown field inside RatBound
    let smuggled_rb = base_json.replacen(
        "\"const_part\":{",
        "\"extra_rb\":0,\"const_part\":{",
        1,
    );
    assert!(!check_certificate_json(&smuggled_rb).accepted);

    // 10. Unknown field inside NonNegRat
    let smuggled_rat = base_json.replacen(
        "\"den\":\"1000\"",
        "\"den\":\"1000\",\"extra_rat\":1",
        1,
    );
    assert!(!check_certificate_json(&smuggled_rat).accepted);

    // 11. Unknown field inside AttachedLratProof and LratStep
    let smuggled_lrat_att = base_json.replacen(
        "\"name\":\"sbox_diff_unsat\"",
        "\"name\":\"sbox_diff_unsat\",\"extra_lrat\":1",
        1,
    );
    assert!(!check_certificate_json(&smuggled_lrat_att).accepted);

    let smuggled_lrat_step = base_json.replacen(
        "\"kind\":\"add\"",
        "\"kind\":\"add\",\"extra_lrat_step\":1",
        1,
    );
    assert!(!check_certificate_json(&smuggled_lrat_step).accepted);

    // 12. Direct serde check on remaining structs/enums: CheckLimits, CryptoConst, StatMethod,
    // HCoeff, Indiff, Agm, QromO2h, Statistical, LeanWitness, LratStep::Del
    assert!(serde_json::from_str::<CheckLimits>(
        r#"{"max_hops":1,"max_expr_depth":1,"max_expr_nodes":1,"max_rat_bits":1,"max_lrat_clauses":1,"extra":1}"#
    ).is_err());
    assert!(serde_json::from_str::<CryptoConst>(
        r#"{"kind":"nat","value":5,"extra":1}"#
    ).is_err());
    assert!(serde_json::from_str::<StatMethod>(
        r#"{"kind":"custom","name":"foo","extra":1}"#
    ).is_err());
    assert!(serde_json::from_str::<LratStep>(
        r#"{"kind":"del","cid":5,"ids":[1],"extra":1}"#
    ).is_err());

    // Verify all other HopEvidence variants round-trip cleanly via JSON AND reject unknown fields
    let variants: Vec<ProofCertificateV1> = vec![
        single_hop_cert(
            vec![],
            bound_rat(1, 512),
            bound_rat(1, 512),
            HopEvidence::Statistical(StatisticalEvidence {
                method: StatMethod::LeftoverHashLemma,
                detail: "lhl".into(),
                distance_max: bound_rat(1, 512),
            }),
        ),
        single_hop_cert(
            vec![],
            bound_rat(1, 64),
            bound_rat(1, 64),
            HopEvidence::QromO2h(QromO2hEvidence {
                variant: O2hVariant::SemiClassicalO2h,
                query_count: 16,
                detail: "o2h".into(),
                extract_bound: bound_rat(1, 64),
            }),
        ),
        single_hop_cert(
            vec![],
            bound_rat(3, 100),
            bound_rat(3, 100),
            HopEvidence::HCoeff(HCoeffEvidence {
                bad_flag: "bad_tx".into(),
                bad_prob_bound: bound_rat(2, 100),
                ratio_deficit_bound: bound_rat(1, 100),
            }),
        ),
        single_hop_cert(
            vec![],
            bound_rat(1, 1024),
            bound_rat(1, 1024),
            HopEvidence::Indiff(IndiffEvidence {
                construction: "KeccakSponge".into(),
                ideal_primitive: "RandomPermutation".into(),
                simulator: "LazyPermSim".into(),
                sim_isolated: true,
                dist_bound: bound_rat(1, 1024),
            }),
        ),
        single_hop_cert(
            vec!["q-SDH".into()],
            bound_rat(1, 1024),
            bound_rat(1, 1024),
            HopEvidence::Agm(AgmEvidence {
                group_name: "BLS12-381".into(),
                assumption_name: "q-SDH".into(),
                poly_degree: 8,
                field_bits: 255,
                extract_bound: bound_rat(1, 1024),
                quantum_threat: false,
            }),
        ),
        single_hop_cert(
            vec![],
            RatBound::zero(),
            RatBound::zero(),
            HopEvidence::LeanWitness(LeanWitnessEvidence {
                theorem_name: "ProofOven.Cert.Ok".into(),
                axioms: vec!["propext".into()],
            }),
        ),
    ];

    for variant_cert in variants {
        let j = serde_json::to_string(&variant_cert).unwrap();
        // Round-trip deserialization still works for legacy evidence variants, but
        // PC-04 fail-closed verification rejects their self-reported semantics.
        assert!(serde_json::from_str::<ProofCertificateV1>(&j).is_ok());
        assert!(!check_certificate_json(&j).accepted);
        // Inject unknown field right after `"evidence":{`
        let tampered = j.replacen("\"evidence\":{", "\"evidence\":{\"smuggled\":true,", 1);
        let res = check_certificate_json(&tampered);
        assert!(
            !res.accepted,
            "smuggled field in evidence MUST be rejected: {tampered}"
        );
        assert!(matches!(
            res.reject_reason,
            Some(RejectReason::MalformedJson { .. })
        ));
    }
}

#[test]
fn tamper_49_duplicate_json_key_top_level() {
    let cert = make_valid_base_cert();
    let json = serde_json::to_string(&cert).unwrap();
    let dup = format!("{},\"schema_version\":1}}", &json[..json.len() - 1]);
    let res = check_certificate_json(&dup);
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::DuplicateJsonKey {
            key: "schema_version".into()
        })
    );
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_DUPLICATE_JSON_KEY")
    );
}

#[test]
fn tamper_50_duplicate_json_key_deeply_nested_unicode_and_large_object() {
    let cert = make_valid_base_cert();
    let json = serde_json::to_string(&cert).unwrap();

    // 1. Deeply nested duplicate key inside NonNegRat
    let dup_nested = json.replacen("\"den\":\"1000\"", "\"den\":\"1000\",\"den\":\"1000\"", 1);
    let res = check_certificate_json(&dup_nested);
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::DuplicateJsonKey { key: "den".into() })
    );
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_DUPLICATE_JSON_KEY")
    );

    // 2. Deeply nested duplicate key inside CryptoExprStep
    let dup_step = json.replacen(
        "\"rule_id\":\"rw_add_comm\"",
        "\"rule_id\":\"rw_add_comm\",\"rule_id\":\"rw_xor_comm\"",
        1,
    );
    let res2 = check_certificate_json(&dup_step);
    assert!(!res2.accepted);
    assert_eq!(
        res2.reject_reason,
        Some(RejectReason::DuplicateJsonKey {
            key: "rule_id".into()
        })
    );
    assert_eq!(
        res2.diagnostic_code.as_deref(),
        Some("E_CERT_DUPLICATE_JSON_KEY")
    );

    // 3. Unicode-escape smuggling: `"protocol\u005fname"` collides with `"protocol_name"`
    let dup_unicode = format!(
        "{},\"protocol\\u005fname\":\"Evil\"}}",
        &json[..json.len() - 1]
    );
    let res3 = check_certificate_json(&dup_unicode);
    assert!(!res3.accepted);
    assert_eq!(
        res3.reject_reason,
        Some(RejectReason::DuplicateJsonKey {
            key: "protocol_name".into()
        })
    );
    assert_eq!(
        res3.diagnostic_code.as_deref(),
        Some("E_CERT_DUPLICATE_JSON_KEY")
    );

    // 4. Large object (> 32 keys) duplicate detection (exercises BTreeSet upgrade)
    let mut big_obj = String::from("{");
    for i in 0..45 {
        big_obj.push_str(&format!("\"k{i}\":{i},"));
    }
    big_obj.push_str("\"k12\":999}");
    let res4 = check_certificate_json(&big_obj);
    assert!(!res4.accepted);
    assert_eq!(
        res4.reject_reason,
        Some(RejectReason::DuplicateJsonKey { key: "k12".into() })
    );
    assert_eq!(
        res4.diagnostic_code.as_deref(),
        Some("E_CERT_DUPLICATE_JSON_KEY")
    );
}

#[test]
fn tamper_51_trailing_garbage_rejected_and_trailing_whitespace_accepted() {
    let cert = make_valid_base_cert();
    let json = serde_json::to_string(&cert).unwrap();

    // Legal trailing RFC 8259 whitespace MUST accept (with explicit VerifiedSourceBinding)
    let with_ws = format!("  \n\t {json} \r\n\t ");
    let binding = VerifiedSourceBinding::attest_verified_source(&cert.typed_ir_blake3).unwrap();
    assert!(
        check_certificate_json_with_source_binding(&with_ws, &CheckLimits::default(), &binding)
            .accepted
    );

    // Any trailing non-whitespace bytes MUST reject as MalformedJson
    for suffix in [" trailing", "{}", " 0", ",", " null", "\x00"] {
        let bad = format!("{json}{suffix}");
        let res = check_certificate_json(&bad);
        assert!(!res.accepted, "trailing suffix {suffix:?} must be rejected");
        assert!(matches!(
            res.reject_reason,
            Some(RejectReason::MalformedJson { .. })
        ));
        assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_MALFORMED_JSON"));
    }
}

#[test]
fn tamper_52_deeply_nested_json_bombs_rejected_without_panic() {
    // 1. Just over depth limit (129 nested arrays)
    let bomb_129 = format!("{}{}", "[".repeat(129), "]".repeat(129));
    let res1 = check_certificate_json(&bomb_129);
    assert!(!res1.accepted);
    assert_eq!(
        res1.reject_reason,
        Some(RejectReason::ResourceLimitExceeded {
            resource: "max_json_depth".into(),
            actual: 129,
            limit: MAX_JSON_DEPTH as u64,
        })
    );
    assert_eq!(res1.diagnostic_code.as_deref(), Some("E_CERT_RESOURCE_LIMIT"));

    // 2. Massive 50,000-deep array bomb (would blow stack in recursive parser)
    let bomb_50k = format!("{}{}", "[".repeat(50_000), "]".repeat(50_000));
    let res2 = check_certificate_json(&bomb_50k);
    assert!(!res2.accepted);
    assert_eq!(
        res2.reject_reason,
        Some(RejectReason::ResourceLimitExceeded {
            resource: "max_json_depth".into(),
            actual: 129,
            limit: MAX_JSON_DEPTH as u64,
        })
    );

    // 3. Massive 5,000-deep nested object bomb
    let obj_bomb = format!("{}1{}", "{\"a\":".repeat(5_000), "}".repeat(5_000));
    let res3 = check_certificate_json(&obj_bomb);
    assert!(!res3.accepted);
    assert_eq!(
        res3.reject_reason,
        Some(RejectReason::ResourceLimitExceeded {
            resource: "max_json_depth".into(),
            actual: 129,
            limit: MAX_JSON_DEPTH as u64,
        })
    );
}

#[test]
fn tamper_53_oversized_json_payload_exceeds_16mib() {
    let oversized = " ".repeat(MAX_JSON_BYTES + 1);
    let res = check_certificate_json(&oversized);
    assert!(!res.accepted);
    assert_eq!(
        res.reject_reason,
        Some(RejectReason::ResourceLimitExceeded {
            resource: "max_json_bytes".into(),
            actual: (MAX_JSON_BYTES + 1) as u64,
            limit: MAX_JSON_BYTES as u64,
        })
    );
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_RESOURCE_LIMIT"));
}

// ============================================================================
// Wave 1B: ReductionEndpointTrace (verified real + ideal reduction endpoints)
// ============================================================================

fn elgamal_ddh_real_trace() -> ReductionEndpointTrace {
    // ElGamal DDH real endpoint: (g^a)^b  --rw_gexp_mul-->  g^(a * b)  --rw_mul_comm-->  g^(b * a)
    let lhs = CryptoExpr::BinOp(
        CryptoBinOp::Gexp,
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::Gexp,
            Box::new(CryptoExpr::Var("g".into())),
            Box::new(CryptoExpr::Var("a".into())),
        )),
        Box::new(CryptoExpr::Var("b".into())),
    );
    let rhs = CryptoExpr::BinOp(
        CryptoBinOp::Gexp,
        Box::new(CryptoExpr::Var("g".into())),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::ModMul,
            Box::new(CryptoExpr::Var("b".into())),
            Box::new(CryptoExpr::Var("a".into())),
        )),
    );
    ReductionEndpointTrace {
        lhs,
        rhs,
        steps: vec![
            CryptoExprStep {
                rule_id: "rw_gexp_mul".into(),
                dir: RewriteDir::Forward,
                path: ExprPath::Here,
            },
            CryptoExprStep {
                rule_id: "rw_mul_comm".into(),
                dir: RewriteDir::Forward,
                path: ExprPath::bin_r(ExprPath::Here),
            },
        ],
    }
}

fn elgamal_ddh_ideal_trace() -> ReductionEndpointTrace {
    // ElGamal DDH ideal endpoint: let x = g^z in (m_b * u)  --rw_game_alpha_rename-->  let y = g^z in (m_b * u)
    // followed by commutativity inside body: let y = g^z in (u * m_b)
    let gz = CryptoExpr::BinOp(
        CryptoBinOp::Gexp,
        Box::new(CryptoExpr::Var("g".into())),
        Box::new(CryptoExpr::Var("z".into())),
    );
    let lhs = CryptoExpr::LetBind(
        "x".into(),
        Box::new(gz.clone()),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::Gmul,
            Box::new(CryptoExpr::Var("m_b".into())),
            Box::new(CryptoExpr::Var("u".into())),
        )),
    );
    let rhs = CryptoExpr::LetBind(
        "y".into(),
        Box::new(gz),
        Box::new(CryptoExpr::BinOp(
            CryptoBinOp::Gmul,
            Box::new(CryptoExpr::Var("u".into())),
            Box::new(CryptoExpr::Var("m_b".into())),
        )),
    );
    ReductionEndpointTrace {
        lhs,
        rhs,
        steps: vec![
            CryptoExprStep {
                rule_id: "rw_game_alpha_rename".into(),
                dir: RewriteDir::Forward,
                path: ExprPath::Here,
            },
            CryptoExprStep {
                rule_id: "rw_gmul_comm".into(),
                dir: RewriteDir::Forward,
                path: ExprPath::let_body(ExprPath::Here),
            },
        ],
    }
}

#[test]
fn valid_verified_reduction_with_real_and_ideal_endpoint_traces_accepts() {
    let ev = ReductionEvidence {
        assumption_name: "DDH".into(),
        adversary_name: "B_elgamal_ddh".into(),
        advantage_factor: rat(1, 1),
        reduction_loss_term: bound_term("Adv_DDH", 1, 1),
        real_endpoint_trace: Some(elgamal_ddh_real_trace()),
        ideal_endpoint_trace: Some(elgamal_ddh_ideal_trace()),
    };
    assert!(ev.is_verified_reduction());

    let cert = single_hop_cert(
        vec!["DDH".into()],
        bound_term("Adv_DDH", 1, 1),
        bound_term("Adv_DDH", 1, 1),
        HopEvidence::Reduction(ev),
    );
    let binding = VerifiedSourceBinding::attest_verified_source(&cert.typed_ir_blake3).unwrap();
    let res = check_certificate_with_source_binding(&cert, &CheckLimits::default(), &binding);
    assert!(res.accepted, "expected accept, got: {:?}", res.reject_reason);

    // JSON round-trip with both endpoint traces present — standalone default rejects unbound V1 Reduction.
    let json = serde_json::to_string(&cert).unwrap();
    assert!(json.contains("\"real_endpoint_trace\""));
    assert!(json.contains("\"ideal_endpoint_trace\""));
    let res_unbound = check_certificate_json(&json);
    assert!(!res_unbound.accepted);
    assert_eq!(res_unbound.diagnostic_code.as_deref(), Some("E_CERT_SOURCE_MISMATCH"));
    let res_json =
        check_certificate_json_with_source_binding(&json, &CheckLimits::default(), &binding);
    assert!(res_json.accepted, "JSON round-trip failed: {:?}", res_json.reject_reason);

    // Unknown field smuggled inside ReductionEndpointTrace MUST be rejected
    let smuggled = json.replacen(
        "\"real_endpoint_trace\":{",
        "\"real_endpoint_trace\":{\"smuggled\":1,",
        1,
    );
    let res_smuggled = check_certificate_json(&smuggled);
    assert!(!res_smuggled.accepted);
    assert!(matches!(
        res_smuggled.reject_reason,
        Some(RejectReason::MalformedJson { .. })
    ));
}

#[test]
fn legacy_reduction_without_endpoint_traces_backwards_compatible() {
    let ev = ReductionEvidence {
        assumption_name: "DDH".into(),
        adversary_name: "B_legacy_ddh".into(),
        advantage_factor: rat(1, 1),
        reduction_loss_term: bound_term("Adv_DDH", 1, 1),
        real_endpoint_trace: None,
        ideal_endpoint_trace: None,
    };
    assert!(!ev.is_verified_reduction());

    let cert = single_hop_cert(
        vec!["DDH".into()],
        bound_term("Adv_DDH", 1, 1),
        bound_term("Adv_DDH", 1, 1),
        HopEvidence::Reduction(ev),
    );
    let json = serde_json::to_string(&cert).unwrap();
    assert!(!json.contains("real_endpoint_trace"));
    assert!(!json.contains("ideal_endpoint_trace"));
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted, "PC-04: opaque reduction must fail closed");
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_REDUCTION_INVALID"));
    assert!(!check_certificate_json(&json).accepted);
}

#[test]
fn tamper_54_reduction_tampered_real_endpoint_trace_rejected() {
    // 1. Wrong RHS on real_endpoint_trace
    let mut bad_rhs_trace = elgamal_ddh_real_trace();
    bad_rhs_trace.rhs = CryptoExpr::Var("forged_real".into());
    let ev_bad_rhs = ReductionEvidence {
        assumption_name: "DDH".into(),
        adversary_name: "B_elgamal_ddh".into(),
        advantage_factor: rat(1, 1),
        reduction_loss_term: bound_term("Adv_DDH", 1, 1),
        real_endpoint_trace: Some(bad_rhs_trace),
        ideal_endpoint_trace: Some(elgamal_ddh_ideal_trace()),
    };
    assert!(!ev_bad_rhs.is_verified_reduction());
    let cert1 = single_hop_cert(
        vec!["DDH".into()],
        bound_term("Adv_DDH", 1, 1),
        bound_term("Adv_DDH", 1, 1),
        HopEvidence::Reduction(ev_bad_rhs),
    );
    let res1 = check_certificate(&cert1, &CheckLimits::default());
    assert!(!res1.accepted);
    assert!(matches!(
        res1.reject_reason,
        Some(RejectReason::InvalidReductionEndpointTrace {
            hop_index: 0,
            ref endpoint,
            ..
        }) if endpoint == "real"
    ));
    assert_eq!(
        res1.diagnostic_code.as_deref(),
        Some("E_CERT_REDUCTION_ENDPOINT_INVALID")
    );

    // 2. Forged / unknown rule step on real_endpoint_trace
    let mut forged_step_trace = elgamal_ddh_real_trace();
    forged_step_trace.steps[0].rule_id = "rw_forged_magic_rule".into();
    let cert2 = single_hop_cert(
        vec!["DDH".into()],
        bound_term("Adv_DDH", 1, 1),
        bound_term("Adv_DDH", 1, 1),
        HopEvidence::Reduction(ReductionEvidence {
            assumption_name: "DDH".into(),
            adversary_name: "B_elgamal_ddh".into(),
            advantage_factor: rat(1, 1),
            reduction_loss_term: bound_term("Adv_DDH", 1, 1),
            real_endpoint_trace: Some(forged_step_trace),
            ideal_endpoint_trace: Some(elgamal_ddh_ideal_trace()),
        }),
    );
    let res2 = check_certificate(&cert2, &CheckLimits::default());
    assert!(!res2.accepted);
    assert!(matches!(
        res2.reject_reason,
        Some(RejectReason::InvalidReductionEndpointTrace {
            hop_index: 0,
            ref endpoint,
            ..
        }) if endpoint == "real"
    ));
    assert_eq!(
        res2.diagnostic_code.as_deref(),
        Some("E_CERT_REDUCTION_ENDPOINT_INVALID")
    );
}

#[test]
fn tamper_55_reduction_tampered_ideal_endpoint_trace_rejected() {
    // 1. Wrong RHS on ideal_endpoint_trace
    let mut bad_rhs_trace = elgamal_ddh_ideal_trace();
    bad_rhs_trace.rhs = CryptoExpr::Var("forged_ideal".into());
    let cert1 = single_hop_cert(
        vec!["DDH".into()],
        bound_term("Adv_DDH", 1, 1),
        bound_term("Adv_DDH", 1, 1),
        HopEvidence::Reduction(ReductionEvidence {
            assumption_name: "DDH".into(),
            adversary_name: "B_elgamal_ddh".into(),
            advantage_factor: rat(1, 1),
            reduction_loss_term: bound_term("Adv_DDH", 1, 1),
            real_endpoint_trace: Some(elgamal_ddh_real_trace()),
            ideal_endpoint_trace: Some(bad_rhs_trace),
        }),
    );
    let res1 = check_certificate(&cert1, &CheckLimits::default());
    assert!(!res1.accepted);
    assert!(matches!(
        res1.reject_reason,
        Some(RejectReason::InvalidReductionEndpointTrace {
            hop_index: 0,
            ref endpoint,
            ..
        }) if endpoint == "ideal"
    ));
    assert_eq!(
        res1.diagnostic_code.as_deref(),
        Some("E_CERT_REDUCTION_ENDPOINT_INVALID")
    );

    // 2. Variable-capture forgery on ideal_endpoint_trace (rw_game_alpha_rename with captured x)
    let captured_ideal = ReductionEndpointTrace {
        lhs: CryptoExpr::LetBind(
            "x".into(),
            Box::new(CryptoExpr::Var("z".into())),
            Box::new(CryptoExpr::Var("x".into())),
        ),
        rhs: CryptoExpr::LetBind(
            "y".into(),
            Box::new(CryptoExpr::Var("z".into())),
            Box::new(CryptoExpr::Var("x".into())),
        ),
        steps: vec![CryptoExprStep {
            rule_id: "rw_game_alpha_rename".into(),
            dir: RewriteDir::Forward,
            path: ExprPath::Here,
        }],
    };
    let cert2 = single_hop_cert(
        vec!["DDH".into()],
        bound_term("Adv_DDH", 1, 1),
        bound_term("Adv_DDH", 1, 1),
        HopEvidence::Reduction(ReductionEvidence {
            assumption_name: "DDH".into(),
            adversary_name: "B_elgamal_ddh".into(),
            advantage_factor: rat(1, 1),
            reduction_loss_term: bound_term("Adv_DDH", 1, 1),
            real_endpoint_trace: Some(elgamal_ddh_real_trace()),
            ideal_endpoint_trace: Some(captured_ideal),
        }),
    );
    let res2 = check_certificate(&cert2, &CheckLimits::default());
    assert!(!res2.accepted);
    assert!(matches!(
        res2.reject_reason,
        Some(RejectReason::InvalidReductionEndpointTrace {
            hop_index: 0,
            ref endpoint,
            ..
        }) if endpoint == "ideal"
    ));
    assert_eq!(
        res2.diagnostic_code.as_deref(),
        Some("E_CERT_REDUCTION_ENDPOINT_INVALID")
    );
}

#[test]
fn tamper_56_half_verified_reduction_rejected_both_directions() {
    // 1. real_endpoint_trace = Some, ideal_endpoint_trace = None -> REJECTED
    let ev_real_only = ReductionEvidence {
        assumption_name: "DDH".into(),
        adversary_name: "B_half_real".into(),
        advantage_factor: rat(1, 1),
        reduction_loss_term: bound_term("Adv_DDH", 1, 1),
        real_endpoint_trace: Some(elgamal_ddh_real_trace()),
        ideal_endpoint_trace: None,
    };
    assert!(!ev_real_only.is_verified_reduction());
    let cert1 = single_hop_cert(
        vec!["DDH".into()],
        bound_term("Adv_DDH", 1, 1),
        bound_term("Adv_DDH", 1, 1),
        HopEvidence::Reduction(ev_real_only),
    );
    let res1 = check_certificate(&cert1, &CheckLimits::default());
    assert!(!res1.accepted);
    assert!(matches!(
        res1.reject_reason,
        Some(RejectReason::InvalidReductionEndpointTrace {
            hop_index: 0,
            ref endpoint,
            ..
        }) if endpoint == "ideal"
    ));
    assert_eq!(
        res1.diagnostic_code.as_deref(),
        Some("E_CERT_REDUCTION_ENDPOINT_INVALID")
    );

    // 2. real_endpoint_trace = None, ideal_endpoint_trace = Some -> REJECTED
    let ev_ideal_only = ReductionEvidence {
        assumption_name: "DDH".into(),
        adversary_name: "B_half_ideal".into(),
        advantage_factor: rat(1, 1),
        reduction_loss_term: bound_term("Adv_DDH", 1, 1),
        real_endpoint_trace: None,
        ideal_endpoint_trace: Some(elgamal_ddh_ideal_trace()),
    };
    assert!(!ev_ideal_only.is_verified_reduction());
    let cert2 = single_hop_cert(
        vec!["DDH".into()],
        bound_term("Adv_DDH", 1, 1),
        bound_term("Adv_DDH", 1, 1),
        HopEvidence::Reduction(ev_ideal_only),
    );
    let res2 = check_certificate(&cert2, &CheckLimits::default());
    assert!(!res2.accepted);
    assert!(matches!(
        res2.reject_reason,
        Some(RejectReason::InvalidReductionEndpointTrace {
            hop_index: 0,
            ref endpoint,
            ..
        }) if endpoint == "real"
    ));
    assert_eq!(
        res2.diagnostic_code.as_deref(),
        Some("E_CERT_REDUCTION_ENDPOINT_INVALID")
    );
}

#[test]
fn tamper_57_reduction_endpoint_trace_resource_limits_enforced() {
    let cert = single_hop_cert(
        vec!["DDH".into()],
        bound_term("Adv_DDH", 1, 1),
        bound_term("Adv_DDH", 1, 1),
        HopEvidence::Reduction(ReductionEvidence {
            assumption_name: "DDH".into(),
            adversary_name: "B_dos".into(),
            advantage_factor: rat(1, 1),
            reduction_loss_term: bound_term("Adv_DDH", 1, 1),
            real_endpoint_trace: Some(elgamal_ddh_real_trace()),
            ideal_endpoint_trace: Some(elgamal_ddh_ideal_trace()),
        }),
    );

    // 1. max_hops limits steps per endpoint trace
    let res_steps = check_certificate(
        &cert,
        &CheckLimits {
            max_hops: 1,
            ..CheckLimits::default()
        },
    );
    assert!(!res_steps.accepted);
    assert_eq!(
        res_steps.reject_reason,
        Some(RejectReason::ResourceLimitExceeded {
            resource: "max_hops".into(),
            actual: 2,
            limit: 1,
        })
    );

    // 2. max_expr_depth enforced on endpoint trace ASTs
    let res_depth = check_certificate(
        &cert,
        &CheckLimits {
            max_expr_depth: 1,
            ..CheckLimits::default()
        },
    );
    assert!(!res_depth.accepted);
    assert!(matches!(
        res_depth.reject_reason,
        Some(RejectReason::ResourceLimitExceeded { ref resource, .. }) if resource == "max_expr_depth"
    ));

    // 3. max_expr_nodes enforced on endpoint trace ASTs
    let res_nodes = check_certificate(
        &cert,
        &CheckLimits {
            max_expr_nodes: 2,
            ..CheckLimits::default()
        },
    );
    assert!(!res_nodes.accepted);
    assert!(matches!(
        res_nodes.reject_reason,
        Some(RejectReason::ResourceLimitExceeded { ref resource, .. }) if resource == "max_expr_nodes"
    ));
}


#[test]
fn pc04_fixture_opaque_v1_reduction_is_rejected_as_unsupported() {
    let fixture = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../specs/16-soundness-remediation/fixtures/pc04_forged_v1_opaque_reduction.json");
    let raw = std::fs::read_to_string(&fixture).expect("read pc04 fixture");
    let res = check_certificate_json(&raw);
    assert!(!res.accepted, "PC-04 opaque V1 reduction must be rejected");
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_REDUCTION_INVALID")
    );
}

#[test]
fn verified_source_binding_rejects_invalid_digests_and_limits_cannot_allow_unbound_v1() {
    // Empty, short, wrong-length, and non-hex digests must all be rejected.
    assert!(VerifiedSourceBinding::attest_verified_source("").is_err());
    assert!(VerifiedSourceBinding::attest_verified_source("0123abcd").is_err());
    assert!(VerifiedSourceBinding::attest_verified_source("a".repeat(63)).is_err());
    assert!(VerifiedSourceBinding::attest_verified_source("a".repeat(65)).is_err());
    assert!(VerifiedSourceBinding::attest_verified_source("g".repeat(64)).is_err());

    // Valid uppercase 64-char hex BLAKE3 digest is accepted and lowercased.
    let upper = blake3::hash(b"capability-token-test.oven")
        .to_hex()
        .to_string()
        .to_ascii_uppercase();
    let tok = VerifiedSourceBinding::attest_verified_source(&upper).expect("valid digest");
    assert_eq!(tok.source_digest_blake3(), upper.to_ascii_lowercase());

    // CheckLimits must reject legacy `allow_unbound_v1_reduction` field during deserialization.
    let legacy_limits_json = r#"{
        "max_hops": 1024,
        "max_expr_depth": 128,
        "max_expr_nodes": 16384,
        "max_rat_bits": 4096,
        "max_lrat_clauses": 65536,
        "allow_unbound_v1_reduction": true
    }"#;
    assert!(
        serde_json::from_str::<CheckLimits>(legacy_limits_json).is_err(),
        "CheckLimits must not accept removed allow_unbound_v1_reduction field"
    );

    // Unbound V1 Reduction is unconditionally rejected via `check_certificate` and `check_certificate_json_with_limits`.
    let cert = make_valid_base_cert();
    let res = check_certificate(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert!(matches!(
        res.reject_reason,
        Some(RejectReason::UnboundV1Reduction { .. })
    ));
    let json = serde_json::to_string(&cert).unwrap();
    let res_json = check_certificate_json_with_limits(&json, &CheckLimits::default());
    assert!(!res_json.accepted);
    assert!(matches!(
        res_json.reject_reason,
        Some(RejectReason::UnboundV1Reduction { .. })
    ));
}
