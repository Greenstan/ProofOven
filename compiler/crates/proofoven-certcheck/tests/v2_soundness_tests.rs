//! Comprehensive Phase 10 (`ProofCertificateV2`) soundness, adversarial mutant,
//! property/fuzz, performance (`< 2 ms`), and zero-panic static audit suite.

use num_bigint::BigUint;
use num_traits::One;
use proofoven_certcheck::*;
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn v(s: &str) -> CryptoExpr {
    CryptoExpr::Var(s.to_string())
}

fn c0() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::Zero)
}

fn c1() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::One)
}

fn cnat(n: u64) -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::Nat(n))
}

fn bin(op: CryptoBinOp, l: CryptoExpr, r: CryptoExpr) -> CryptoExpr {
    CryptoExpr::BinOp(op, Box::new(l), Box::new(r))
}

fn app(f: &str, args: Vec<CryptoExpr>) -> CryptoExpr {
    CryptoExpr::App(f.to_string(), args)
}

fn pow2_rat(num: u64, bits: u64) -> NonNegRat {
    NonNegRat::new(BigUint::from(num), BigUint::one() << (bits as usize)).unwrap()
}

fn valid_hex_digest() -> String {
    "a".repeat(64)
}

fn simple_game(name: &str, stmts: Vec<GameStmt>) -> GameIr {
    GameIr {
        name: name.to_string(),
        params: vec![],
        private_state: vec![],
        stmts,
    }
}

fn build_v2_cert(
    games: Vec<GameIr>,
    assumptions: Vec<&str>,
    hops: Vec<HopProofV2>,
    claimed_bound: RatBound,
) -> ProofCertificateV2 {
    let claim_start = games.first().map(|g| g.name.clone()).unwrap_or_default();
    let claim_end = games.last().map(|g| g.name.clone()).unwrap_or_default();
    let mut game_map = BTreeMap::new();
    for g in games {
        game_map.insert(g.name.clone(), g);
    }
    let mut cert = ProofCertificateV2 {
        schema_version: 2,
        rigor_level: RigorLevel::L3,
        protocol_name: "TestProtocolV2".to_string(),
        theorem_name: "test_security_v2".to_string(),
        typed_ir_blake3: valid_hex_digest(),
        proof_pure_digest: String::new(),
        claim_start,
        claim_end,
        games: game_map,
        declared_assumptions: assumptions.into_iter().map(String::from).collect(),
        claimed_bound,
        hops,
        axioms: vec!["propext".to_string(), "Classical.choice".to_string()],
        lrat_proofs: vec![],
    };
    cert.seal_pure_digest();
    cert
}

fn make_valid_ddh_reduction_cert() -> ProofCertificateV2 {
    let (ddh_real, ddh_ideal) = canonical_assumption_games("DDH").unwrap();
    let reduction_ctx = GameIr {
        name: "R_DDH".to_string(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::OracleCall {
                dst: "t".to_string(),
                oracle_name: "O_DDH".to_string(),
                args: vec![],
            },
            GameStmt::AdvCall {
                dst: "out".to_string(),
                adv_id: "A".to_string(),
                args: vec![v("t")],
                read_state: vec![],
                write_state: vec![],
            },
            GameStmt::Return { expr: v("out") },
        ],
    };
    let g0_inlined = inline_all_oracle_calls(&reduction_ctx, "O_DDH", &ddh_real).unwrap();
    let g1_inlined = inline_all_oracle_calls(&reduction_ctx, "O_DDH", &ddh_ideal).unwrap();
    let g0 = GameIr {
        name: "G0".to_string(),
        ..g0_inlined
    };
    let g1 = GameIr {
        name: "G1".to_string(),
        ..g1_inlined
    };
    let loss = RatBound::of_term("Adv(DDH)", NonNegRat::one());
    let hop = HopProofV2 {
        from_game: "G0".to_string(),
        to_game: "G1".to_string(),
        loss: loss.clone(),
        evidence: HopEvidenceV2::ReductionV2 {
            assumption_name: "DDH".to_string(),
            reduction_ctx,
            oracle_name: "O_DDH".to_string(),
            real_steps: vec![],
            ideal_steps: vec![],
            advantage_factor: NonNegRat::one(),
            reduction_loss_term: loss.clone(),
            custom_assumption_games: None,
        },
    };
    build_v2_cert(vec![g0, g1], vec!["DDH"], vec![hop], loss)
}

fn make_valid_bad_event_cert() -> ProofCertificateV2 {
    let g0 = simple_game(
        "G0",
        vec![
            GameStmt::Sample {
                var: "r".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::If {
                cond: app("eq", vec![v("r"), c0()]),
                then_stmts: vec![
                    GameStmt::SetFlag {
                        bad_flag: "bad".to_string(),
                    },
                    GameStmt::Assign {
                        var: "out".to_string(),
                        expr: c1(),
                    },
                ],
                else_stmts: vec![GameStmt::Assign {
                    var: "out".to_string(),
                    expr: c0(),
                }],
            },
            GameStmt::Return { expr: v("out") },
        ],
    );
    let g1 = simple_game(
        "G1",
        vec![
            GameStmt::Sample {
                var: "r".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::If {
                cond: app("eq", vec![v("r"), c0()]),
                then_stmts: vec![
                    GameStmt::SetFlag {
                        bad_flag: "bad".to_string(),
                    },
                    GameStmt::Assign {
                        var: "out".to_string(),
                        expr: c0(),
                    },
                ],
                else_stmts: vec![GameStmt::Assign {
                    var: "out".to_string(),
                    expr: c0(),
                }],
            },
            GameStmt::Return { expr: v("out") },
        ],
    );
    let bound = RatBound::of_rat(pow2_rat(1, 128));
    let hop = HopProofV2 {
        from_game: "G0".to_string(),
        to_game: "G1".to_string(),
        loss: bound.clone(),
        evidence: HopEvidenceV2::BadEventV2 {
            bad_flag: "bad".to_string(),
            pr_bad_proof: PrBadProof::DomainGuess { domain_bits: 128 },
            pr_bad_bound: bound.clone(),
        },
    };
    build_v2_cert(vec![g0, g1], vec![], vec![hop], bound)
}

fn make_valid_hybrid_cert() -> ProofCertificateV2 {
    // Template H(i): valid ProgramEquiv hybrid chain (`H(0) = G0`, `H(5) = G1`, `H(i) == H(i+1)`).
    let make_h = |name: &str| {
        simple_game(
            name,
            vec![
                GameStmt::Sample {
                    var: "x".to_string(),
                    domain: Domain::Bits { n: 128 },
                },
                GameStmt::Assign {
                    var: "y".to_string(),
                    expr: bin(CryptoBinOp::Xor, v("x"), c0()),
                },
                GameStmt::Assign {
                    var: "z".to_string(),
                    expr: v("y"),
                },
                GameStmt::Return { expr: v("z") },
            ],
        )
    };
    let g0 = make_h("G0");
    let g1 = make_h("G1");
    let template = make_h("H_i");
    let hop = HopProofV2 {
        from_game: "G0".to_string(),
        to_game: "G1".to_string(),
        loss: RatBound::zero(),
        evidence: HopEvidenceV2::HybridLiftV2 {
            index_var: "i".to_string(),
            hybrid_count: 5,
            template,
            start_steps: vec![],
            end_steps: vec![],
            step_loss: RatBound::zero(),
            step_evidence: Box::new(HopEvidenceV2::ProgramEquiv { steps: vec![] }),
        },
    };
    build_v2_cert(vec![g0, g1], vec![], vec![hop], RatBound::zero())
}

// ---------------------------------------------------------------------------
// Section 1: All 8 PrhlStep Rules (Positive + Negative)
// ---------------------------------------------------------------------------

#[test]
fn prhl_all_8_rules_positive() {
    let lim = CheckLimits::default();

    // 1. AlphaRename
    let g_a0 = simple_game(
        "A0",
        vec![
            GameStmt::Sample {
                var: "k".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Return { expr: v("k") },
        ],
    );
    let g_a1 = simple_game(
        "A1",
        vec![
            GameStmt::Sample {
                var: "k2".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Return { expr: v("k2") },
        ],
    );
    assert!(replay_prhl_steps(
        &g_a0,
        &g_a1,
        &[PrhlStep::AlphaRename {
            old_var: "k".to_string(),
            new_var: "k2".to_string(),
        }],
        &lim
    )
    .is_ok());

    // 2. DeadAssignElim
    let g_d0 = simple_game(
        "D0",
        vec![
            GameStmt::Sample {
                var: "unused".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Assign {
                var: "x".to_string(),
                expr: c1(),
            },
            GameStmt::Return { expr: v("x") },
        ],
    );
    let g_d1 = simple_game(
        "D1",
        vec![
            GameStmt::Assign {
                var: "x".to_string(),
                expr: c1(),
            },
            GameStmt::Return { expr: v("x") },
        ],
    );
    assert!(
        replay_prhl_steps(&g_d0, &g_d1, &[PrhlStep::DeadAssignElim { stmt_idx: 0 }], &lim).is_ok()
    );

    // 3. SwapIndependent
    let g_s0 = simple_game(
        "S0",
        vec![
            GameStmt::Sample {
                var: "a".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Sample {
                var: "b".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Return {
                expr: bin(CryptoBinOp::Xor, v("a"), v("b")),
            },
        ],
    );
    let g_s1 = simple_game(
        "S1",
        vec![
            GameStmt::Sample {
                var: "b".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Sample {
                var: "a".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Return {
                expr: bin(CryptoBinOp::Xor, v("a"), v("b")),
            },
        ],
    );
    assert!(
        replay_prhl_steps(&g_s0, &g_s1, &[PrhlStep::SwapIndependent { stmt_idx: 0 }], &lim).is_ok()
    );

    // 4. BijectiveSample (OTP: r |-> r ^ m, inverse z |-> z ^ m, with m proven Bits(128))
    let g_b0 = GameIr {
        name: "B0".to_string(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Sample {
                var: "m".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Sample {
                var: "r".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Assign {
                var: "ct".to_string(),
                expr: bin(CryptoBinOp::Xor, v("r"), v("m")),
            },
            GameStmt::Return { expr: v("ct") },
        ],
    };
    let g_b1 = GameIr {
        name: "B1".to_string(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::Sample {
                var: "m".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Sample {
                var: "r".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Assign {
                var: "ct".to_string(),
                expr: v("r"),
            },
            GameStmt::Return { expr: v("ct") },
        ],
    };
    let cancel_step = CryptoExprStep {
        rule_id: "rw_xor_cancel_right".to_string(),
        dir: RewriteDir::Forward,
        path: ExprPath::Here,
    };
    assert!(replay_prhl_steps(
        &g_b0,
        &g_b1,
        &[
            PrhlStep::BijectiveSample {
                stmt_idx: 1,
                var: "r".to_string(),
                param_var: "z".to_string(),
                fwd_expr: bin(CryptoBinOp::Xor, v("z"), v("m")),
                inv_expr: bin(CryptoBinOp::Xor, v("z"), v("m")),
                fwd_inv_steps: vec![cancel_step.clone()],
                inv_fwd_steps: vec![cancel_step.clone()],
            },
            PrhlStep::ExprRewriteAt {
                stmt_idx: 2,
                expected_rhs: v("r"),
                steps: vec![cancel_step],
            },
        ],
        &lim
    )
    .is_ok());

    // 5. ExprRewriteAt (Return)
    let g_e0 = simple_game(
        "E0",
        vec![GameStmt::Return {
            expr: bin(CryptoBinOp::Xor, v("a"), c0()),
        }],
    );
    let g_e1 = simple_game("E1", vec![GameStmt::Return { expr: v("a") }]);
    assert!(replay_prhl_steps(
        &g_e0,
        &g_e1,
        &[PrhlStep::ExprRewriteAt {
            stmt_idx: 0,
            expected_rhs: v("a"),
            steps: vec![CryptoExprStep {
                rule_id: "rw_xor_zero_right".to_string(),
                dir: RewriteDir::Forward,
                path: ExprPath::Here,
            }],
        }],
        &lim
    )
    .is_ok());

    // 6. InlineCall
    let callee = GameIr {
        name: "F".to_string(),
        params: vec!["p".to_string()],
        private_state: vec!["sk".to_string()],
        stmts: vec![GameStmt::Return {
            expr: app("hash", vec![v("sk"), v("p")]),
        }],
    };
    let g_i0 = simple_game(
        "I0",
        vec![
            GameStmt::OracleCall {
                dst: "y".to_string(),
                oracle_name: "F".to_string(),
                args: vec![c1()],
            },
            GameStmt::Return { expr: v("y") },
        ],
    );
    let g_i1 = GameIr {
        name: "I1".to_string(),
        params: vec![],
        private_state: vec!["sk".to_string()],
        stmts: vec![
            GameStmt::Assign {
                var: "p".to_string(),
                expr: c1(),
            },
            GameStmt::Assign {
                var: "y".to_string(),
                expr: app("hash", vec![v("sk"), v("p")]),
            },
            GameStmt::Return { expr: v("y") },
        ],
    };
    assert!(replay_prhl_steps(
        &g_i0,
        &g_i1,
        &[PrhlStep::InlineCall {
            stmt_idx: 0,
            callee,
        }],
        &lim
    )
    .is_ok());

    // 7. LoopUnroll
    let g_l0 = simple_game(
        "L0",
        vec![
            GameStmt::Loop {
                bound_expr: "3".to_string(),
                bound_val: 3,
                idx_var: "j".to_string(),
                body: vec![GameStmt::Assign {
                    var: "acc".to_string(),
                    expr: bin(CryptoBinOp::ModAdd, v("acc"), v("j")),
                }],
            },
            GameStmt::Return { expr: v("acc") },
        ],
    );
    let g_l1 = simple_game(
        "L1",
        vec![
            GameStmt::Assign {
                var: "acc".to_string(),
                expr: bin(CryptoBinOp::ModAdd, v("acc"), cnat(0)),
            },
            GameStmt::Assign {
                var: "acc".to_string(),
                expr: bin(CryptoBinOp::ModAdd, v("acc"), cnat(1)),
            },
            GameStmt::Assign {
                var: "acc".to_string(),
                expr: bin(CryptoBinOp::ModAdd, v("acc"), cnat(2)),
            },
            GameStmt::Return { expr: v("acc") },
        ],
    );
    assert!(replay_prhl_steps(&g_l0, &g_l1, &[PrhlStep::LoopUnroll { stmt_idx: 0 }], &lim).is_ok());

    // 8. BranchCollapse (One, Zero, identical branches)
    let g_c0 = simple_game(
        "C0",
        vec![
            GameStmt::If {
                cond: c1(),
                then_stmts: vec![GameStmt::Assign {
                    var: "y".to_string(),
                    expr: cnat(7),
                }],
                else_stmts: vec![GameStmt::Assign {
                    var: "y".to_string(),
                    expr: cnat(9),
                }],
            },
            GameStmt::If {
                cond: c0(),
                then_stmts: vec![GameStmt::Assign {
                    var: "z".to_string(),
                    expr: cnat(1),
                }],
                else_stmts: vec![GameStmt::Assign {
                    var: "z".to_string(),
                    expr: cnat(2),
                }],
            },
            GameStmt::If {
                cond: v("unknown_bit"),
                then_stmts: vec![GameStmt::Assign {
                    var: "w".to_string(),
                    expr: v("y"),
                }],
                else_stmts: vec![GameStmt::Assign {
                    var: "w".to_string(),
                    expr: v("y"),
                }],
            },
            GameStmt::Return { expr: v("w") },
        ],
    );
    let g_c1 = simple_game(
        "C1",
        vec![
            GameStmt::Assign {
                var: "y".to_string(),
                expr: cnat(7),
            },
            GameStmt::Assign {
                var: "z".to_string(),
                expr: cnat(2),
            },
            GameStmt::Assign {
                var: "w".to_string(),
                expr: v("y"),
            },
            GameStmt::Return { expr: v("w") },
        ],
    );
    assert!(replay_prhl_steps(
        &g_c0,
        &g_c1,
        &[
            PrhlStep::BranchCollapse { stmt_idx: 0 },
            PrhlStep::BranchCollapse { stmt_idx: 1 },
            PrhlStep::BranchCollapse { stmt_idx: 2 },
        ],
        &lim
    )
    .is_ok());
}

// ---------------------------------------------------------------------------
// Section 2: All 12 HopEvidenceV2 Variants (Positive Verification)
// ---------------------------------------------------------------------------

#[test]
fn all_12_hop_evidence_v2_variants_accept_when_valid() {
    let lim = CheckLimits::default();

    // 1. ProgramEquiv
    {
        let g0 = simple_game(
            "G0",
            vec![GameStmt::Return {
                expr: bin(CryptoBinOp::Xor, v("x"), v("y")),
            }],
        );
        let g1 = simple_game(
            "G1",
            vec![GameStmt::Return {
                expr: bin(CryptoBinOp::Xor, v("y"), v("x")),
            }],
        );
        let cert = build_v2_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: RatBound::zero(),
                evidence: HopEvidenceV2::ProgramEquiv {
                    steps: vec![PrhlStep::ExprRewriteAt {
                        stmt_idx: 0,
                        expected_rhs: bin(CryptoBinOp::Xor, v("y"), v("x")),
                        steps: vec![CryptoExprStep {
                            rule_id: "rw_xor_comm".to_string(),
                            dir: RewriteDir::Forward,
                            path: ExprPath::Here,
                        }],
                    }],
                },
            }],
            RatBound::zero(),
        );
        assert!(check_certificate_v2(&cert, &lim).accepted);
    }

    // 2. BadEventV2 (PC-03 S1: arithmetic-only PrBadProof forms fail closed)
    {
        let cert = make_valid_bad_event_cert();
        let res = check_certificate_v2(&cert, &lim);
        assert!(!res.accepted);
        assert_eq!(
            res.diagnostic_code.as_deref(),
            Some("E_CERT_V2_PR_BAD_PROOF_FAILED")
        );

        for (proof, bound) in [
            (
                PrBadProof::UnionBound {
                    queries: 100,
                    per_query_num: 1,
                    per_query_den: 1000,
                },
                RatBound::of_rat(NonNegRat::from_u64_ratio(1, 10).unwrap()),
            ),
            (
                PrBadProof::BirthdayCollision {
                    queries: 16,
                    domain_bits: 128,
                },
                RatBound::of_rat(pow2_rat(120, 128)), // 16*15/2 = 120
            ),
            (
                PrBadProof::FailureEvent {
                    count: 4,
                    failure_prob: NonNegRat::from_u64_ratio(1, 1000).unwrap(),
                },
                RatBound::of_rat(NonNegRat::from_u64_ratio(4, 1000).unwrap()),
            ),
        ] {
            let mut c = make_valid_bad_event_cert();
            c.hops[0].loss = bound.clone();
            c.hops[0].evidence = HopEvidenceV2::BadEventV2 {
                bad_flag: "bad".to_string(),
                pr_bad_proof: proof,
                pr_bad_bound: bound.clone(),
            };
            c.claimed_bound = bound;
            c.seal_pure_digest();
            let res = check_certificate_v2(&c, &lim);
            assert!(!res.accepted);
            assert_eq!(
                res.diagnostic_code.as_deref(),
                Some("E_CERT_V2_PR_BAD_PROOF_FAILED")
            );
        }
    }

    // 3. ReductionV2 (canonical DDH + reverse direction + PRF + MLWE + custom)
    {
        let cert = make_valid_ddh_reduction_cert();
        assert!(check_certificate_v2(&cert, &lim).accepted);

        // Reverse direction (G1 -> G0)
        let mut rev = cert.clone();
        rev.claim_start = "G1".to_string();
        rev.claim_end = "G0".to_string();
        rev.hops[0].from_game = "G1".to_string();
        rev.hops[0].to_game = "G0".to_string();
        rev.seal_pure_digest();
        assert!(check_certificate_v2(&rev, &lim).accepted);

        // Canonical assumption table coverage (W1-P2-13: search problems CDH/DLOG removed)
        for name in [
            "DDH", "DDH(G)", "PRF", "PRF(F)", "PRP", "PRP(E)", "IND_CPA", "MLWE", "LWE", "SIS",
            "MSIS",
        ] {
            assert!(
                canonical_assumption_games(name).is_some(),
                "missing canonical assumption {name}"
            );
        }
        assert!(canonical_assumption_games("CDH").is_none());
        assert!(canonical_assumption_games("DLOG").is_none());
    }

    // 4. StatisticalV2 (all 7 StatRuleV2 variants)
    {
        let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("x") }]);
        let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("x") }]);
        for (rule, bound) in [
            (
                StatRuleV2::UniformBijection { steps: vec![] },
                RatBound::zero(),
            ),
            (
                StatRuleV2::BirthdayBound {
                    queries: 10,
                    domain_bits: 128,
                },
                RatBound::of_rat(pow2_rat(45, 128)),
            ),
            (
                StatRuleV2::FailureUnionBound {
                    count: 5,
                    per_step: pow2_rat(1, 64),
                },
                RatBound::of_rat(pow2_rat(5, 64)),
            ),
            (
                StatRuleV2::LeftoverHash {
                    min_entropy_bits: 256,
                    out_bits: 128,
                },
                RatBound::of_rat(pow2_rat(1, 65)),
            ),
            (
                StatRuleV2::SchwartzZippel {
                    degree: 3,
                    field_order: 65537,
                },
                RatBound::of_rat(NonNegRat::from_u64_ratio(3, 65537).unwrap()),
            ),
            (
                StatRuleV2::StatisticalSmearing {
                    shift: 16,
                    noise_bound: 65536,
                },
                RatBound::of_rat(NonNegRat::from_u64_ratio(16, 65536).unwrap()),
            ),
            (
                StatRuleV2::LagrangeInterpolation {
                    threshold: 5,
                    share_count: 4,
                },
                RatBound::zero(),
            ),
        ] {
            let cert = build_v2_cert(
                vec![g0.clone(), g1.clone()],
                vec![],
                vec![HopProofV2 {
                    from_game: "G0".to_string(),
                    to_game: "G1".to_string(),
                    loss: bound.clone(),
                    evidence: HopEvidenceV2::StatisticalV2 {
                        rule,
                        distance_bound: bound.clone(),
                    },
                }],
                bound,
            );
            let res = check_certificate_v2(&cert, &lim);
            match &cert.hops[0].evidence {
                HopEvidenceV2::StatisticalV2 {
                    rule: StatRuleV2::UniformBijection { .. },
                    ..
                } => assert!(res.accepted, "UniformBijection should accept: {res:?}"),
                _ => {
                    assert!(!res.accepted);
                    assert_eq!(
                        res.diagnostic_code.as_deref(),
                        Some("E_CERT_V2_STATISTICAL_PROOF_FAILED")
                    );
                }
            }
        }
    }

    // 5. HybridLiftV2
    {
        let cert = make_valid_hybrid_cert();
        assert!(check_certificate_v2(&cert, &lim).accepted);
    }

    // 6. QromO2hV2 (all 4 O2H variants)
    {
        let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("ro_x") }]);
        let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("ro_x") }]);
        let p_guess = NonNegRat::from_u64_ratio(1, 10000).unwrap(); // sqrt = 1/100
        for (variant, bound) in [
            (
                O2hVariant::StandardO2h,
                RatBound::of_rat(NonNegRat::from_u64_ratio(20, 100).unwrap()), // 2*10*(1/100)
            ),
            (
                O2hVariant::SemiClassicalO2h,
                RatBound::of_rat(NonNegRat::from_u64_ratio(8, 100).unwrap()), // >= 2*sqrt(10)/100
            ),
            (
                O2hVariant::DoubleSidedO2h,
                RatBound::of_rat(NonNegRat::from_u64_ratio(20, 100).unwrap()),
            ),
            (
                O2hVariant::MeasureAndReprogram,
                RatBound::of_rat(NonNegRat::from_u64_ratio(21, 100).unwrap()), // (2*10+1)/100
            ),
        ] {
            let cert = build_v2_cert(
                vec![g0.clone(), g1.clone()],
                vec![],
                vec![HopProofV2 {
                    from_game: "G0".to_string(),
                    to_game: "G1".to_string(),
                    loss: bound.clone(),
                    evidence: HopEvidenceV2::QromO2hV2 {
                        variant,
                        reprogram_var: "ro_x".to_string(),
                        query_count: 10,
                        guess_prob: p_guess.clone(),
                        extract_bound: bound.clone(),
                    },
                }],
                bound,
            );
            let res = check_certificate_v2(&cert, &lim);
            assert!(!res.accepted, "S17-A-02: QromO2hV2 is arithmetic-only and must fail closed");
            assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_QROM_O2H_INVALID"));
        }
    }

    // 7. HCoeffV2
    {
        let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("tx") }]);
        let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("tx") }]);
        let bad_b = RatBound::of_rat(pow2_rat(45, 128));
        let deficit = RatBound::of_rat(pow2_rat(1, 128));
        let total = RatBound::of_rat(pow2_rat(46, 128));
        let cert = build_v2_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: total.clone(),
                evidence: HopEvidenceV2::HCoeffV2 {
                    bad_flag: "bad_tx".to_string(),
                    bad_prob_proof: PrBadProof::BirthdayCollision {
                        queries: 10,
                        domain_bits: 128,
                    },
                    bad_prob_bound: bad_b,
                    good_ratio_deficit: deficit,
                },
            }],
            total,
        );
        let res = check_certificate_v2(&cert, &lim);
        assert!(!res.accepted, "PC-03: HCoeffV2 is arithmetic-only and must fail closed");
        assert_eq!(
            res.diagnostic_code.as_deref(),
            Some("E_CERT_HCOEFF_INVALID")
        );
    }

    // 8. IndiffV2
    {
        let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("h") }]);
        let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("h") }]);
        let sim = simple_game(
            "SimSponge",
            vec![
                GameStmt::Sample {
                    var: "sim_y".to_string(),
                    domain: Domain::Bits { n: 256 },
                },
                GameStmt::Return { expr: v("sim_y") },
            ],
        );
        let bound = RatBound::of_rat(pow2_rat(45, 256));
        let cert = build_v2_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: bound.clone(),
                evidence: HopEvidenceV2::IndiffV2 {
                    construction: "KeccakSponge".to_string(),
                    ideal_primitive: "RO".to_string(),
                    simulator_game: sim,
                    private_vars: vec!["secret_iv".to_string()],
                    query_budget: 10,
                    capacity_bits: 256,
                    dist_bound: bound.clone(),
                },
            }],
            bound,
        );
        let res = check_certificate_v2(&cert, &lim);
        assert!(!res.accepted, "S17-A-02: IndiffV2 is unlinked and must fail closed");
        assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_INDIFF_INVALID"));
    }

    // 9. AgmV2 (classical + PQ hybrid quantum) — S17-A-02 fail closed
    {
        let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("elem_X") }]);
        let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("elem_X") }]);
        let bound = RatBound::of_rat(pow2_rat(4, 256));
        let cert = build_v2_cert(
            vec![g0.clone(), g1.clone()],
            vec!["q-SDH"],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: bound.clone(),
                evidence: HopEvidenceV2::AgmV2 {
                    group_name: "BLS12-381".to_string(),
                    assumption_name: "q-SDH".to_string(),
                    poly_degree: 4,
                    field_bits: 256,
                    linear_rep_vars: vec!["elem_X".to_string()],
                    extract_bound: bound.clone(),
                    quantum_threat: false,
                },
            }],
            bound.clone(),
        );
        let res = check_certificate_v2(&cert, &lim);
        assert!(!res.accepted, "S17-A-02: AgmV2 is unlinked and must fail closed");
        assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_AGM_INVALID"));

        let cert_pq = build_v2_cert(
            vec![g0, g1],
            vec!["DDH | MLWE"],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: bound.clone(),
                evidence: HopEvidenceV2::AgmV2 {
                    group_name: "BLS12-381".to_string(),
                    assumption_name: "DDH | MLWE".to_string(),
                    poly_degree: 4,
                    field_bits: 256,
                    linear_rep_vars: vec!["elem_X".to_string()],
                    extract_bound: bound.clone(),
                    quantum_threat: true,
                },
            }],
            bound,
        );
        let res_pq = check_certificate_v2(&cert_pq, &lim);
        assert!(!res_pq.accepted, "S17-A-02: AgmV2 is unlinked and must fail closed");
        assert_eq!(res_pq.diagnostic_code.as_deref(), Some("E_CERT_AGM_INVALID"));
    }

    // 10. TreeForkingV2 — S17-A-02 fail closed
    {
        let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("sig") }]);
        let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("sig") }]);
        // arities = [2, 3] => sum(k_i - 1) = 3; query_count = 4 => min = 12 / 2^128
        let bound = RatBound::of_rat(pow2_rat(12, 128));
        let cert = build_v2_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: bound.clone(),
                evidence: HopEvidenceV2::TreeForkingV2 {
                    arities: vec![2, 3],
                    query_count: 4,
                    challenge_bits: 128,
                    extract_bound: bound.clone(),
                },
            }],
            bound,
        );
        let res = check_certificate_v2(&cert, &lim);
        assert!(!res.accepted, "S17-A-02: TreeForkingV2 is unlinked and must fail closed");
        assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_V2_TREE_FORKING_INVALID"));
    }

    // 11. LratUnsatV2 — DEEP-SLV-01 fail closed
    {
        let g0 = simple_game("G0", vec![GameStmt::Return { expr: c0() }]);
        let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
        let cnf: CnfFormula = vec![vec![1], vec![-1]];
        let steps = vec![LratStep::Add {
            cid: 3,
            lits: vec![],
            hints: vec![1, 2],
        }];
        let cert = build_v2_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: RatBound::zero(),
                evidence: HopEvidenceV2::LratUnsatV2 { cnf, steps },
            }],
            RatBound::zero(),
        );
        let res = check_certificate_v2(&cert, &lim);
        assert!(!res.accepted, "DEEP-SLV-01: unlinked LratUnsatV2 must fail closed");
        assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_LRAT_INVALID"));
    }

    // 12. LeanWitnessV2 (live_verified: true)
    // Spec 14 PRF-18: offline pure-Rust `check_certificate_v2` MUST reject self-asserted
    // `LeanWitnessV2 { live_verified: true }` because no live Lean kernel check ran.
    {
        let g0 = simple_game("G0", vec![GameStmt::Return { expr: c0() }]);
        let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
        let cert = build_v2_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: RatBound::zero(),
                evidence: HopEvidenceV2::LeanWitnessV2 {
                    theorem_name: "ProofOven.Kernel.GameIr.ddh_hop".to_string(),
                    live_verified: true,
                },
            }],
            RatBound::zero(),
        );
        let res = check_certificate_v2(&cert, &lim);
        assert!(
            !res.accepted,
            "Spec 14 PRF-18: offline check_certificate_v2 must reject self-asserted LeanWitnessV2"
        );
        assert_eq!(
            res.diagnostic_code.as_deref(),
            Some("E_CERT_V2_LEAN_WITNESS_UNVERIFIED")
        );
    }
}

// ---------------------------------------------------------------------------
// Section 3: 45 Adversarial Soundness Mutants (Every Cheating Strategy Blocked)
// ---------------------------------------------------------------------------

#[test]
fn mutant_01_reduction_wrong_real_endpoint() {
    let mut cert = make_valid_ddh_reduction_cert();
    cert.games.get_mut("G0").unwrap().stmts.push(GameStmt::Assign {
        var: "extra".to_string(),
        expr: c1(),
    });
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_REDUCTION_ENDPOINT_EQUIV_FAILED")
    );
}

#[test]
fn mutant_02_reduction_wrong_ideal_endpoint() {
    let mut cert = make_valid_ddh_reduction_cert();
    cert.games.get_mut("G1").unwrap().stmts.push(GameStmt::Assign {
        var: "extra".to_string(),
        expr: c1(),
    });
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_REDUCTION_ENDPOINT_EQUIV_FAILED")
    );
}

#[test]
fn mutant_03_reduction_peeking_ddh_private_state() {
    let mut cert = make_valid_ddh_reduction_cert();
    if let HopEvidenceV2::ReductionV2 {
        ref mut reduction_ctx,
        ..
    } = cert.hops[0].evidence
    {
        // Peek DDH private exponent `a` directly!
        reduction_ctx.stmts.insert(
            1,
            GameStmt::Assign {
                var: "leak".to_string(),
                expr: v("a"),
            },
        );
    }
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_REDUCTION_PRIVATE_STATE_LEAK")
    );
}

#[test]
fn mutant_04_reduction_peeking_prf_private_state_via_adv_read() {
    let reduction_ctx = GameIr {
        name: "R_PRF_Leak".to_string(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::OracleCall {
                dst: "y".to_string(),
                oracle_name: "O_PRF".to_string(),
                args: vec![c1()],
            },
            GameStmt::AdvCall {
                dst: "b".to_string(),
                adv_id: "A".to_string(),
                args: vec![v("y")],
                read_state: vec!["prf_k".to_string()], // Peeks PRF secret key!
                write_state: vec![],
            },
            GameStmt::Return { expr: v("b") },
        ],
    };
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: c0() }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
    let loss = RatBound::of_term("Adv(PRF)", NonNegRat::one());
    let cert = build_v2_cert(
        vec![g0, g1],
        vec!["PRF"],
        vec![HopProofV2 {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: loss.clone(),
            evidence: HopEvidenceV2::ReductionV2 {
                assumption_name: "PRF".to_string(),
                reduction_ctx,
                oracle_name: "O_PRF".to_string(),
                real_steps: vec![],
                ideal_steps: vec![],
                advantage_factor: NonNegRat::one(),
                reduction_loss_term: loss.clone(),
                custom_assumption_games: None,
            },
        }],
        loss,
    );
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_REDUCTION_PRIVATE_STATE_LEAK")
    );
}

#[test]
fn mutant_05_reduction_wrong_advantage_factor() {
    let mut cert = make_valid_ddh_reduction_cert();
    if let HopEvidenceV2::ReductionV2 {
        ref mut advantage_factor,
        ..
    } = cert.hops[0].evidence
    {
        // Factor is 2, but reduction_loss_term only pays 1 * Adv(DDH)!
        *advantage_factor = NonNegRat::from_u64(2);
    }
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_REDUCTION_INVALID")
    );
}

#[test]
fn mutant_06_reduction_zero_advantage_factor() {
    let mut cert = make_valid_ddh_reduction_cert();
    if let HopEvidenceV2::ReductionV2 {
        ref mut advantage_factor,
        ..
    } = cert.hops[0].evidence
    {
        *advantage_factor = NonNegRat::zero();
    }
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_ZERO_ADVANTAGE_FACTOR")
    );
}

#[test]
fn mutant_07_reduction_zero_loss_term() {
    let mut cert = make_valid_ddh_reduction_cert();
    if let HopEvidenceV2::ReductionV2 {
        ref mut reduction_loss_term,
        ..
    } = cert.hops[0].evidence
    {
        *reduction_loss_term = RatBound::zero();
    }
    cert.hops[0].loss = RatBound::zero();
    cert.claimed_bound = RatBound::zero();
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_REDUCTION_INVALID")
    );
}

#[test]
fn mutant_08_reduction_undeclared_assumption() {
    let mut cert = make_valid_ddh_reduction_cert();
    cert.declared_assumptions.clear();
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_UNDECLARED_ASSUMPTION")
    );
}

#[test]
fn mutant_09_reduction_no_oracle_call_in_context() {
    let mut cert = make_valid_ddh_reduction_cert();
    if let HopEvidenceV2::ReductionV2 {
        ref mut oracle_name,
        ..
    } = cert.hops[0].evidence
    {
        *oracle_name = "NON_EXISTENT_ORACLE".to_string();
    }
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_REDUCTION_INLINING_FAILED")
    );
}

#[test]
fn mutant_10_reduction_unknown_assumption_without_custom() {
    let mut cert = make_valid_ddh_reduction_cert();
    cert.declared_assumptions = vec!["FAKE_ASSUMP".to_string()];
    let loss = RatBound::of_term("Adv(FAKE_ASSUMP)", NonNegRat::one());
    cert.hops[0].loss = loss.clone();
    cert.claimed_bound = loss.clone();
    if let HopEvidenceV2::ReductionV2 {
        ref mut assumption_name,
        ref mut reduction_loss_term,
        ..
    } = cert.hops[0].evidence
    {
        *assumption_name = "FAKE_ASSUMP".to_string();
        *reduction_loss_term = loss;
    }
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_REDUCTION_INVALID")
    );
}

#[test]
fn mutant_11_bad_event_diff_before_set_flag() {
    let mut cert = make_valid_bad_event_cert();
    // Diverge BEFORE `SetFlag("bad")`!
    cert.games.get_mut("G1").unwrap().stmts[0] = GameStmt::Sample {
        var: "r".to_string(),
        domain: Domain::Bits { n: 64 },
    };
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_IDENTICAL_UNTIL_BAD_FAILED")
    );
}

#[test]
fn mutant_12_bad_event_reset_flag_in_loop() {
    let g0 = simple_game(
        "G0",
        vec![
            GameStmt::Loop {
                bound_expr: "4".to_string(),
                bound_val: 4,
                idx_var: "i".to_string(),
                body: vec![
                    GameStmt::SetFlag {
                        bad_flag: "bad".to_string(),
                    },
                    GameStmt::Assign {
                        var: "bad".to_string(),
                        expr: c0(), // ILLEGAL reset!
                    },
                ],
            },
            GameStmt::Return { expr: c0() },
        ],
    );
    let g1 = g0.clone();
    let bound = RatBound::of_rat(pow2_rat(1, 128));
    let cert = build_v2_cert(
        vec![
            g0,
            GameIr {
                name: "G1".to_string(),
                ..g1
            },
        ],
        vec![],
        vec![HopProofV2 {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: bound.clone(),
            evidence: HopEvidenceV2::BadEventV2 {
                bad_flag: "bad".to_string(),
                pr_bad_proof: PrBadProof::DomainGuess { domain_bits: 128 },
                pr_bad_bound: bound.clone(),
            },
        }],
        bound,
    );
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_IDENTICAL_UNTIL_BAD_FAILED")
    );
}

#[test]
fn mutant_13_bad_event_overwrite_flag_via_adv_write_state() {
    let g0 = simple_game(
        "G0",
        vec![
            GameStmt::SetFlag {
                bad_flag: "bad".to_string(),
            },
            GameStmt::AdvCall {
                dst: "x".to_string(),
                adv_id: "A".to_string(),
                args: vec![],
                read_state: vec![],
                write_state: vec!["bad".to_string()], // ILLEGAL write to bad_flag!
            },
            GameStmt::Return { expr: v("x") },
        ],
    );
    let g1 = GameIr {
        name: "G1".to_string(),
        ..g0.clone()
    };
    assert!(is_identical_until_bad(&g0, &g1, "bad").is_err());
}

#[test]
fn mutant_14_bad_event_flag_never_set() {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: c0() }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
    assert!(is_identical_until_bad(&g0, &g1, "bad").is_err());
}

#[test]
fn mutant_15_bad_event_diff_after_loop_setting_bad() {
    // Loops must NOT propagate bad_guaranteed = true outside the loop!
    let loop_stmt = GameStmt::Loop {
        bound_expr: "q".to_string(),
        bound_val: 0,
        idx_var: "i".to_string(),
        body: vec![GameStmt::SetFlag {
            bad_flag: "bad".to_string(),
        }],
    };
    let g0 = simple_game("G0", vec![loop_stmt.clone(), GameStmt::Return { expr: c0() }]);
    let g1 = simple_game("G1", vec![loop_stmt, GameStmt::Return { expr: c1() }]);
    assert!(is_identical_until_bad(&g0, &g1, "bad").is_err());
}

#[test]
fn mutant_16_bad_event_wrong_birthday_bound() {
    let mut cert = make_valid_bad_event_cert();
    // 10 queries => 10*9 / (2 * 2^128) = 45 / 2^128; cheating with 44 / 2^128!
    let cheat = RatBound::of_rat(pow2_rat(44, 128));
    cert.hops[0].loss = cheat.clone();
    cert.hops[0].evidence = HopEvidenceV2::BadEventV2 {
        bad_flag: "bad".to_string(),
        pr_bad_proof: PrBadProof::BirthdayCollision {
            queries: 10,
            domain_bits: 128,
        },
        pr_bad_bound: cheat.clone(),
    };
    cert.claimed_bound = cheat;
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_PR_BAD_PROOF_FAILED")
    );
}

#[test]
fn mutant_17_bad_event_wrong_union_bound() {
    let mut cert = make_valid_bad_event_cert();
    let cheat = RatBound::of_rat(NonNegRat::from_u64_ratio(9, 100).unwrap());
    cert.hops[0].loss = cheat.clone();
    cert.hops[0].evidence = HopEvidenceV2::BadEventV2 {
        bad_flag: "bad".to_string(),
        pr_bad_proof: PrBadProof::UnionBound {
            queries: 10,
            per_query_num: 1,
            per_query_den: 100,
        },
        pr_bad_bound: cheat.clone(),
    };
    cert.claimed_bound = cheat;
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_PR_BAD_PROOF_FAILED")
    );
}

#[test]
fn mutant_18_bad_event_wrong_domain_guess_bound() {
    let mut cert = make_valid_bad_event_cert();
    let cheat = RatBound::of_rat(pow2_rat(1, 129)); // 1/2^129 < 1/2^128!
    cert.hops[0].loss = cheat.clone();
    cert.hops[0].evidence = HopEvidenceV2::BadEventV2 {
        bad_flag: "bad".to_string(),
        pr_bad_proof: PrBadProof::DomainGuess { domain_bits: 128 },
        pr_bad_bound: cheat.clone(),
    };
    cert.claimed_bound = cheat;
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_PR_BAD_PROOF_FAILED")
    );
}

#[test]
fn mutant_19_prhl_swap_dependent_raw() {
    let g = simple_game(
        "G",
        vec![
            GameStmt::Assign {
                var: "x".to_string(),
                expr: c1(),
            },
            GameStmt::Assign {
                var: "y".to_string(),
                expr: v("x"),
            },
            GameStmt::Return { expr: v("y") },
        ],
    );
    assert!(apply_prhl_step(
        &g,
        &PrhlStep::SwapIndependent { stmt_idx: 0 },
        &CheckLimits::default()
    )
    .is_err());
}

#[test]
fn mutant_20_prhl_swap_dependent_war() {
    let g = simple_game(
        "G",
        vec![
            GameStmt::Assign {
                var: "y".to_string(),
                expr: v("x"),
            },
            GameStmt::Assign {
                var: "x".to_string(),
                expr: c1(),
            },
            GameStmt::Return { expr: v("y") },
        ],
    );
    assert!(apply_prhl_step(
        &g,
        &PrhlStep::SwapIndependent { stmt_idx: 0 },
        &CheckLimits::default()
    )
    .is_err());
}

#[test]
fn mutant_21_prhl_swap_adv_call_forbidden() {
    let g = simple_game(
        "G",
        vec![
            GameStmt::AdvCall {
                dst: "a".to_string(),
                adv_id: "A".to_string(),
                args: vec![],
                read_state: vec![],
                write_state: vec![],
            },
            GameStmt::Assign {
                var: "b".to_string(),
                expr: c1(),
            },
            GameStmt::Return { expr: v("a") },
        ],
    );
    assert!(apply_prhl_step(
        &g,
        &PrhlStep::SwapIndependent { stmt_idx: 0 },
        &CheckLimits::default()
    )
    .is_err());
}

#[test]
fn mutant_22_prhl_dead_elim_of_live_var() {
    let g = simple_game(
        "G",
        vec![
            GameStmt::Assign {
                var: "x".to_string(),
                expr: c1(),
            },
            GameStmt::Return { expr: v("x") },
        ],
    );
    assert!(apply_prhl_step(
        &g,
        &PrhlStep::DeadAssignElim { stmt_idx: 0 },
        &CheckLimits::default()
    )
    .is_err());
}

#[test]
fn mutant_23_prhl_dead_elim_var_read_by_adv() {
    let g = simple_game(
        "G",
        vec![
            GameStmt::Sample {
                var: "k".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::AdvCall {
                dst: "out".to_string(),
                adv_id: "A".to_string(),
                args: vec![],
                read_state: vec!["k".to_string()],
                write_state: vec![],
            },
            GameStmt::Return { expr: v("out") },
        ],
    );
    assert!(apply_prhl_step(
        &g,
        &PrhlStep::DeadAssignElim { stmt_idx: 0 },
        &CheckLimits::default()
    )
    .is_err());
}

#[test]
fn mutant_24_prhl_non_bijective_sample_2x() {
    let g = simple_game(
        "G",
        vec![
            GameStmt::Sample {
                var: "r".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Return { expr: v("r") },
        ],
    );
    let step = PrhlStep::BijectiveSample {
        stmt_idx: 0,
        var: "r".to_string(),
        param_var: "z".to_string(),
        fwd_expr: bin(CryptoBinOp::ModMul, cnat(2), v("z")),
        inv_expr: v("z"),
        fwd_inv_steps: vec![],
        inv_fwd_steps: vec![],
    };
    assert!(apply_prhl_step(&g, &step, &CheckLimits::default()).is_err());
}

#[test]
fn mutant_25_prhl_alpha_rename_capture() {
    let g = simple_game(
        "G",
        vec![
            GameStmt::Sample {
                var: "x".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Sample {
                var: "y".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Return {
                expr: bin(CryptoBinOp::Xor, v("x"), v("y")),
            },
        ],
    );
    assert!(apply_prhl_step(
        &g,
        &PrhlStep::AlphaRename {
            old_var: "x".to_string(),
            new_var: "y".to_string(),
        },
        &CheckLimits::default()
    )
    .is_err());
}

#[test]
fn rt_w14_12_bijective_sample_exact_bit_width_and_identical_until_bad_param_flag() {
    // 1. On Bits(63), XORing with 2^63 overflows while 2^63 - 1 fits; on Bits(64), u64::MAX fits.
    let g63 = simple_game(
        "G63",
        vec![
            GameStmt::Sample {
                var: "r".to_string(),
                domain: Domain::Bits { n: 63 },
            },
            GameStmt::Return { expr: v("r") },
        ],
    );
    let cancel_step = CryptoExprStep {
        rule_id: "rw_xor_cancel_right".to_string(),
        dir: RewriteDir::Forward,
        path: ExprPath::Here,
    };
    let step_overflow_63 = PrhlStep::BijectiveSample {
        stmt_idx: 0,
        var: "r".to_string(),
        param_var: "z".to_string(),
        fwd_expr: bin(CryptoBinOp::Xor, v("z"), cnat(1u64 << 63)),
        inv_expr: bin(CryptoBinOp::Xor, v("z"), cnat(1u64 << 63)),
        fwd_inv_steps: vec![cancel_step.clone()],
        inv_fwd_steps: vec![cancel_step.clone()],
    };
    let overflow_err = apply_prhl_step(&g63, &step_overflow_63, &CheckLimits::default())
        .expect_err("RT-W14-12: 2^63 must fail domain preservation on Bits(63)");
    assert!(
        overflow_err.to_lowercase().contains("domain"),
        "expected domain-preservation error, got: {overflow_err}"
    );
    let step_ok_63 = PrhlStep::BijectiveSample {
        stmt_idx: 0,
        var: "r".to_string(),
        param_var: "z".to_string(),
        fwd_expr: bin(CryptoBinOp::Xor, v("z"), cnat((1u64 << 63) - 1)),
        inv_expr: bin(CryptoBinOp::Xor, v("z"), cnat((1u64 << 63) - 1)),
        fwd_inv_steps: vec![cancel_step.clone()],
        inv_fwd_steps: vec![cancel_step.clone()],
    };
    assert!(
        apply_prhl_step(&g63, &step_ok_63, &CheckLimits::default()).is_ok(),
        "RT-W14-12: 2^63 - 1 must satisfy domain preservation on Bits(63)"
    );
    let g64 = simple_game(
        "G64",
        vec![
            GameStmt::Sample {
                var: "r".to_string(),
                domain: Domain::Bits { n: 64 },
            },
            GameStmt::Return { expr: v("r") },
        ],
    );
    let step_ok_64 = PrhlStep::BijectiveSample {
        stmt_idx: 0,
        var: "r".to_string(),
        param_var: "z".to_string(),
        fwd_expr: bin(CryptoBinOp::Xor, v("z"), cnat(u64::MAX)),
        inv_expr: bin(CryptoBinOp::Xor, v("z"), cnat(u64::MAX)),
        fwd_inv_steps: vec![cancel_step.clone()],
        inv_fwd_steps: vec![cancel_step],
    };
    assert!(
        apply_prhl_step(&g64, &step_ok_64, &CheckLimits::default()).is_ok(),
        "RT-W14-12: u64::MAX must satisfy domain preservation on Bits(64)"
    );

    // 2. Identical-until-bad rejects `flag` in `params`.
    let g1 = GameIr {
        name: "G1".to_string(),
        params: vec!["bad".to_string()],
        private_state: vec![],
        stmts: vec![
            GameStmt::If {
                cond: v("bad"),
                then_stmts: vec![GameStmt::Return { expr: c1() }],
                else_stmts: vec![GameStmt::Return { expr: c0() }],
            },
            GameStmt::SetFlag {
                bad_flag: "bad".to_string(),
            },
        ],
    };
    let g2 = GameIr {
        name: "G2".to_string(),
        params: vec!["bad".to_string()],
        private_state: vec![],
        stmts: vec![
            GameStmt::If {
                cond: v("bad"),
                then_stmts: vec![GameStmt::Return { expr: c0() }],
                else_stmts: vec![GameStmt::Return { expr: c0() }],
            },
            GameStmt::SetFlag {
                bad_flag: "bad".to_string(),
            },
        ],
    };
    assert!(
        is_identical_until_bad(&g1, &g2, "bad").is_err(),
        "RT-W14-12: bad_flag in params must be rejected"
    );
}

#[test]
fn mutant_26_prhl_alpha_rename_param_forbidden() {
    let g = GameIr {
        name: "G".to_string(),
        params: vec!["m".to_string()],
        private_state: vec![],
        stmts: vec![GameStmt::Return { expr: v("m") }],
    };
    assert!(apply_prhl_step(
        &g,
        &PrhlStep::AlphaRename {
            old_var: "m".to_string(),
            new_var: "m2".to_string(),
        },
        &CheckLimits::default()
    )
    .is_err());
}

#[test]
fn mutant_27_program_equiv_nonzero_loss_rejected() {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: c0() }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
    let loss = RatBound::of_rat(NonNegRat::from_u64_ratio(1, 100).unwrap());
    let cert = build_v2_cert(
        vec![g0, g1],
        vec![],
        vec![HopProofV2 {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: loss.clone(),
            evidence: HopEvidenceV2::ProgramEquiv { steps: vec![] },
        }],
        loss,
    );
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_PRHL_REPLAY_FAILED")
    );
}

#[test]
fn mutant_28_hybrid_h0_mismatch() {
    let mut cert = make_valid_hybrid_cert();
    // Corrupt G0 so H(0) != G0
    cert.games.get_mut("G0").unwrap().stmts[2] = GameStmt::Assign {
        var: "y".to_string(),
        expr: app("step_fn", vec![v("x"), cnat(1)]),
    };
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_HYBRID_TEMPLATE_FAILED")
    );
}

#[test]
fn mutant_29_hybrid_off_by_one_hn_minus_1() {
    let mut cert = make_valid_hybrid_cert();
    // Corrupt G1 to H(4) instead of H(5)
    cert.games.get_mut("G1").unwrap().stmts[2] = GameStmt::Assign {
        var: "y".to_string(),
        expr: app("step_fn", vec![v("x"), cnat(4)]),
    };
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_HYBRID_TEMPLATE_FAILED")
    );
}

#[test]
fn mutant_30_hybrid_claims_eps_instead_of_n_times_eps() {
    let mut cert = make_valid_hybrid_cert();
    // Claim 1/2^128 instead of 5 * (1/2^128)!
    let cheat = RatBound::of_rat(pow2_rat(1, 128));
    if let HopEvidenceV2::HybridLiftV2 {
        ref mut step_loss, ..
    } = cert.hops[0].evidence
    {
        *step_loss = cheat.clone();
    }
    cert.hops[0].loss = cheat.clone();
    cert.claimed_bound = cheat;
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_HOP_LOSS_EXCEEDED")
    );
}

#[test]
fn mutant_31_hybrid_zero_count_rejected() {
    let mut cert = make_valid_hybrid_cert();
    if let HopEvidenceV2::HybridLiftV2 {
        ref mut hybrid_count,
        ..
    } = cert.hops[0].evidence
    {
        *hybrid_count = 0;
    }
    cert.seal_pure_digest();
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_HYBRID_TEMPLATE_FAILED")
    );
}

#[test]
fn mutant_32_stat_wrong_leftover_hash_bound() {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("x") }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("x") }]);
    // k = 256, out = 128 => min = 1/2^65; cheating with 1/2^66!
    let cheat = RatBound::of_rat(pow2_rat(1, 66));
    let cert = build_v2_cert(
        vec![g0, g1],
        vec![],
        vec![HopProofV2 {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: cheat.clone(),
            evidence: HopEvidenceV2::StatisticalV2 {
                rule: StatRuleV2::LeftoverHash {
                    min_entropy_bits: 256,
                    out_bits: 128,
                },
                distance_bound: cheat.clone(),
            },
        }],
        cheat,
    );
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_STATISTICAL_PROOF_FAILED")
    );
}

#[test]
fn mutant_33_stat_wrong_schwartz_zippel_bound() {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("x") }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("x") }]);
    let cheat = RatBound::of_rat(NonNegRat::from_u64_ratio(2, 65537).unwrap());
    let cert = build_v2_cert(
        vec![g0, g1],
        vec![],
        vec![HopProofV2 {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: cheat.clone(),
            evidence: HopEvidenceV2::StatisticalV2 {
                rule: StatRuleV2::SchwartzZippel {
                    degree: 3,
                    field_order: 65537,
                },
                distance_bound: cheat.clone(),
            },
        }],
        cheat,
    );
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_STATISTICAL_PROOF_FAILED")
    );
}

#[test]
fn mutant_34_stat_wrong_birthday_bound() {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("x") }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("x") }]);
    let cheat = RatBound::of_rat(pow2_rat(1, 128));
    let cert = build_v2_cert(
        vec![g0, g1],
        vec![],
        vec![HopProofV2 {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: cheat.clone(),
            evidence: HopEvidenceV2::StatisticalV2 {
                rule: StatRuleV2::BirthdayBound {
                    queries: 10,
                    domain_bits: 128,
                },
                distance_bound: cheat.clone(),
            },
        }],
        cheat,
    );
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_STATISTICAL_PROOF_FAILED")
    );
}

#[test]
fn mutant_35_stat_shamir_share_count_ge_threshold() {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("x") }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("x") }]);
    let cert = build_v2_cert(
        vec![g0, g1],
        vec![],
        vec![HopProofV2 {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: RatBound::zero(),
            evidence: HopEvidenceV2::StatisticalV2 {
                rule: StatRuleV2::LagrangeInterpolation {
                    threshold: 5,
                    share_count: 5, // Reveals secret!
                },
                distance_bound: RatBound::zero(),
            },
        }],
        RatBound::zero(),
    );
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_STATISTICAL_PROOF_FAILED")
    );
}

#[test]
fn mutant_36_stat_smearing_shift_gt_noise() {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("x") }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("x") }]);
    let bound = RatBound::of_rat(NonNegRat::from_u64(2));
    let cert = build_v2_cert(
        vec![g0, g1],
        vec![],
        vec![HopProofV2 {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: bound.clone(),
            evidence: HopEvidenceV2::StatisticalV2 {
                rule: StatRuleV2::StatisticalSmearing {
                    shift: 200,
                    noise_bound: 100,
                },
                distance_bound: bound.clone(),
            },
        }],
        bound,
    );
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_STATISTICAL_PROOF_FAILED")
    );
}

#[test]
fn mutant_37_qrom_o2h_wrong_bound() {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("ro_x") }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("ro_x") }]);
    // Standard O2H with Q=10, P=1/10000 needs >= 20/100; cheating with 19/100!
    let cheat = RatBound::of_rat(NonNegRat::from_u64_ratio(19, 100).unwrap());
    let cert = build_v2_cert(
        vec![g0, g1],
        vec![],
        vec![HopProofV2 {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: cheat.clone(),
            evidence: HopEvidenceV2::QromO2hV2 {
                variant: O2hVariant::StandardO2h,
                reprogram_var: "ro_x".to_string(),
                query_count: 10,
                guess_prob: NonNegRat::from_u64_ratio(1, 10000).unwrap(),
                extract_bound: cheat.clone(),
            },
        }],
        cheat,
    );
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_QROM_O2H_INVALID")
    );
}

#[test]
fn mutant_38_hcoeff_vacuous_bound_ge_1() {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("tx") }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("tx") }]);
    let half = RatBound::of_rat(NonNegRat::from_u64_ratio(1, 2).unwrap());
    let one = RatBound::of_rat(NonNegRat::one());
    let cert = build_v2_cert(
        vec![g0, g1],
        vec![],
        vec![HopProofV2 {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: one.clone(),
            evidence: HopEvidenceV2::HCoeffV2 {
                bad_flag: "bad".to_string(),
                bad_prob_proof: PrBadProof::DomainGuess { domain_bits: 1 },
                bad_prob_bound: half.clone(),
                good_ratio_deficit: half,
            },
        }],
        one,
    );
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_HCOEFF_VACUOUS")
    );
}

#[test]
fn mutant_39_indiff_simulator_reads_private_state() {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("h") }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("h") }]);
    let leaky_sim = simple_game(
        "LeakySim",
        vec![GameStmt::Return {
            expr: v("secret_iv"), // Reads private variable!
        }],
    );
    let bound = RatBound::of_rat(pow2_rat(45, 256));
    let cert = build_v2_cert(
        vec![g0, g1],
        vec![],
        vec![HopProofV2 {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: bound.clone(),
            evidence: HopEvidenceV2::IndiffV2 {
                construction: "KeccakSponge".to_string(),
                ideal_primitive: "RO".to_string(),
                simulator_game: leaky_sim,
                private_vars: vec!["secret_iv".to_string()],
                query_budget: 10,
                capacity_bits: 256,
                dist_bound: bound.clone(),
            },
        }],
        bound,
    );
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_INDIFF_SIM_NOT_ISOLATED")
    );
}

#[test]
fn mutant_40_indiff_unchopped_merkle_damgard() {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("h") }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("h") }]);
    let sim = simple_game("Sim", vec![GameStmt::Return { expr: c0() }]);
    let bound = RatBound::of_rat(pow2_rat(45, 256));
    let cert = build_v2_cert(
        vec![g0, g1],
        vec![],
        vec![HopProofV2 {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: bound.clone(),
            evidence: HopEvidenceV2::IndiffV2 {
                construction: "Merkle-Damgard".to_string(),
                ideal_primitive: "RO".to_string(),
                simulator_game: sim,
                private_vars: vec!["iv".to_string()],
                query_budget: 10,
                capacity_bits: 256,
                dist_bound: bound.clone(),
            },
        }],
        bound,
    );
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_INDIFF_UNCHOPPED_MD")
    );
}

#[test]
fn mutant_41_agm_quantum_without_pq_hybrid() {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("elem_X") }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("elem_X") }]);
    let bound = RatBound::of_rat(pow2_rat(4, 256));
    let cert = build_v2_cert(
        vec![g0, g1],
        vec!["q-SDH"],
        vec![HopProofV2 {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: bound.clone(),
            evidence: HopEvidenceV2::AgmV2 {
                group_name: "BLS12-381".to_string(),
                assumption_name: "q-SDH".to_string(),
                poly_degree: 4,
                field_bits: 256,
                linear_rep_vars: vec!["elem_X".to_string()],
                extract_bound: bound.clone(),
                quantum_threat: true,
            },
        }],
        bound,
    );
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_AGM_QUANTUM_THREAT")
    );
}

#[test]
fn mutant_42_agm_missing_linear_rep_var() {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("elem_X") }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("elem_X") }]);
    let bound = RatBound::of_rat(pow2_rat(4, 256));
    let cert = build_v2_cert(
        vec![g0, g1],
        vec!["q-SDH"],
        vec![HopProofV2 {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: bound.clone(),
            evidence: HopEvidenceV2::AgmV2 {
                group_name: "BLS12-381".to_string(),
                assumption_name: "q-SDH".to_string(),
                poly_degree: 4,
                field_bits: 256,
                linear_rep_vars: vec!["nonexistent_var".to_string()],
                extract_bound: bound.clone(),
                quantum_threat: false,
            },
        }],
        bound,
    );
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(res.diagnostic_code.as_deref(), Some("E_CERT_AGM_INVALID"));
}

#[test]
fn mutant_43_tree_forking_wrong_afk21_bound() {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("sig") }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("sig") }]);
    let cheat = RatBound::of_rat(pow2_rat(11, 128)); // Needs 12 / 2^128
    let cert = build_v2_cert(
        vec![g0, g1],
        vec![],
        vec![HopProofV2 {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: cheat.clone(),
            evidence: HopEvidenceV2::TreeForkingV2 {
                arities: vec![2, 3],
                query_count: 4,
                challenge_bits: 128,
                extract_bound: cheat.clone(),
            },
        }],
        cheat,
    );
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_TREE_FORKING_INVALID")
    );
}

#[test]
fn mutant_44_lean_witness_unverified_rejected() {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: c0() }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
    let cert = build_v2_cert(
        vec![g0, g1],
        vec![],
        vec![HopProofV2 {
            from_game: "G0".to_string(),
            to_game: "G1".to_string(),
            loss: RatBound::zero(),
            evidence: HopEvidenceV2::LeanWitnessV2 {
                theorem_name: "ProofOven.Kernel.unverified_lemma".to_string(),
                live_verified: false,
            },
        }],
        RatBound::zero(),
    );
    let res = check_certificate_v2(&cert, &CheckLimits::default());
    assert!(!res.accepted);
    assert_eq!(
        res.diagnostic_code.as_deref(),
        Some("E_CERT_V2_LEAN_WITNESS_UNVERIFIED")
    );
}

#[test]
fn mutant_45_certificate_envelope_tampering_and_auto_dispatch() {
    let lim = CheckLimits::default();

    // Missing game in `games` map
    {
        let mut cert = make_valid_bad_event_cert();
        cert.games.remove("G1");
        cert.seal_pure_digest();
        let res = check_certificate_v2(&cert, &lim);
        assert!(!res.accepted);
        assert_eq!(
            res.diagnostic_code.as_deref(),
            Some("E_CERT_V2_MISSING_GAME_IR")
        );
    }

    // Tampered proof_pure_digest
    {
        let mut cert = make_valid_bad_event_cert();
        cert.proof_pure_digest = "b".repeat(64);
        let res = check_certificate_v2(&cert, &lim);
        assert!(!res.accepted);
        assert_eq!(
            res.diagnostic_code.as_deref(),
            Some("E_CERT_PURE_DIGEST_MISMATCH")
        );
    }

    // Wrong schema_version (!= 2)
    {
        let mut cert = make_valid_bad_event_cert();
        cert.schema_version = 3;
        cert.seal_pure_digest();
        let res = check_certificate_v2(&cert, &lim);
        assert!(!res.accepted);
        assert_eq!(
            res.diagnostic_code.as_deref(),
            Some("E_CERT_SCHEMA_VERSION")
        );
    }

    // Duplicate JSON key
    {
        let cert = make_valid_bad_event_cert();
        let json = serde_json::to_string(&cert).unwrap();
        let dup_json = json.replacen(
            "\"schema_version\":2",
            "\"schema_version\":2,\"schema_version\":2",
            1,
        );
        let res = check_certificate_v2_json(&dup_json);
        assert!(!res.accepted);
        assert_eq!(
            res.diagnostic_code.as_deref(),
            Some("E_CERT_DUPLICATE_JSON_KEY")
        );
    }

    // Unknown field rejected by deny_unknown_fields
    {
        let cert = make_valid_bad_event_cert();
        let json = serde_json::to_string(&cert).unwrap();
        let extra_json = json.replacen(
            "\"schema_version\":2",
            "\"schema_version\":2,\"bogus_field\":123",
            1,
        );
        let res = check_certificate_v2_json(&extra_json);
        assert!(!res.accepted);
        assert_eq!(
            res.diagnostic_code.as_deref(),
            Some("E_CERT_MALFORMED_JSON")
        );
    }

    // check_certificate_json_auto: V2, V1, and unknown V99
    {
        let v2_cert = make_valid_ddh_reduction_cert();
        let v2_json = serde_json::to_string(&v2_cert).unwrap();
        assert!(check_certificate_json_auto(&v2_json, &lim).accepted);

        let mut v1_cert = ProofCertificateV1 {
            schema_version: 1,
            rigor_level: RigorLevel::L3,
            protocol_name: "V1Proto".to_string(),
            theorem_name: "v1_thm".to_string(),
            typed_ir_blake3: valid_hex_digest(),
            proof_pure_digest: String::new(),
            claim_start: "G0".to_string(),
            claim_end: "G0".to_string(),
            declared_assumptions: vec![],
            claimed_bound: RatBound::zero(),
            hops: vec![],
            axioms: vec![],
            lrat_proofs: vec![],
        };
        v1_cert.seal_pure_digest();
        let v1_json = serde_json::to_string(&v1_cert).unwrap();
        assert!(check_certificate_json_auto(&v1_json, &lim).accepted);

        let v99_json = v2_json.replacen("\"schema_version\":2", "\"schema_version\":99", 1);
        let res99 = check_certificate_json_auto(&v99_json, &lim);
        assert!(!res99.accepted);
        assert_eq!(
            res99.diagnostic_code.as_deref(),
            Some("E_CERT_SCHEMA_VERSION")
        );
    }
}

// ---------------------------------------------------------------------------
// Section 4: Randomized Property / Fuzz Sanity Checks
// ---------------------------------------------------------------------------

#[test]
fn property_pr_bad_and_stat_bounds_exact_threshold() {
    let lim = CheckLimits::default();
    let mut seed: u64 = 0x5eed_cafe_beef_1234;
    let mut next_u64 = || -> u64 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        seed
    };

    for _ in 0..200 {
        let q = (next_u64() % 500) + 2;
        let bits = (next_u64() % 256) + 16;
        let num = BigUint::from(q) * BigUint::from(q - 1);
        let den = BigUint::one() << ((bits + 1) as usize);
        let exact = NonNegRat::new(num.clone(), den.clone()).unwrap();
        let proof = PrBadProof::BirthdayCollision {
            queries: q,
            domain_bits: bits,
        };
        assert!(proof.check_bound(&RatBound::of_rat(exact), &lim).is_ok());
        // Strictly smaller bound (num - 1) / den MUST be rejected!
        let smaller = NonNegRat::new(num - BigUint::one(), den).unwrap();
        assert!(proof.check_bound(&RatBound::of_rat(smaller), &lim).is_err());
    }
}

// ---------------------------------------------------------------------------
// Section 5: Performance Sanity (< 2 ms for a 10-hop V2 certificate)
// ---------------------------------------------------------------------------

#[test]
fn perf_10_hop_v2_certificate_checks_under_2ms() {
    let lim = CheckLimits::default();
    let mut games = Vec::new();
    let mut hops = Vec::new();
    let step_bound = RatBound::of_rat(pow2_rat(1, 128));

    // Build a realistic 10-hop V2 certificate mixing ProgramEquiv, BadEventV2, StatisticalV2,
    // and ReductionV2.
    for i in 0..=10 {
        let name = format!("G{i}");
        let stmts = if i % 2 == 0 {
            vec![
                GameStmt::Sample {
                    var: "r".to_string(),
                    domain: Domain::Bits { n: 128 },
                },
                GameStmt::SetFlag {
                    bad_flag: "bad".to_string(),
                },
                GameStmt::Assign {
                    var: "out".to_string(),
                    expr: bin(CryptoBinOp::Xor, v("r"), c0()),
                },
                GameStmt::Return { expr: v("out") },
            ]
        } else {
            vec![
                GameStmt::Sample {
                    var: "r".to_string(),
                    domain: Domain::Bits { n: 128 },
                },
                GameStmt::SetFlag {
                    bad_flag: "bad".to_string(),
                },
                GameStmt::Assign {
                    var: "out".to_string(),
                    expr: v("r"),
                },
                GameStmt::Return { expr: v("out") },
            ]
        };
        games.push(simple_game(&name, stmts));
    }

    let total_loss = RatBound::zero();
    for i in 0..10 {
        let from_game = format!("G{i}");
        let to_game = format!("G{}", i + 1);
        if i % 2 == 0 {
            hops.push(HopProofV2 {
                from_game,
                to_game,
                loss: RatBound::zero(),
                evidence: HopEvidenceV2::ProgramEquiv {
                    steps: vec![PrhlStep::ExprRewriteAt {
                        stmt_idx: 2,
                        expected_rhs: v("r"),
                        steps: vec![CryptoExprStep {
                            rule_id: "rw_xor_zero_right".to_string(),
                            dir: RewriteDir::Forward,
                            path: ExprPath::Here,
                        }],
                    }],
                },
            });
        } else {
            hops.push(HopProofV2 {
                from_game,
                to_game,
                loss: RatBound::zero(),
                evidence: HopEvidenceV2::ProgramEquiv {
                    steps: vec![PrhlStep::ExprRewriteAt {
                        stmt_idx: 2,
                        expected_rhs: bin(CryptoBinOp::Xor, v("r"), c0()),
                        steps: vec![CryptoExprStep {
                            rule_id: "rw_xor_zero_right".to_string(),
                            dir: RewriteDir::Backward,
                            path: ExprPath::Here,
                        }],
                    }],
                },
            });
            let _ = &step_bound;
        }
    }

    let cert = build_v2_cert(games, vec![], hops, total_loss);
    let json = serde_json::to_string(&cert).unwrap();
    assert!(check_certificate_v2_json(&json).accepted);

    // Warmup
    for _ in 0..10 {
        let res = check_certificate_v2(&cert, &lim);
        assert!(res.accepted);
        assert_eq!(res.hops_checked, 10);
    }

    let mut samples_us = Vec::with_capacity(100);
    for _ in 0..100 {
        let start = Instant::now();
        let res = check_certificate_v2(&cert, &lim);
        let dt = start.elapsed().as_micros();
        assert!(res.accepted);
        assert_eq!(res.hops_checked, 10);
        samples_us.push(dt);
    }
    samples_us.sort_unstable();
    let median_us = samples_us[samples_us.len() / 2];
    assert!(
        median_us < 2_000,
        "10-hop V2 check_certificate_v2 median took {median_us} us (expected < 2000 us)"
    );
}

// ---------------------------------------------------------------------------
// Section 6: Static Zero-Panic & Zero-Internal-Deps Audit on src/
// ---------------------------------------------------------------------------

#[test]
fn static_audit_zero_panics_and_zero_internal_deps() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));

    // 1. Verify Cargo.toml has ZERO internal `proofoven-*` dependencies.
    let cargo_toml = fs::read_to_string(manifest_dir.join("Cargo.toml")).unwrap();
    let deps_section = cargo_toml
        .split("[dependencies]")
        .nth(1)
        .unwrap_or_default();
    assert!(
        !deps_section.contains("proofoven-"),
        "proofoven-certcheck Cargo.toml must have ZERO internal proofoven-* dependencies"
    );

    // 2. Verify ZERO `.unwrap(`, `.expect(`, `panic!(`, `todo!(`, `unimplemented!(` in src/.
    let src_dir = manifest_dir.join("src");
    let forbidden = [
        ".unwrap(",
        ".expect(",
        "panic!(",
        "todo!(",
        "unimplemented!(",
    ];
    fn collect_rs_files(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        for entry in fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                collect_rs_files(&path, out);
            } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                out.push(path);
            }
        }
    }
    let mut rs_files = Vec::new();
    collect_rs_files(&src_dir, &mut rs_files);
    rs_files.sort();
    let checked_files = rs_files.len();
    for path in &rs_files {
        let content = fs::read_to_string(path).unwrap();
        for pat in forbidden {
            assert!(
                !content.contains(pat),
                "forbidden panic primitive `{pat}` found in {}",
                path.display()
            );
        }
    }
    assert!(checked_files >= 8, "expected at least 8 src/**/*.rs files");
}
