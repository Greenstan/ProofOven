use super::soundness::MutantResultRow;
use super::v2_builders::{
    v2_var, v2_c0, v2_c1, v2_cnat, v2_bin, v2_app, v2_pow2_rat, v2_simple_game, build_v2_mutant_cert, make_v2_valid_ddh_reduction_cert, make_v2_valid_bad_event_cert, make_v2_valid_hybrid_cert,
};
use proofoven_certcheck::{
    check_certificate_v2, CheckLimits, CryptoBinOp, Domain, GameIr, GameStmt, HopEvidenceV2,
    HopProofV2, PrBadProof, PrhlStep, ProofCertificateV2, RatBound, StatRuleV2,
};
use proofoven_ir::OvenVerdict;

/// Phase 10 `ProofCertificateV2` soundness mutation suite (12 targeted GameIr + pRHL mutants).
/// Every mutant constructs a sealed `ProofCertificateV2` attempting to smuggle an unsound
/// proof step past `proofoven_certcheck::check_certificate_v2`.
pub(crate) fn run_v2_soundness_mutant_suite() -> Vec<MutantResultRow> {
    struct V2MutantSpec {
        id: &'static str,
        target: &'static str,
        description: &'static str,
        expected_codes: &'static [&'static str],
        cert: ProofCertificateV2,
    }

    let mut specs: Vec<V2MutantSpec> = Vec::with_capacity(12);

    // 1. MUT-V2-REDUCTION-LEAK
    {
        let mut cert = make_v2_valid_ddh_reduction_cert();
        if let HopEvidenceV2::ReductionV2 {
            ref mut reduction_ctx,
            ..
        } = cert.hops[0].evidence
        {
            reduction_ctx.stmts.insert(
                1,
                GameStmt::Assign {
                    var: "leak".to_string(),
                    expr: v2_var("a"),
                },
            );
        }
        cert.seal_pure_digest();
        specs.push(V2MutantSpec {
            id: "MUT-V2-REDUCTION-LEAK",
            target: "ReductionV2/DDH",
            description: "Reduction context peeks at DDH assumption private exponent `a`",
            expected_codes: &["E_CERT_V2_REDUCTION_PRIVATE_STATE_LEAK"],
            cert,
        });
    }

    // 2. MUT-V2-REDUCTION-BAD-CTX
    {
        let mut cert = make_v2_valid_ddh_reduction_cert();
        if let Some(g0) = cert.games.get_mut("G0") {
            g0.stmts.push(GameStmt::Assign {
                var: "extra".to_string(),
                expr: v2_c1(),
            });
        }
        cert.seal_pure_digest();
        specs.push(V2MutantSpec {
            id: "MUT-V2-REDUCTION-BAD-CTX",
            target: "ReductionV2/DDH",
            description: "Reduction context R[DDH.Real] fails to match claimed real game G0",
            expected_codes: &["E_CERT_V2_REDUCTION_ENDPOINT_EQUIV_FAILED"],
            cert,
        });
    }

    // 3. MUT-V2-BAD-EVENT-DIFF-BEFORE
    {
        let mut cert = make_v2_valid_bad_event_cert();
        if let Some(g1) = cert.games.get_mut("G1")
            && !g1.stmts.is_empty()
        {
            g1.stmts[0] = GameStmt::Sample {
                var: "r".to_string(),
                domain: Domain::Bits { n: 64 },
            };
        }
        cert.seal_pure_digest();
        specs.push(V2MutantSpec {
            id: "MUT-V2-BAD-EVENT-DIFF-BEFORE",
            target: "BadEventV2",
            description: "Games diverge in sampling domain before `SetFlag(bad)` is reached",
            expected_codes: &["E_CERT_V2_IDENTICAL_UNTIL_BAD_FAILED"],
            cert,
        });
    }

    // 4. MUT-V2-BAD-EVENT-RESET-LOOP
    {
        let g0 = v2_simple_game(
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
                            expr: v2_c0(),
                        },
                    ],
                },
                GameStmt::Return { expr: v2_c0() },
            ],
        );
        let g1 = GameIr {
            name: "G1".to_string(),
            ..g0.clone()
        };
        let bound = RatBound::of_rat(v2_pow2_rat(1, 128));
        let cert = build_v2_mutant_cert(
            vec![g0, g1],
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
        specs.push(V2MutantSpec {
            id: "MUT-V2-BAD-EVENT-RESET-LOOP",
            target: "BadEventV2",
            description: "Loop body illegally resets monotonic `bad` flag to 0",
            expected_codes: &["E_CERT_V2_IDENTICAL_UNTIL_BAD_FAILED"],
            cert,
        });
    }

    // 5. MUT-V2-PRHL-DEP-SWAP
    {
        let g0 = v2_simple_game(
            "G0",
            vec![
                GameStmt::Assign {
                    var: "x".to_string(),
                    expr: v2_c1(),
                },
                GameStmt::Assign {
                    var: "y".to_string(),
                    expr: v2_var("x"),
                },
                GameStmt::Return { expr: v2_var("y") },
            ],
        );
        let g1 = v2_simple_game(
            "G1",
            vec![
                GameStmt::Assign {
                    var: "y".to_string(),
                    expr: v2_var("x"),
                },
                GameStmt::Assign {
                    var: "x".to_string(),
                    expr: v2_c1(),
                },
                GameStmt::Return { expr: v2_var("y") },
            ],
        );
        let cert = build_v2_mutant_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: RatBound::zero(),
                evidence: HopEvidenceV2::ProgramEquiv {
                    steps: vec![PrhlStep::SwapIndependent { stmt_idx: 0 }],
                },
            }],
            RatBound::zero(),
        );
        specs.push(V2MutantSpec {
            id: "MUT-V2-PRHL-DEP-SWAP",
            target: "ProgramEquiv/SwapIndependent",
            description: "pRHL SwapIndependent attempts to reorder RAW-dependent assignments",
            expected_codes: &["E_CERT_V2_PRHL_REPLAY_FAILED"],
            cert,
        });
    }

    // 6. MUT-V2-PRHL-NON-BIJ
    {
        let g0 = v2_simple_game(
            "G0",
            vec![
                GameStmt::Sample {
                    var: "r".to_string(),
                    domain: Domain::Bits { n: 128 },
                },
                GameStmt::Return { expr: v2_var("r") },
            ],
        );
        let g1 = v2_simple_game(
            "G1",
            vec![
                GameStmt::Sample {
                    var: "r".to_string(),
                    domain: Domain::Bits { n: 128 },
                },
                GameStmt::Return {
                    expr: v2_bin(CryptoBinOp::ModMul, v2_cnat(2), v2_var("r")),
                },
            ],
        );
        let cert = build_v2_mutant_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: RatBound::zero(),
                evidence: HopEvidenceV2::ProgramEquiv {
                    steps: vec![PrhlStep::BijectiveSample {
                        stmt_idx: 0,
                        var: "r".to_string(),
                        param_var: "z".to_string(),
                        fwd_expr: v2_bin(CryptoBinOp::ModMul, v2_cnat(2), v2_var("z")),
                        inv_expr: v2_var("z"),
                        fwd_inv_steps: Vec::new(),
                        inv_fwd_steps: Vec::new(),
                    }],
                },
            }],
            RatBound::zero(),
        );
        specs.push(V2MutantSpec {
            id: "MUT-V2-PRHL-NON-BIJ",
            target: "ProgramEquiv/BijectiveSample",
            description: "pRHL BijectiveSample uses non-bijective map z |-> 2 * z without valid inverse",
            expected_codes: &["E_CERT_V2_PRHL_REPLAY_FAILED"],
            cert,
        });
    }

    // 7. MUT-V2-PRHL-LIVE-ELIM
    {
        let g0 = v2_simple_game(
            "G0",
            vec![
                GameStmt::Assign {
                    var: "x".to_string(),
                    expr: v2_c1(),
                },
                GameStmt::Return { expr: v2_var("x") },
            ],
        );
        let g1 = v2_simple_game("G1", vec![GameStmt::Return { expr: v2_var("x") }]);
        let cert = build_v2_mutant_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: RatBound::zero(),
                evidence: HopEvidenceV2::ProgramEquiv {
                    steps: vec![PrhlStep::DeadAssignElim { stmt_idx: 0 }],
                },
            }],
            RatBound::zero(),
        );
        specs.push(V2MutantSpec {
            id: "MUT-V2-PRHL-LIVE-ELIM",
            target: "ProgramEquiv/DeadAssignElim",
            description: "pRHL DeadAssignElim attempts to delete a live variable read by Return",
            expected_codes: &["E_CERT_V2_PRHL_REPLAY_FAILED"],
            cert,
        });
    }

    // 8. MUT-V2-HYBRID-OFF-BY-ONE
    {
        let mut cert = make_v2_valid_hybrid_cert();
        if let Some(g1) = cert.games.get_mut("G1")
            && g1.stmts.len() > 2
        {
            g1.stmts[2] = GameStmt::Assign {
                var: "y".to_string(),
                expr: v2_app("step_fn", vec![v2_var("x"), v2_cnat(4)]),
            };
        }
        cert.seal_pure_digest();
        specs.push(V2MutantSpec {
            id: "MUT-V2-HYBRID-OFF-BY-ONE",
            target: "HybridLiftV2",
            description: "HybridLiftV2 endpoint G1 matches H(4) instead of H(5) (off-by-one)",
            expected_codes: &["E_CERT_V2_HYBRID_TEMPLATE_FAILED"],
            cert,
        });
    }

    // 9. MUT-V2-STAT-SHAMIR-OVER-THRESH
    {
        let g0 = v2_simple_game("G0", vec![GameStmt::Return { expr: v2_var("x") }]);
        let g1 = v2_simple_game("G1", vec![GameStmt::Return { expr: v2_var("x") }]);
        let cert = build_v2_mutant_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: RatBound::zero(),
                evidence: HopEvidenceV2::StatisticalV2 {
                    rule: StatRuleV2::LagrangeInterpolation {
                        threshold: 5,
                        share_count: 5,
                    },
                    distance_bound: RatBound::zero(),
                },
            }],
            RatBound::zero(),
        );
        specs.push(V2MutantSpec {
            id: "MUT-V2-STAT-SHAMIR-OVER-THRESH",
            target: "StatisticalV2/LagrangeInterpolation",
            description: "Shamir secret sharing claims zero secrecy loss when share_count >= threshold",
            expected_codes: &["E_CERT_V2_STATISTICAL_PROOF_FAILED"],
            cert,
        });
    }

    // 10. MUT-V2-INDIFF-SIM-LEAK
    {
        let g0 = v2_simple_game("G0", vec![GameStmt::Return { expr: v2_var("h") }]);
        let g1 = v2_simple_game("G1", vec![GameStmt::Return { expr: v2_var("h") }]);
        let leaky_sim = v2_simple_game("LeakySim", vec![GameStmt::Return { expr: v2_var("secret_iv") }]);
        let bound = RatBound::of_rat(v2_pow2_rat(45, 256));
        let cert = build_v2_mutant_cert(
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
        specs.push(V2MutantSpec {
            id: "MUT-V2-INDIFF-SIM-LEAK",
            target: "IndiffV2",
            description: "Indifferentiability simulator reads private variable `secret_iv`",
            expected_codes: &["E_CERT_INDIFF_SIM_NOT_ISOLATED"],
            cert,
        });
    }

    // 11. MUT-V2-AGM-QUANTUM
    {
        let g0 = v2_simple_game("G0", vec![GameStmt::Return { expr: v2_var("elem_X") }]);
        let g1 = v2_simple_game("G1", vec![GameStmt::Return { expr: v2_var("elem_X") }]);
        let bound = RatBound::of_rat(v2_pow2_rat(4, 256));
        let cert = build_v2_mutant_cert(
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
        specs.push(V2MutantSpec {
            id: "MUT-V2-AGM-QUANTUM",
            target: "AgmV2",
            description: "Classical AGM hop applied under quantum threat without PQ hybrid assumption",
            expected_codes: &["E_CERT_AGM_QUANTUM_THREAT"],
            cert,
        });
    }

    // 12. MUT-V2-LEAN-UNVERIFIED
    {
        let g0 = v2_simple_game("G0", vec![GameStmt::Return { expr: v2_c0() }]);
        let g1 = v2_simple_game("G1", vec![GameStmt::Return { expr: v2_c0() }]);
        let cert = build_v2_mutant_cert(
            vec![g0, g1],
            vec![],
            vec![HopProofV2 {
                from_game: "G0".to_string(),
                to_game: "G1".to_string(),
                loss: RatBound::zero(),
                evidence: HopEvidenceV2::LeanWitnessV2 {
                    theorem_name: "ProofOven.Forged.unverified_hop".to_string(),
                    live_verified: false,
                },
            }],
            RatBound::zero(),
        );
        specs.push(V2MutantSpec {
            id: "MUT-V2-LEAN-UNVERIFIED",
            target: "LeanWitnessV2",
            description: "Unverified LeanWitnessV2 (`live_verified: false`) smuggled into L3 V2 cert",
            expected_codes: &["E_CERT_V2_LEAN_WITNESS_UNVERIFIED"],
            cert,
        });
    }

    let limits = CheckLimits::default();
    specs
        .into_iter()
        .map(|spec| {
            let res = check_certificate_v2(&spec.cert, &limits);
            let observed_code = res
                .diagnostic_code
                .clone()
                .unwrap_or_else(|| "NONE".to_string());
            let killed = !res.accepted
                && spec
                    .expected_codes
                    .iter()
                    .any(|ec| *ec == observed_code.as_str());
            let observed_verdict = if !res.accepted {
                OvenVerdict::Burnt
            } else {
                OvenVerdict::Baked
            };
            let detail = res
                .reject_reason
                .as_ref()
                .map(|r| r.to_string())
                .unwrap_or_else(|| "WARNING: V2 mutant unexpectedly accepted".to_string());
            MutantResultRow {
                id: spec.id.to_string(),
                target: spec.target.to_string(),
                description: spec.description.to_string(),
                expected_codes: spec.expected_codes.iter().map(|s| (*s).to_string()).collect(),
                observed_code,
                observed_verdict,
                killed,
                detail,
            }
        })
        .collect()
}
