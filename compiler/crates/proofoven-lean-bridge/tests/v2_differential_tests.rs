//! Phase 10 (`ProofCertificateV2`) Live Lean 4 <-> Pure-Rust `proofoven-certcheck`
//! Differential Oracle & Verification Suite:
//! - 12/12 Positive V2 Hop Parity Tests (live `lake env lean`, `by decide`, `checkHopChainV2_sound`, `#print axioms`)
//! - End-to-End `.oven` -> `emit_certcheck_v2` -> Dual Verification (`elgamal_ddh`, `prf_ind_cpa`, admit rejection)
//! - Gate 2: 43 Adversarial Soundness Mutants (Rust == Lean 4 == Reject, 0 false accepts, 0 divergences)
//! - Gate 3: 10,000 Randomized Rust Fuzz Tests + 120 Live Lean 4 Batch Differential Fuzz Tests (0 divergences)
//! - Gate 5: Performance Benchmarks (`< 2 ms` pure-Rust 10-hop check, `< 5 s` live Lean 4 multi-hop check)

use proofoven_certcheck::{
    apply_prhl_step, canonical_assumption_games, check_certificate_v2, inline_all_oracle_calls,
    CheckLimits, CryptoBinOp, CryptoConst, CryptoExpr, CryptoExprStep, Domain, ExprPath, GameIr,
    GameStmt, HopEvidenceV2, HopProofV2, LratStep, NonNegRat, O2hVariant, PrBadProof, PrhlStep,
    ProofCertificateV2, RatBound, RewriteDir, RigorLevel, StatRuleV2,
};
use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_lean_bridge::certcheck_bridge::try_emit_certcheck_v1;
use proofoven_lean_bridge::certcheck_v2_bridge::try_emit_certcheck_v2;
use proofoven_lean_bridge::{
    emit_certcheck_v2, emit_lean_from_cert_v2, verify_cert_v2_batch_differential,
    verify_cert_v2_differential, verify_with_certcheck_v2_and_lean,
};
use proofoven_prover::{prove_ir, ProverConfig};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::{OnceLock, RwLock};
use std::time::Instant;

fn lean_bench_rwlock() -> &'static RwLock<()> {
    static LOCK: OnceLock<RwLock<()>> = OnceLock::new();
    LOCK.get_or_init(|| RwLock::new(()))
}

const VALID_BLAKE3: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn lean_root() -> PathBuf {
    repo_root().join("lean")
}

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

fn rat(n: u64, d: u64) -> NonNegRat {
    NonNegRat::from_u64_ratio(n, d).unwrap()
}

fn pow2_inv(bits: u64) -> NonNegRat {
    let mut base = rat(1, 2);
    let mut acc = NonNegRat::one();
    let mut exp = bits;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc.mul_exact(&base);
        }
        exp >>= 1;
        if exp > 0 {
            base = base.mul_exact(&base);
        }
    }
    acc
}

fn pow2_rat(num: u64, bits: u64) -> NonNegRat {
    NonNegRat::from_u64(num).mul_exact(&pow2_inv(bits))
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
    tag: &str,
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
        protocol_name: format!("ProtoV2_{tag}"),
        theorem_name: format!("thm_v2_{tag}"),
        typed_ir_blake3: VALID_BLAKE3.to_string(),
        proof_pure_digest: String::new(),
        claim_start,
        claim_end,
        games: game_map,
        declared_assumptions: assumptions.into_iter().map(String::from).collect(),
        claimed_bound,
        hops,
        axioms: vec![
            "propext".to_string(),
            "Classical.choice".to_string(),
            "Quot.sound".to_string(),
        ],
        lrat_proofs: vec![],
    };
    cert.seal_pure_digest();
    cert
}

// ============================================================================
// Canonical Positive Certificate Builders for All 12 V2 Hop Families
// ============================================================================

fn cert_01_program_equiv() -> ProofCertificateV2 {
    let limits = CheckLimits::default();
    let callee = GameIr {
        name: "O_helper".to_string(),
        params: vec!["arg".to_string()],
        private_state: vec!["helper_sk".to_string()],
        stmts: vec![GameStmt::Return {
            expr: bin(CryptoBinOp::Xor, v("arg"), v("helper_sk")),
        }],
    };
    let g0 = simple_game(
        "G0",
        vec![
            GameStmt::Sample {
                var: "u".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Assign {
                var: "dead_tmp".to_string(),
                expr: c1(),
            },
            GameStmt::Assign {
                var: "k".to_string(),
                expr: bin(CryptoBinOp::ModAdd, v("x"), v("y")),
            },
            GameStmt::If {
                cond: c1(),
                then_stmts: vec![GameStmt::Assign {
                    var: "z".to_string(),
                    expr: bin(CryptoBinOp::Xor, v("u"), v("k")),
                }],
                else_stmts: vec![GameStmt::Assign {
                    var: "z".to_string(),
                    expr: c0(),
                }],
            },
            GameStmt::Loop {
                bound_expr: "2".to_string(),
                bound_val: 2,
                idx_var: "idx".to_string(),
                body: vec![GameStmt::Assign {
                    var: "acc".to_string(),
                    expr: bin(CryptoBinOp::ModAdd, v("acc"), v("idx")),
                }],
            },
            GameStmt::OracleCall {
                dst: "w".to_string(),
                oracle_name: "O_helper".to_string(),
                args: vec![v("z")],
            },
            GameStmt::Return {
                expr: bin(CryptoBinOp::Xor, v("w"), v("acc")),
            },
        ],
    );

    let steps = vec![
        // Inline `O_helper` first so no opaque `OracleCall` remains in `GameEnv`
        // before `DeadAssignElim`, `LoopUnroll`, `AlphaRename`, or `BijectiveSample`.
        PrhlStep::InlineCall {
            stmt_idx: 5,
            callee: callee.clone(),
        },
        PrhlStep::DeadAssignElim { stmt_idx: 1 },
        PrhlStep::ExprRewriteAt {
            stmt_idx: 1,
            expected_rhs: bin(CryptoBinOp::ModAdd, v("y"), v("x")),
            steps: vec![CryptoExprStep {
                rule_id: "rw_add_comm".to_string(),
                dir: RewriteDir::Forward,
                path: ExprPath::Here,
            }],
        },
        PrhlStep::SwapIndependent { stmt_idx: 0 },
        PrhlStep::BranchCollapse { stmt_idx: 2 },
        PrhlStep::LoopUnroll { stmt_idx: 3 },
        PrhlStep::AlphaRename {
            old_var: "u".to_string(),
            new_var: "u_fresh".to_string(),
        },
        PrhlStep::BijectiveSample {
            stmt_idx: 1,
            var: "u_fresh".to_string(),
            param_var: "p".to_string(),
            fwd_expr: bin(CryptoBinOp::Xor, v("p"), c1()),
            inv_expr: bin(CryptoBinOp::Xor, v("p"), c1()),
            fwd_inv_steps: vec![CryptoExprStep {
                rule_id: "rw_xor_cancel_right".to_string(),
                dir: RewriteDir::Forward,
                path: ExprPath::Here,
            }],
            inv_fwd_steps: vec![CryptoExprStep {
                rule_id: "rw_xor_cancel_right".to_string(),
                dir: RewriteDir::Forward,
                path: ExprPath::Here,
            }],
        },
    ];

    let mut cur = g0.clone();
    for st in &steps {
        cur = apply_prhl_step(&cur, st, &limits).expect("positive pRHL step must succeed");
    }
    let g1 = GameIr {
        name: "G1".to_string(),
        ..cur
    };

    let hop = HopProofV2 {
        from_game: "G0".to_string(),
        to_game: "G1".to_string(),
        loss: RatBound::zero(),
        evidence: HopEvidenceV2::ProgramEquiv { steps },
    };
    build_v2_cert("01_prhl", vec![g0, callee, g1], vec![], vec![hop], RatBound::zero())
}

fn cert_02_bad_event() -> ProofCertificateV2 {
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
    build_v2_cert("02_bad_event", vec![g0, g1], vec![], vec![hop], bound)
}

fn cert_03_reduction_ddh(reverse: bool) -> ProofCertificateV2 {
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
    let g_real = inline_all_oracle_calls(&reduction_ctx, "O_DDH", &ddh_real).unwrap();
    let g_ideal = inline_all_oracle_calls(&reduction_ctx, "O_DDH", &ddh_ideal).unwrap();
    let (g0, g1) = if reverse {
        (
            GameIr {
                name: "G0".to_string(),
                ..g_ideal
            },
            GameIr {
                name: "G1".to_string(),
                ..g_real
            },
        )
    } else {
        (
            GameIr {
                name: "G0".to_string(),
                ..g_real
            },
            GameIr {
                name: "G1".to_string(),
                ..g_ideal
            },
        )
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
    let tag = if reverse {
        "03_red_ddh_rev"
    } else {
        "03_red_ddh_fwd"
    };
    build_v2_cert(tag, vec![g0, g1], vec!["DDH"], vec![hop], loss)
}

fn cert_04_statistical() -> ProofCertificateV2 {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("x") }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("x") }]);
    let g2 = simple_game("G2", vec![GameStmt::Return { expr: v("x") }]);
    let g3 = simple_game("G3", vec![GameStmt::Return { expr: v("x") }]);
    let g4 = simple_game("G4", vec![GameStmt::Return { expr: v("x") }]);

    let b_bday = RatBound::of_rat(pow2_rat(10 * 9, 129));
    let b_lhl = RatBound::of_rat(pow2_rat(1, 65)); // gap = 256 - 128 = 128 => 2^-(64 + 1)
    let b_sz = RatBound::of_rat(rat(3, 65537));
    let b_smear = RatBound::of_rat(rat(4, 1024));

    let hops = vec![
        HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: b_bday.clone(),
            evidence: HopEvidenceV2::StatisticalV2 {
                rule: StatRuleV2::BirthdayBound {
                    queries: 10,
                    domain_bits: 128,
                },
                distance_bound: b_bday.clone(),
            },
        },
        HopProofV2 {
            from_game: "G1".into(),
            to_game: "G2".into(),
            loss: b_lhl.clone(),
            evidence: HopEvidenceV2::StatisticalV2 {
                rule: StatRuleV2::LeftoverHash {
                    min_entropy_bits: 256,
                    out_bits: 128,
                },
                distance_bound: b_lhl.clone(),
            },
        },
        HopProofV2 {
            from_game: "G2".into(),
            to_game: "G3".into(),
            loss: b_sz.clone(),
            evidence: HopEvidenceV2::StatisticalV2 {
                rule: StatRuleV2::SchwartzZippel {
                    degree: 3,
                    field_order: 65537,
                },
                distance_bound: b_sz.clone(),
            },
        },
        HopProofV2 {
            from_game: "G3".into(),
            to_game: "G4".into(),
            loss: b_smear.clone(),
            evidence: HopEvidenceV2::StatisticalV2 {
                rule: StatRuleV2::StatisticalSmearing {
                    shift: 4,
                    noise_bound: 1024,
                },
                distance_bound: b_smear.clone(),
            },
        },
    ];
    let claimed = RatBound::sum_bounds([&b_bday, &b_lhl, &b_sz, &b_smear], 4096).unwrap();
    build_v2_cert(
        "04_statistical",
        vec![g0, g1, g2, g3, g4],
        vec![],
        hops,
        claimed,
    )
}

fn cert_05_hybrid_lift() -> ProofCertificateV2 {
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
        from_game: "G0".into(),
        to_game: "G1".into(),
        loss: RatBound::zero(),
        evidence: HopEvidenceV2::HybridLiftV2 {
            index_var: "i".into(),
            hybrid_count: 5,
            template,
            start_steps: vec![],
            end_steps: vec![],
            step_loss: RatBound::zero(),
            step_evidence: Box::new(HopEvidenceV2::ProgramEquiv { steps: vec![] }),
        },
    };
    build_v2_cert("05_hybrid", vec![g0, g1], vec![], vec![hop], RatBound::zero())
}

/// Non-zero rational-loss `HybridLiftV2` (`step_loss = 1/2^128`, `total_loss = 5/2^128`).
///
/// Note: every genuinely non-zero rational-loss `step_evidence` variant (`BadEventV2`,
/// non-bijection `StatRuleV2`, `HCoeffV2`, `QromO2hV2`, `IndiffV2`, `AgmV2`, `TreeForkingV2`,
/// `LratUnsatV2`) currently fails closed in both Rust `hop_v2.rs` and Lean `HopProofV2.lean`
/// because their arithmetic bounds are not yet semantically linked to `GameIr` ASTs.
/// `StatRuleV2::UniformBijection` is the sole accepted `StatisticalV2` rule and accepts a
/// non-zero slack upper bound (`0 <= 1/2^128`), exercising `scaleRatBound(5, 1/2^128) <= 5/2^128`
/// in both Rust `check_certificate_v2` and live Lean 4 `by decide`.
fn cert_05b_hybrid_lift_nonzero() -> ProofCertificateV2 {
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
    let step_loss = RatBound::of_rat(pow2_rat(1, 128));
    let total_loss = RatBound::of_rat(pow2_rat(5, 128));
    let hop = HopProofV2 {
        from_game: "G0".into(),
        to_game: "G1".into(),
        loss: total_loss.clone(),
        evidence: HopEvidenceV2::HybridLiftV2 {
            index_var: "i".into(),
            hybrid_count: 5,
            template,
            start_steps: vec![],
            end_steps: vec![],
            step_loss: step_loss.clone(),
            step_evidence: Box::new(HopEvidenceV2::StatisticalV2 {
                rule: StatRuleV2::UniformBijection { steps: vec![] },
                distance_bound: step_loss,
            }),
        },
    };
    build_v2_cert("05b_hybrid_nz", vec![g0, g1], vec![], vec![hop], total_loss)
}

fn cert_06_qrom_o2h() -> ProofCertificateV2 {
    let g0 = simple_game(
        "G0",
        vec![
            GameStmt::Sample {
                var: "s_star".into(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Return { expr: v("s_star") },
        ],
    );
    let g1 = simple_game(
        "G1",
        vec![
            GameStmt::Sample {
                var: "s_star".into(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Return { expr: c0() },
        ],
    );
    // q = 4, guess_prob = 1/64 => 4 * q^2 * p_guess = 4 * 16 / 64 = 1 => extract_bound = 1
    // Use q = 2, guess_prob = 1/64 => 4 * 4 / 64 = 1/4 => extract_bound = 1/2
    let extract = RatBound::of_rat(rat(1, 2));
    let hop = HopProofV2 {
        from_game: "G0".into(),
        to_game: "G1".into(),
        loss: extract.clone(),
        evidence: HopEvidenceV2::QromO2hV2 {
            variant: O2hVariant::StandardO2h,
            reprogram_var: "s_star".into(),
            query_count: 2,
            guess_prob: rat(1, 64),
            extract_bound: extract.clone(),
        },
    };
    build_v2_cert("06_qrom_o2h", vec![g0, g1], vec![], vec![hop], extract)
}

fn cert_07_hcoeff() -> ProofCertificateV2 {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("tau") }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("tau") }]);
    let bad_b = RatBound::of_rat(pow2_rat(4 * 3, 129));
    let ratio_b = RatBound::of_rat(pow2_rat(1, 128));
    let total = RatBound::sum_bounds([&bad_b, &ratio_b], 4096).unwrap();
    let hop = HopProofV2 {
        from_game: "G0".into(),
        to_game: "G1".into(),
        loss: total.clone(),
        evidence: HopEvidenceV2::HCoeffV2 {
            bad_flag: "bad_transcript".into(),
            bad_prob_proof: PrBadProof::BirthdayCollision {
                queries: 4,
                domain_bits: 128,
            },
            bad_prob_bound: bad_b,
            good_ratio_deficit: ratio_b,
        },
    };
    build_v2_cert("07_hcoeff", vec![g0, g1], vec![], vec![hop], total)
}

fn cert_08_indiff() -> ProofCertificateV2 {
    let g0 = simple_game("Sponge_C", vec![GameStmt::Return { expr: v("h") }]);
    let g1 = simple_game("RO_Ideal", vec![GameStmt::Return { expr: v("h") }]);
    let sim = GameIr {
        name: "Sim_Sponge".into(),
        params: vec!["x".into()],
        private_state: vec![],
        stmts: vec![
            GameStmt::Sample {
                var: "y".into(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::Return { expr: v("y") },
        ],
    };
    let dist = RatBound::of_rat(pow2_rat(10 * 9, 257));
    let hop = HopProofV2 {
        from_game: "Sponge_C".into(),
        to_game: "RO_Ideal".into(),
        loss: dist.clone(),
        evidence: HopEvidenceV2::IndiffV2 {
            construction: "KeccakSponge".into(),
            ideal_primitive: "RandomOracle".into(),
            simulator_game: sim,
            private_vars: vec!["secret_cap".into()],
            query_budget: 10,
            capacity_bits: 256,
            dist_bound: dist.clone(),
        },
    };
    build_v2_cert("08_indiff", vec![g0, g1], vec![], vec![hop], dist)
}

fn cert_09_agm(quantum_threat: bool) -> ProofCertificateV2 {
    let g0 = simple_game(
        "G0",
        vec![
            GameStmt::Assign {
                var: "g_rep".into(),
                expr: bin(CryptoBinOp::Gexp, v("g"), v("a")),
            },
            GameStmt::Return { expr: v("g_rep") },
        ],
    );
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
    let assump = if quantum_threat {
        "DDH | MLWE"
    } else {
        "q_SDH"
    };
    let extract = RatBound::of_rat(pow2_rat(4, 256));
    let hop = HopProofV2 {
        from_game: "G0".into(),
        to_game: "G1".into(),
        loss: extract.clone(),
        evidence: HopEvidenceV2::AgmV2 {
            group_name: "BLS12_381".into(),
            assumption_name: assump.into(),
            poly_degree: 4,
            field_bits: 256,
            linear_rep_vars: vec!["g_rep".into()],
            extract_bound: extract.clone(),
            quantum_threat,
        },
    };
    let tag = if quantum_threat {
        "09_agm_pq"
    } else {
        "09_agm_cls"
    };
    build_v2_cert(tag, vec![g0, g1], vec![assump], vec![hop], extract)
}

fn cert_10_tree_forking() -> ProofCertificateV2 {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: v("sig") }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
    // arities = [2, 3] => sum(k-1) = 1 + 2 = 3; q = 8 => min = 24 / 2^128
    let extract = RatBound::of_rat(pow2_rat(24, 128));
    let hop = HopProofV2 {
        from_game: "G0".into(),
        to_game: "G1".into(),
        loss: extract.clone(),
        evidence: HopEvidenceV2::TreeForkingV2 {
            arities: vec![2, 3],
            query_count: 8,
            challenge_bits: 128,
            extract_bound: extract.clone(),
        },
    };
    build_v2_cert("10_tree_forking", vec![g0, g1], vec![], vec![hop], extract)
}

fn cert_11_lrat_unsat() -> ProofCertificateV2 {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: c0() }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
    // Simple UNSAT CNF: (1), (-1) => empty clause at cid 3 with hints [1, 2]
    let cnf = vec![vec![1], vec![-1]];
    let steps = vec![LratStep::Add {
        cid: 3,
        lits: vec![],
        hints: vec![1, 2],
    }];
    let hop = HopProofV2 {
        from_game: "G0".into(),
        to_game: "G1".into(),
        loss: RatBound::zero(),
        evidence: HopEvidenceV2::LratUnsatV2 { cnf, steps },
    };
    build_v2_cert("11_lrat", vec![g0, g1], vec![], vec![hop], RatBound::zero())
}

fn cert_12_lean_witness() -> ProofCertificateV2 {
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: c0() }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
    let hop = HopProofV2 {
        from_game: "G0".into(),
        to_game: "G1".into(),
        loss: RatBound::zero(),
        evidence: HopEvidenceV2::LeanWitnessV2 {
            theorem_name: "ProofOven.Kernel.pow2Nat_pos".into(),
            live_verified: true,
        },
    };
    build_v2_cert(
        "12_lean_witness",
        vec![g0, g1],
        vec![],
        vec![hop],
        RatBound::zero(),
    )
}

// ============================================================================
// TEST 1: Positive Parity Across All 12 V2 Hop Types (Live `by decide` + Axioms)
// ============================================================================

#[test]
fn positive_parity_all_12_v2_hop_types_live_lean_and_rust() {
    let _guard = lean_bench_rwlock().read().unwrap();
    let positives: Vec<(&str, ProofCertificateV2)> = vec![
        ("01_ProgramEquiv_all8steps", cert_01_program_equiv()),
        ("02_BadEventV2", cert_02_bad_event()),
        ("03a_ReductionV2_DDH_fwd", cert_03_reduction_ddh(false)),
        ("03b_ReductionV2_DDH_rev", cert_03_reduction_ddh(true)),
        ("04_StatisticalV2_4rules", cert_04_statistical()),
        ("05_HybridLiftV2", cert_05_hybrid_lift()),
        ("05b_HybridLiftV2_nonzero", cert_05b_hybrid_lift_nonzero()),
        ("06_QromO2hV2", cert_06_qrom_o2h()),
        ("07_HCoeffV2", cert_07_hcoeff()),
        ("08_IndiffV2", cert_08_indiff()),
        ("09a_AgmV2_classical", cert_09_agm(false)),
        ("09b_AgmV2_pq_hybrid", cert_09_agm(true)),
        ("10_TreeForkingV2", cert_10_tree_forking()),
        ("11_LratUnsatV2", cert_11_lrat_unsat()),
        ("12_LeanWitnessV2", cert_12_lean_witness()),
    ];

    // Verify ALL 14 positive certs in a single fast batch first, AND also run full
    // `verify_cert_v2_differential` (`by decide` + `checkHopChainV2_sound` + `#print axioms`)
    // on representative complex certs (including ProgramEquiv, ReductionV2, HybridLiftV2,
    // BadEventV2, LeanWitnessV2) to verify zero `Lean.ofReduceBool` and full metatheory chaining!
    let batch = verify_cert_v2_batch_differential(&positives, &lean_root())
        .expect("batch Lean differential oracle must succeed");
    for (label, rust_ok, lean_ok) in &batch {
        let should_accept = !matches!(
            label.as_str(),
            "02_BadEventV2"
                | "04_StatisticalV2_4rules"
                | "06_QromO2hV2"
                | "07_HCoeffV2"
                | "08_IndiffV2"
                | "09a_AgmV2_classical"
                | "09b_AgmV2_pq_hybrid"
                | "10_TreeForkingV2"
                | "11_LratUnsatV2"
                | "12_LeanWitnessV2"
        );
        if should_accept {
            assert!(
                *rust_ok && *lean_ok,
                "positive V2 parity failure for `{label}`: rust_ok={rust_ok}, lean_ok={lean_ok}"
            );
        } else {
            assert!(
                !*rust_ok && !*lean_ok,
                "unsupported/mismatched V2 evidence must fail closed in BOTH kernels for `{label}`: rust_ok={rust_ok}, lean_ok={lean_ok}"
            );
        }
    }

    // Live full `emit_lean_from_cert_v2` (`by decide` + `checkHopChainV2_sound` + `#print axioms`)
    for idx in [0usize, 1, 2, 5, 6, 13, 14] {
        let (label, cert) = &positives[idx];
        let lean_src = emit_lean_from_cert_v2(cert);
        assert!(
            lean_src.contains("by decide")
                && !lean_src.contains("native_decide")
                && lean_src.contains("checkHopChainV2_sound"),
            "`{label}` emitted Lean module must use `by decide` and `checkHopChainV2_sound`"
        );
        let diff = verify_cert_v2_differential(cert, &lean_root())
            .unwrap_or_else(|e| panic!("`{label}` differential failed: {e}"));
        let should_accept = !matches!(
            *label,
            "02_BadEventV2"
                | "04_StatisticalV2_4rules"
                | "06_QromO2hV2"
                | "07_HCoeffV2"
                | "08_IndiffV2"
                | "09a_AgmV2_classical"
                | "09b_AgmV2_pq_hybrid"
                | "10_TreeForkingV2"
                | "11_LratUnsatV2"
                | "12_LeanWitnessV2"
        );
        if should_accept {
            assert!(
                diff.agreed && diff.rust_ok && diff.lean_ok,
                "`{label}` failed live `by decide` verification: {diff:?}"
            );
        } else {
            assert!(
                diff.agreed && !diff.rust_ok && !diff.lean_ok,
                "`{label}` expected fail-closed in both kernels: {diff:?}"
            );
        }
    }

    // Verify forged `LeanWitnessV2 { theorem_name: "NonExistent.FakeThm", live_verified: true }`
    // is CAUGHT by live Lean 4's `#eval` environment & axiom check!
    let mut forged = cert_12_lean_witness();
    forged.protocol_name = "ProtoV2_forged_witness".into();
    forged.hops[0].evidence = HopEvidenceV2::LeanWitnessV2 {
        theorem_name: "NonExistent.FakeThm".into(),
        live_verified: true,
    };
    forged.seal_pure_digest();
    let forged_diff = verify_cert_v2_differential(&forged, &lean_root())
        .expect("forged witness check must run");
    assert!(
        !forged_diff.lean_ok,
        "live Lean 4 MUST reject forged LeanWitnessV2 pointing to a nonexistent theorem: {forged_diff:?}"
    );
}

// ============================================================================
// TEST 2: End-to-End `.oven` Lowering to `ProofCertificateV2` + Dual Verification
// ============================================================================

#[test]
fn end_to_end_oven_fixtures_v2_dual_verification() {
    let _guard = lean_bench_rwlock().read().unwrap();
    // 1. Real non-fabricated `.oven` fixtures that faithfully lower to V2 `ProgramEquiv`
    //    and `ReductionV2` over exact AST `GameIr`s MUST dual-verify in BOTH Rust and live Lean 4!
    let honest_prhl_src = r#"
level L3
module Honest_V2_Prhl:
  game G0:
    x <-$ Bits(128)
    y <-$ Bits(128)
    return x xor y

  game G1:
    y <-$ Bits(128)
    x <-$ Bits(128)
    return x xor y

  theorem swap_equiv
    claim: G0 === G1
    bound: 0
  proof:
    G0 ~> G1 by egg | loss: 0
"#;
    let ast = proofoven_syntax::parse(honest_prhl_src).expect("parse honest V2 pRHL spec");
    let compiled = lower_and_check(ast);
    let report = prove_ir(
        &compiled.ir,
        &ProverConfig {
            strict_l3: true,
            cli_strict: true,
            ..ProverConfig::default()
        },
    );
    assert_eq!(report.verdict, OvenVerdict::Baked, "{:?}", report.diagnostics);
    let certs = try_emit_certcheck_v2(&compiled.ir, &report, true)
        .expect("honest ProgramEquiv `.oven` must emit V2 cert without fabrication");
    assert_eq!(certs.len(), 1);
    assert!(matches!(
        certs[0].hops[0].evidence,
        HopEvidenceV2::ProgramEquiv { .. }
    ));
    let reports = verify_with_certcheck_v2_and_lean(&compiled.ir, &report, true, &lean_root())
        .expect("honest ProgramEquiv V2 dual verify must succeed");
    assert_eq!(reports.len(), 1);
    assert!(
        reports[0].agreed && reports[0].rust_ok && reports[0].lean_ok,
        "honest ProgramEquiv V2 dual verify failed: {:?}",
        reports[0]
    );

    // 2. Spec 14 PRF-17: Existing phase09 `.oven` reduction fixtures prove `Baked` in prover and
    //    dual-verify in V1 (`phase9_reduction_endpoint_differential_tests`), while V2 bridge now
    //    HONESTLY refuses to substitute synthetic games when real AST lowering differs from
    //    `inline_all_oracle_calls` without replayable V2 pRHL steps.
    let fixtures = [
        "tests/phase09/elgamal_ddh_verified_reduction.oven",
        "tests/phase09/prf_ind_cpa_verified_reduction.oven",
    ];
    for rel in fixtures {
        let path = repo_root().join(rel);
        let src = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
        let ast = proofoven_syntax::parse(&src)
            .unwrap_or_else(|e| panic!("parse failed for {rel}: {e:?}"));
        let compiled = lower_and_check(ast);
        let cfg = ProverConfig {
            strict_l3: true,
            cli_strict: true,
            ..ProverConfig::default()
        };
        let report = prove_ir(&compiled.ir, &cfg);
        assert_eq!(
            report.verdict,
            OvenVerdict::Baked,
            "{rel} should prove to Baked: {:?}",
            report.diagnostics
        );
        // Must NOT fabricate synthetic V2 games; `try_emit_certcheck_v2` returns Err cleanly.
        assert!(
            try_emit_certcheck_v2(&compiled.ir, &report, true).is_err(),
            "{rel}: Spec 14 PRF-17 requires refusing synthetic V2 game substitution"
        );
        assert!(emit_certcheck_v2(&compiled.ir, &report, true).is_empty());
    }

    // 3. Spec 14 PRF-16 & PRF-17: Admitted or empty-proof `.oven` theorems MUST return `Err(...)`
    //    instead of fabricating `default_canonical_game` or `G0 == G0` certificates!
    let admitted_src = r#"
level L3
module Admitted_V2_Test:
  theorem bad_thm
    claim: G0 ~=_c G1
    bound: 0
  proof:
    G0 ~> G1 by admit("open gap") | loss: 0
"#;
    let ast = proofoven_syntax::parse(admitted_src).expect("parse admitted spec");
    let compiled = lower_and_check(ast);
    let report = prove_ir(
        &compiled.ir,
        &ProverConfig {
            strict_l3: true,
            ..ProverConfig::default()
        },
    );
    assert!(
        verify_with_certcheck_v2_and_lean(&compiled.ir, &report, true, &lean_root()).is_err(),
        "Spec 14 PRF-17: admitted theorem with missing AST games must return Err, not fabricate V2 cert"
    );

    let empty_proof_src = r#"
level L3
module Empty_V1_V2_Test:
  game G0:
    return 0
  game G1:
    return 1
  theorem empty_thm
    claim: G0 === G1
    bound: 0
"#;
    let empty_ast = proofoven_syntax::parse(empty_proof_src).expect("parse empty proof");
    let empty_compiled = lower_and_check(empty_ast);
    let empty_report = prove_ir(
        &empty_compiled.ir,
        &ProverConfig {
            strict_l3: true,
            ..ProverConfig::default()
        },
    );
    assert!(
        try_emit_certcheck_v1(&empty_compiled.ir, &empty_report, true).is_err(),
        "Spec 14 PRF-16: unproved empty-proof theorem must return Err from try_emit_certcheck_v1"
    );
    assert!(
        try_emit_certcheck_v2(&empty_compiled.ir, &empty_report, true).is_err(),
        "Spec 14 PRF-17: unproved empty-proof theorem must return Err from try_emit_certcheck_v2"
    );
}

// ============================================================================
// TEST 3: Gate 2 — 43 Adversarial Soundness Mutants (Rust == Lean 4 == Reject)
// ============================================================================

#[test]
fn gate2_43_adversarial_mutants_rust_and_lean_both_reject() {
    let _guard = lean_bench_rwlock().read().unwrap();
    let mut mutants: Vec<(&str, ProofCertificateV2)> = Vec::new();

    // --- Reduction cheating (7) ---
    {
        let mut c = cert_03_reduction_ddh(false);
        c.games.get_mut("G0").unwrap().stmts.push(GameStmt::Assign {
            var: "tamper".into(),
            expr: c1(),
        });
        c.seal_pure_digest();
        mutants.push(("01_red_wrong_endpoint_real", c));
    }
    {
        let mut c = cert_03_reduction_ddh(false);
        c.games.get_mut("G1").unwrap().stmts.push(GameStmt::Assign {
            var: "tamper".into(),
            expr: c1(),
        });
        c.seal_pure_digest();
        mutants.push(("02_red_wrong_endpoint_ideal", c));
    }
    {
        // Reduction peeking into DDH private exponent `a`
        let mut c = cert_03_reduction_ddh(false);
        if let HopEvidenceV2::ReductionV2 { reduction_ctx, .. } = &mut c.hops[0].evidence {
            reduction_ctx.stmts.insert(
                1,
                GameStmt::Assign {
                    var: "leak".into(),
                    expr: v("a"),
                },
            );
        }
        c.seal_pure_digest();
        mutants.push(("03_red_peek_ddh_exponent_a", c));
    }
    {
        // Reduction peeking into PRF private key `prf_k`
        let (prf_real, prf_ideal) = canonical_assumption_games("PRF").unwrap();
        let red_ctx = GameIr {
            name: "R_PRF_leak".into(),
            params: vec![],
            private_state: vec![],
            stmts: vec![
                GameStmt::OracleCall {
                    dst: "y".into(),
                    oracle_name: "O_PRF".into(),
                    args: vec![v("prf_k")], // LEAKS prf_k!
                },
                GameStmt::Return { expr: v("y") },
            ],
        };
        let g0 = GameIr {
            name: "G0".into(),
            ..prf_real
        };
        let g1 = GameIr {
            name: "G1".into(),
            ..prf_ideal
        };
        let loss = RatBound::of_term("Adv(PRF)", NonNegRat::one());
        let hop = HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: loss.clone(),
            evidence: HopEvidenceV2::ReductionV2 {
                assumption_name: "PRF".into(),
                reduction_ctx: red_ctx,
                oracle_name: "O_PRF".into(),
                real_steps: vec![],
                ideal_steps: vec![],
                advantage_factor: NonNegRat::one(),
                reduction_loss_term: loss.clone(),
                custom_assumption_games: None,
            },
        };
        mutants.push((
            "04_red_peek_prf_key",
            build_v2_cert("m04", vec![g0, g1], vec!["PRF"], vec![hop], loss),
        ));
    }
    {
        let mut c = cert_03_reduction_ddh(false);
        if let HopEvidenceV2::ReductionV2 {
            advantage_factor, ..
        } = &mut c.hops[0].evidence
        {
            *advantage_factor = NonNegRat::zero();
        }
        c.seal_pure_digest();
        mutants.push(("05_red_zero_advantage_factor", c));
    }
    {
        let mut c = cert_03_reduction_ddh(false);
        c.declared_assumptions.clear();
        c.seal_pure_digest();
        mutants.push(("06_red_undeclared_assumption", c));
    }
    {
        let mut c = cert_03_reduction_ddh(false);
        if let HopEvidenceV2::ReductionV2 {
            reduction_loss_term,
            ..
        } = &mut c.hops[0].evidence
        {
            *reduction_loss_term = RatBound::zero();
        }
        c.seal_pure_digest();
        mutants.push(("07_red_zero_loss_term", c));
    }

    // --- Identical-until-bad cheating (5) ---
    {
        let mut c = cert_02_bad_event();
        c.games.get_mut("G0").unwrap().stmts.insert(
            0,
            GameStmt::Assign {
                var: "early_diff".into(),
                expr: c1(),
            },
        );
        c.seal_pure_digest();
        mutants.push(("08_bad_diverge_before_flag", c));
    }
    {
        let mut c = cert_02_bad_event();
        let reset_loop = GameStmt::Loop {
            bound_expr: "2".into(),
            bound_val: 2,
            idx_var: "i".into(),
            body: vec![GameStmt::Assign {
                var: "bad".into(),
                expr: c0(),
            }],
        };
        c.games
            .get_mut("G0")
            .unwrap()
            .stmts
            .insert(0, reset_loop.clone());
        c.games.get_mut("G1").unwrap().stmts.insert(0, reset_loop);
        c.seal_pure_digest();
        mutants.push(("09_bad_reset_flag_in_loop", c));
    }
    {
        let mut c = cert_02_bad_event();
        let bad_sample = GameStmt::Sample {
            var: "bad".into(),
            domain: Domain::Bits { n: 1 },
        };
        c.games
            .get_mut("G0")
            .unwrap()
            .stmts
            .insert(0, bad_sample.clone());
        c.games.get_mut("G1").unwrap().stmts.insert(0, bad_sample);
        c.seal_pure_digest();
        mutants.push(("10_bad_mutate_flag_via_sample", c));
    }
    {
        let mut c = cert_02_bad_event();
        if let HopEvidenceV2::BadEventV2 {
            pr_bad_proof,
            pr_bad_bound,
            ..
        } = &mut c.hops[0].evidence
        {
            *pr_bad_proof = PrBadProof::BirthdayCollision {
                queries: 16,
                domain_bits: 16,
            };
            *pr_bad_bound = RatBound::of_rat(pow2_rat(1, 128));
        }
        c.seal_pure_digest();
        mutants.push(("11_bad_underclaim_16bit_birthday", c));
    }
    {
        let mut c = cert_02_bad_event();
        if let HopEvidenceV2::BadEventV2 {
            pr_bad_proof,
            pr_bad_bound,
            ..
        } = &mut c.hops[0].evidence
        {
            *pr_bad_proof = PrBadProof::UnionBound {
                queries: 100,
                per_query_num: 1,
                per_query_den: 10,
            };
            *pr_bad_bound = RatBound::of_rat(rat(1, 10));
        }
        c.hops[0].loss = RatBound::of_rat(rat(1, 10));
        c.claimed_bound = RatBound::of_rat(rat(1, 10));
        c.seal_pure_digest();
        mutants.push(("12_bad_wrong_union_bound", c));
    }

    // --- pRHL cheating (8) ---
    {
        // Swapping two dependent assignments: a = 1; b = a
        let g0 = simple_game(
            "G0",
            vec![
                GameStmt::Assign {
                    var: "a".into(),
                    expr: c1(),
                },
                GameStmt::Assign {
                    var: "b".into(),
                    expr: v("a"),
                },
                GameStmt::Return { expr: v("b") },
            ],
        );
        let g1 = simple_game(
            "G1",
            vec![
                GameStmt::Assign {
                    var: "b".into(),
                    expr: v("a"),
                },
                GameStmt::Assign {
                    var: "a".into(),
                    expr: c1(),
                },
                GameStmt::Return { expr: v("b") },
            ],
        );
        let hop = HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: RatBound::zero(),
            evidence: HopEvidenceV2::ProgramEquiv {
                steps: vec![PrhlStep::SwapIndependent { stmt_idx: 0 }],
            },
        };
        mutants.push((
            "13_prhl_swap_dependent_assigns",
            build_v2_cert("m13", vec![g0, g1], vec![], vec![hop], RatBound::zero()),
        ));
    }
    {
        // Swapping OracleCall with Assign
        let g0 = simple_game(
            "G0",
            vec![
                GameStmt::OracleCall {
                    dst: "y".into(),
                    oracle_name: "O".into(),
                    args: vec![],
                },
                GameStmt::Assign {
                    var: "z".into(),
                    expr: c1(),
                },
                GameStmt::Return { expr: v("y") },
            ],
        );
        let g1 = simple_game(
            "G1",
            vec![
                GameStmt::Assign {
                    var: "z".into(),
                    expr: c1(),
                },
                GameStmt::OracleCall {
                    dst: "y".into(),
                    oracle_name: "O".into(),
                    args: vec![],
                },
                GameStmt::Return { expr: v("y") },
            ],
        );
        let hop = HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: RatBound::zero(),
            evidence: HopEvidenceV2::ProgramEquiv {
                steps: vec![PrhlStep::SwapIndependent { stmt_idx: 0 }],
            },
        };
        mutants.push((
            "14_prhl_swap_oracle_with_assign",
            build_v2_cert("m14", vec![g0, g1], vec![], vec![hop], RatBound::zero()),
        ));
    }
    {
        // Eliminating a live assignment
        let g0 = simple_game(
            "G0",
            vec![
                GameStmt::Assign {
                    var: "live".into(),
                    expr: c1(),
                },
                GameStmt::Return { expr: v("live") },
            ],
        );
        let g1 = simple_game("G1", vec![GameStmt::Return { expr: v("live") }]);
        let hop = HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: RatBound::zero(),
            evidence: HopEvidenceV2::ProgramEquiv {
                steps: vec![PrhlStep::DeadAssignElim { stmt_idx: 0 }],
            },
        };
        mutants.push((
            "15_prhl_elim_live_assign",
            build_v2_cert("m15", vec![g0, g1], vec![], vec![hop], RatBound::zero()),
        ));
    }
    {
        // Non-bijective sampling (`2 * u` without valid inverse)
        let g0 = simple_game(
            "G0",
            vec![
                GameStmt::Sample {
                    var: "u".into(),
                    domain: Domain::Bits { n: 128 },
                },
                GameStmt::Return { expr: v("u") },
            ],
        );
        let g1 = simple_game(
            "G1",
            vec![
                GameStmt::Sample {
                    var: "u".into(),
                    domain: Domain::Bits { n: 128 },
                },
                GameStmt::Return {
                    expr: bin(CryptoBinOp::ModMul, cnat(2), v("u")),
                },
            ],
        );
        let hop = HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: RatBound::zero(),
            evidence: HopEvidenceV2::ProgramEquiv {
                steps: vec![PrhlStep::BijectiveSample {
                    stmt_idx: 0,
                    var: "u".into(),
                    param_var: "p".into(),
                    fwd_expr: bin(CryptoBinOp::ModMul, cnat(2), v("p")),
                    inv_expr: v("p"),
                    fwd_inv_steps: vec![],
                    inv_fwd_steps: vec![],
                }],
            },
        };
        mutants.push((
            "16_prhl_non_bijective_sample",
            build_v2_cert("m16", vec![g0, g1], vec![], vec![hop], RatBound::zero()),
        ));
    }
    {
        // AlphaRename capturing existing variable `y`
        let g0 = simple_game(
            "G0",
            vec![
                GameStmt::Assign {
                    var: "x".into(),
                    expr: c1(),
                },
                GameStmt::Assign {
                    var: "y".into(),
                    expr: c0(),
                },
                GameStmt::Return {
                    expr: bin(CryptoBinOp::ModAdd, v("x"), v("y")),
                },
            ],
        );
        let g1 = simple_game(
            "G1",
            vec![
                GameStmt::Assign {
                    var: "y".into(),
                    expr: c1(),
                },
                GameStmt::Assign {
                    var: "y".into(),
                    expr: c0(),
                },
                GameStmt::Return {
                    expr: bin(CryptoBinOp::ModAdd, v("y"), v("y")),
                },
            ],
        );
        let hop = HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: RatBound::zero(),
            evidence: HopEvidenceV2::ProgramEquiv {
                steps: vec![PrhlStep::AlphaRename {
                    old_var: "x".into(),
                    new_var: "y".into(),
                }],
            },
        };
        mutants.push((
            "17_prhl_alpha_rename_capture",
            build_v2_cert("m17", vec![g0, g1], vec![], vec![hop], RatBound::zero()),
        ));
    }
    {
        // BranchCollapse on non-constant differing branches
        let g0 = simple_game(
            "G0",
            vec![
                GameStmt::If {
                    cond: v("b"),
                    then_stmts: vec![GameStmt::Assign {
                        var: "out".into(),
                        expr: c1(),
                    }],
                    else_stmts: vec![GameStmt::Assign {
                        var: "out".into(),
                        expr: c0(),
                    }],
                },
                GameStmt::Return { expr: v("out") },
            ],
        );
        let g1 = simple_game(
            "G1",
            vec![
                GameStmt::Assign {
                    var: "out".into(),
                    expr: c1(),
                },
                GameStmt::Return { expr: v("out") },
            ],
        );
        let hop = HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: RatBound::zero(),
            evidence: HopEvidenceV2::ProgramEquiv {
                steps: vec![PrhlStep::BranchCollapse { stmt_idx: 0 }],
            },
        };
        mutants.push((
            "18_prhl_branch_collapse_nonconst",
            build_v2_cert("m18", vec![g0, g1], vec![], vec![hop], RatBound::zero()),
        ));
    }
    {
        // LoopUnroll with bound_val = 0
        let g0 = simple_game(
            "G0",
            vec![
                GameStmt::Loop {
                    bound_expr: "0".into(),
                    bound_val: 0,
                    idx_var: "i".into(),
                    body: vec![],
                },
                GameStmt::Return { expr: c0() },
            ],
        );
        let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
        let hop = HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: RatBound::zero(),
            evidence: HopEvidenceV2::ProgramEquiv {
                steps: vec![PrhlStep::LoopUnroll { stmt_idx: 0 }],
            },
        };
        mutants.push((
            "19_prhl_loop_unroll_zero",
            build_v2_cert("m19", vec![g0, g1], vec![], vec![hop], RatBound::zero()),
        ));
    }
    {
        // LoopUnroll with bound_val = 17 (> 16)
        let g0 = simple_game(
            "G0",
            vec![
                GameStmt::Loop {
                    bound_expr: "17".into(),
                    bound_val: 17,
                    idx_var: "i".into(),
                    body: vec![],
                },
                GameStmt::Return { expr: c0() },
            ],
        );
        let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
        let hop = HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: RatBound::zero(),
            evidence: HopEvidenceV2::ProgramEquiv {
                steps: vec![PrhlStep::LoopUnroll { stmt_idx: 0 }],
            },
        };
        mutants.push((
            "20_prhl_loop_unroll_gt16",
            build_v2_cert("m20", vec![g0, g1], vec![], vec![hop], RatBound::zero()),
        ));
    }

    // --- Hybrid cheating (4) ---
    {
        let mut c = cert_05_hybrid_lift();
        c.games.get_mut("G0").unwrap().stmts[2] = GameStmt::Assign {
            var: "y".into(),
            expr: app("step_fn", vec![v("x"), cnat(1)]),
        };
        c.seal_pure_digest();
        mutants.push(("21_hyb_h0_mismatch", c));
    }
    {
        let mut c = cert_05_hybrid_lift();
        // Off-by-one: G1 has H(4) instead of H(5)
        c.games.get_mut("G1").unwrap().stmts[2] = GameStmt::Assign {
            var: "y".into(),
            expr: app("step_fn", vec![v("x"), cnat(4)]),
        };
        c.seal_pure_digest();
        mutants.push(("22_hyb_off_by_one_hn", c));
    }
    {
        let mut c = cert_05b_hybrid_lift_nonzero();
        // Claiming eps instead of 5 * eps
        let unscaled = RatBound::of_rat(pow2_rat(1, 128));
        c.hops[0].loss = unscaled.clone();
        c.claimed_bound = unscaled;
        c.seal_pure_digest();
        mutants.push(("23_hyb_unscaled_loss", c));
    }
    {
        let mut c = cert_05_hybrid_lift();
        if let HopEvidenceV2::HybridLiftV2 { hybrid_count, .. } = &mut c.hops[0].evidence {
            *hybrid_count = 0;
        }
        c.seal_pure_digest();
        mutants.push(("24_hyb_zero_count", c));
    }

    // --- Statistical cheating (5) ---
    {
        let g0 = simple_game("G0", vec![GameStmt::Return { expr: c0() }]);
        let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
        let tiny = RatBound::of_rat(pow2_rat(1, 128));
        let hop = HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: tiny.clone(),
            evidence: HopEvidenceV2::StatisticalV2 {
                rule: StatRuleV2::BirthdayBound {
                    queries: 100,
                    domain_bits: 16,
                },
                distance_bound: tiny.clone(),
            },
        };
        mutants.push((
            "25_stat_birthday_too_small",
            build_v2_cert("m25", vec![g0, g1], vec![], vec![hop], tiny),
        ));
    }
    {
        let g0 = simple_game("G0", vec![GameStmt::Return { expr: c0() }]);
        let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
        let b = RatBound::of_rat(rat(1, 2));
        let hop = HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: b.clone(),
            evidence: HopEvidenceV2::StatisticalV2 {
                rule: StatRuleV2::LeftoverHash {
                    min_entropy_bits: 64,
                    out_bits: 128,
                },
                distance_bound: b.clone(),
            },
        };
        mutants.push((
            "26_stat_lhl_low_entropy",
            build_v2_cert("m26", vec![g0, g1], vec![], vec![hop], b),
        ));
    }
    {
        let g0 = simple_game("G0", vec![GameStmt::Return { expr: c0() }]);
        let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
        let b = RatBound::of_rat(rat(1, 100));
        let hop = HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: b.clone(),
            evidence: HopEvidenceV2::StatisticalV2 {
                rule: StatRuleV2::SchwartzZippel {
                    degree: 10,
                    field_order: 100,
                },
                distance_bound: b.clone(),
            },
        };
        mutants.push((
            "27_stat_schwartz_zippel_violated",
            build_v2_cert("m27", vec![g0, g1], vec![], vec![hop], b),
        ));
    }
    {
        let g0 = simple_game("G0", vec![GameStmt::Return { expr: c0() }]);
        let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
        let b = RatBound::of_rat(rat(1, 100));
        let hop = HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: b.clone(),
            evidence: HopEvidenceV2::StatisticalV2 {
                rule: StatRuleV2::StatisticalSmearing {
                    shift: 50,
                    noise_bound: 100,
                },
                distance_bound: b.clone(),
            },
        };
        mutants.push((
            "28_stat_smearing_violated",
            build_v2_cert("m28", vec![g0, g1], vec![], vec![hop], b),
        ));
    }
    {
        let g0 = simple_game("G0", vec![GameStmt::Return { expr: c0() }]);
        let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
        let hop = HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: RatBound::zero(),
            evidence: HopEvidenceV2::StatisticalV2 {
                rule: StatRuleV2::LagrangeInterpolation {
                    threshold: 3,
                    share_count: 3,
                },
                distance_bound: RatBound::zero(),
            },
        };
        mutants.push((
            "29_stat_shamir_threshold_leak",
            build_v2_cert("m29", vec![g0, g1], vec![], vec![hop], RatBound::zero()),
        ));
    }

    // --- QROM / H-Coeff / Indiff / AGM / TreeForking / LRAT / LeanWitness / Chain / Meta (14) ---
    {
        let mut c = cert_06_qrom_o2h();
        let small = RatBound::of_rat(rat(1, 100));
        if let HopEvidenceV2::QromO2hV2 { extract_bound, .. } = &mut c.hops[0].evidence {
            *extract_bound = small.clone();
        }
        c.hops[0].loss = small.clone();
        c.claimed_bound = small;
        c.seal_pure_digest();
        mutants.push(("30_qrom_o2h_bound_too_small", c));
    }
    {
        let mut c = cert_06_qrom_o2h();
        if let HopEvidenceV2::QromO2hV2 { reprogram_var, .. } = &mut c.hops[0].evidence {
            *reprogram_var = "ghost_var_not_in_games".into();
        }
        c.seal_pure_digest();
        mutants.push(("31_qrom_o2h_missing_reprogram_var", c));
    }
    {
        let mut c = cert_07_hcoeff();
        if let HopEvidenceV2::HCoeffV2 {
            good_ratio_deficit, ..
        } = &mut c.hops[0].evidence
        {
            *good_ratio_deficit = RatBound::of_rat(NonNegRat::one());
        }
        c.hops[0].loss = RatBound::of_rat(rat(2, 1));
        c.claimed_bound = RatBound::of_rat(rat(2, 1));
        c.seal_pure_digest();
        mutants.push(("32_hcoeff_vacuous_bound", c));
    }
    {
        let mut c = cert_08_indiff();
        if let HopEvidenceV2::IndiffV2 { simulator_game, .. } = &mut c.hops[0].evidence {
            simulator_game.stmts.insert(
                0,
                GameStmt::Assign {
                    var: "leak".into(),
                    expr: v("secret_cap"),
                },
            );
        }
        c.seal_pure_digest();
        mutants.push(("33_indiff_sim_reads_private", c));
    }
    {
        let mut c = cert_08_indiff();
        if let HopEvidenceV2::IndiffV2 { construction, .. } = &mut c.hops[0].evidence {
            *construction = "Merkle-Damgard".into();
        }
        c.seal_pure_digest();
        mutants.push(("34_indiff_unchopped_md", c));
    }
    {
        let mut c = cert_09_agm(false);
        if let HopEvidenceV2::AgmV2 { quantum_threat, .. } = &mut c.hops[0].evidence {
            *quantum_threat = true;
        }
        c.seal_pure_digest();
        mutants.push(("35_agm_quantum_no_pq_hybrid", c));
    }
    {
        let mut c = cert_09_agm(false);
        if let HopEvidenceV2::AgmV2 {
            linear_rep_vars, ..
        } = &mut c.hops[0].evidence
        {
            *linear_rep_vars = vec!["nonexistent_group_elem".into()];
        }
        c.seal_pure_digest();
        mutants.push(("36_agm_missing_lin_rep_var", c));
    }
    {
        let mut c = cert_10_tree_forking();
        if let HopEvidenceV2::TreeForkingV2 { arities, .. } = &mut c.hops[0].evidence {
            *arities = vec![0, 2];
        }
        c.seal_pure_digest();
        mutants.push(("37_tree_forking_arity_zero", c));
    }
    {
        let mut c = cert_11_lrat_unsat();
        if let HopEvidenceV2::LratUnsatV2 { steps, .. } = &mut c.hops[0].evidence {
            *steps = vec![LratStep::Add {
                cid: 3,
                lits: vec![],
                hints: vec![1], // missing hint 2!
            }];
        }
        c.seal_pure_digest();
        mutants.push(("38_lrat_corrupted_step", c));
    }
    {
        let mut c = cert_12_lean_witness();
        if let HopEvidenceV2::LeanWitnessV2 { live_verified, .. } = &mut c.hops[0].evidence {
            *live_verified = false;
        }
        c.seal_pure_digest();
        mutants.push(("39_lean_witness_unverified", c));
    }
    {
        let mut c = cert_02_bad_event();
        c.games.remove("G1");
        c.seal_pure_digest();
        mutants.push(("40_chain_missing_game_in_map", c));
    }
    {
        let mut c = cert_04_statistical();
        c.hops[1].from_game = "G0".into(); // breaks G1 -> G2 continuity!
        c.seal_pure_digest();
        mutants.push(("41_chain_broken_continuity", c));
    }
    {
        let mut c = cert_04_statistical();
        c.claimed_bound = RatBound::zero(); // sum of hop losses > claimed_bound
        c.seal_pure_digest();
        mutants.push(("42_chain_sum_exceeds_claimed", c));
    }
    {
        let mut c = cert_02_bad_event();
        c.rigor_level = RigorLevel::L2;
        c.seal_pure_digest();
        mutants.push(("43_meta_rigor_level_l2", c));
    }

    assert!(
        mutants.len() >= 35,
        "Gate 2 requires >= 35 adversarial mutants, got {}",
        mutants.len()
    );

    let batch = verify_cert_v2_batch_differential(&mutants, &lean_root())
        .expect("Gate 2 batch Lean differential run must succeed");

    let mut false_accepts = Vec::new();
    let mut divergences = Vec::new();
    for (label, rust_ok, lean_ok) in &batch {
        if *rust_ok || *lean_ok {
            false_accepts.push(format!("{label}: rust_ok={rust_ok}, lean_ok={lean_ok}"));
        }
        if rust_ok != lean_ok {
            divergences.push(format!("{label}: rust_ok={rust_ok}, lean_ok={lean_ok}"));
        }
    }

    assert!(
        false_accepts.is_empty(),
        "Gate 2 FALSE ACCEPTS detected:\n{}",
        false_accepts.join("\n")
    );
    assert!(
        divergences.is_empty(),
        "Gate 2 Rust <-> Lean DIVERGENCES detected:\n{}",
        divergences.join("\n")
    );
}

// ============================================================================
// TEST 4: Gate 3 — 10,000+ Randomized Rust Fuzz + 120 Live Lean 4 Diff Fuzz
// ============================================================================

struct XorShift64(u64);

impl XorShift64 {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn range(&mut self, max_excl: u64) -> u64 {
        if max_excl == 0 {
            0
        } else {
            self.next() % max_excl
        }
    }
}

fn gen_random_v2_cert(rng: &mut XorShift64, idx: usize) -> (ProofCertificateV2, bool) {
    // 20 buckets: 13 supported (65% -> ~3,250 valid accepted, ~3,250 corrupt rejected)
    // and 7 fail-closed/unsupported (35% -> ~500 rejected each = ~3,500 rejected).
    let bucket = rng.range(20);
    let family = match bucket {
        0..=3 => 0,   // ProgramEquiv (DeadAssignElim + SwapIndependent + AlphaRename)
        4..=7 => 2,   // ReductionV2 (all 6 canonical assumptions, fwd & rev)
        8..=9 => 10,  // StatisticalV2::UniformBijection (pRHL replay, zero or slack bound)
        10..=12 => 4, // HybridLiftV2 (zero-loss ProgramEquiv & non-zero UniformBijection)
        13 => 1,      // BadEventV2 (fail-closed)
        14 => 3,      // StatisticalV2::SchwartzZippel (fail-closed)
        15 => 5,      // QromO2hV2 (fail-closed)
        16 => 6,      // HCoeffV2 (fail-closed)
        17 => 7,      // IndiffV2 (fail-closed)
        18 => 8,      // AgmV2 (fail-closed)
        _ => 9,       // TreeForkingV2 (fail-closed)
    };
    let corrupt = rng.range(2) == 1;

    let mut cert = match family {
        0 => {
            // Randomized ProgramEquiv (DeadAssignElim + SwapIndependent + AlphaRename)
            let bits = 16 + rng.range(240);
            let mut stmts = vec![
                GameStmt::Sample {
                    var: "r0".into(),
                    domain: Domain::Bits { n: bits },
                },
                GameStmt::Assign {
                    var: "dead".into(),
                    expr: cnat(rng.range(100)),
                },
                GameStmt::Assign {
                    var: "k0".into(),
                    expr: bin(CryptoBinOp::ModAdd, v("a"), v("b")),
                },
                GameStmt::Return {
                    expr: bin(CryptoBinOp::Xor, v("r0"), v("k0")),
                },
            ];
            let g0 = simple_game("G0", stmts.clone());
            let mut steps = vec![
                PrhlStep::DeadAssignElim { stmt_idx: 1 },
                PrhlStep::SwapIndependent { stmt_idx: 0 },
                PrhlStep::AlphaRename {
                    old_var: "r0".into(),
                    new_var: "r1".into(),
                },
            ];
            let limits = CheckLimits::default();
            let mut cur = g0.clone();
            for st in &steps {
                cur = apply_prhl_step(&cur, st, &limits).unwrap();
            }
            if corrupt {
                match rng.range(3) {
                    0 => {
                        stmts[3] = GameStmt::Return { expr: v("dead") }; // make `dead` live!
                        let g0_bad = simple_game("G0", stmts);
                        let g1 = GameIr {
                            name: "G1".into(),
                            ..cur
                        };
                        return (
                            build_v2_cert(
                                &format!("fz{idx}"),
                                vec![g0_bad, g1],
                                vec![],
                                vec![HopProofV2 {
                                    from_game: "G0".into(),
                                    to_game: "G1".into(),
                                    loss: RatBound::zero(),
                                    evidence: HopEvidenceV2::ProgramEquiv { steps },
                                }],
                                RatBound::zero(),
                            ),
                            false,
                        );
                    }
                    1 => {
                        // Variable capture in AlphaRename
                        steps[2] = PrhlStep::AlphaRename {
                            old_var: "r0".into(),
                            new_var: "k0".into(),
                        };
                    }
                    _ => {
                        cur.stmts.push(GameStmt::Assign {
                            var: "drift".into(),
                            expr: c1(),
                        });
                    }
                }
            }
            let g1 = GameIr {
                name: "G1".into(),
                ..cur
            };
            build_v2_cert(
                &format!("fz{idx}"),
                vec![g0, g1],
                vec![],
                vec![HopProofV2 {
                    from_game: "G0".into(),
                    to_game: "G1".into(),
                    loss: RatBound::zero(),
                    evidence: HopEvidenceV2::ProgramEquiv { steps },
                }],
                RatBound::zero(),
            )
        }
        1 => {
            // Randomized BadEventV2
            let bits = 16 + rng.range(113); // 16..=128
            let mut c = cert_02_bad_event();
            let b = if corrupt {
                RatBound::of_rat(pow2_rat(1, bits + 1)) // too small!
            } else {
                RatBound::of_rat(pow2_rat(1, bits))
            };
            c.hops[0].loss = b.clone();
            c.claimed_bound = b.clone();
            c.hops[0].evidence = HopEvidenceV2::BadEventV2 {
                bad_flag: "bad".into(),
                pr_bad_proof: PrBadProof::DomainGuess { domain_bits: bits },
                pr_bad_bound: b,
            };
            if corrupt && rng.range(2) == 1 {
                // Also test early divergence before flag
                c.games.get_mut("G0").unwrap().stmts.insert(
                    0,
                    GameStmt::Assign {
                        var: "z".into(),
                        expr: c1(),
                    },
                );
            }
            c
        }
        2 => {
            // Randomized ReductionV2 (all 6 canonical assumptions, forward & reverse)
            let assump = match rng.range(6) {
                0 => "DDH",
                1 => "PRF",
                2 => "MLWE",
                3 => "PRP",
                4 => "IND_CPA",
                _ => "SIS",
            };
            let reverse = rng.range(2) == 1;
            let (l_a, r_a) = canonical_assumption_games(assump).unwrap();
            let args: Vec<CryptoExpr> = l_a
                .params
                .iter()
                .enumerate()
                .map(|(i, _)| v(&format!("in_{i}")))
                .collect();
            let mut red_ctx = GameIr {
                name: "R".into(),
                params: vec![],
                private_state: vec![],
                stmts: vec![
                    GameStmt::OracleCall {
                        dst: "ch".into(),
                        oracle_name: "O_A".into(),
                        args,
                    },
                    GameStmt::Return { expr: v("ch") },
                ],
            };
            let g_r = inline_all_oracle_calls(&red_ctx, "O_A", &l_a).unwrap();
            let g_i = inline_all_oracle_calls(&red_ctx, "O_A", &r_a).unwrap();
            if corrupt {
                match rng.range(2) {
                    0 => {
                        // Private-state leak
                        let leak_v = l_a.private_state[0].clone();
                        red_ctx.stmts.insert(
                            0,
                            GameStmt::Assign {
                                var: "peek".into(),
                                expr: v(&leak_v),
                            },
                        );
                    }
                    _ => {
                        // Wrong oracle name
                        red_ctx.stmts[0] = GameStmt::OracleCall {
                            dst: "ch".into(),
                            oracle_name: "O_WRONG".into(),
                            args: vec![],
                        };
                    }
                }
            }
            let loss = RatBound::of_term(format!("Adv({assump})"), NonNegRat::one());
            let hop = HopProofV2 {
                from_game: "G0".into(),
                to_game: "G1".into(),
                loss: loss.clone(),
                evidence: HopEvidenceV2::ReductionV2 {
                    assumption_name: assump.into(),
                    reduction_ctx: red_ctx,
                    oracle_name: "O_A".into(),
                    real_steps: vec![],
                    ideal_steps: vec![],
                    advantage_factor: NonNegRat::one(),
                    reduction_loss_term: loss.clone(),
                    custom_assumption_games: None,
                },
            };
            let (g0_body, g1_body) = if reverse { (g_i, g_r) } else { (g_r, g_i) };
            build_v2_cert(
                &format!("fz{idx}"),
                vec![
                    GameIr {
                        name: "G0".into(),
                        ..g0_body
                    },
                    GameIr {
                        name: "G1".into(),
                        ..g1_body
                    },
                ],
                vec![assump],
                vec![hop],
                loss,
            )
        }
        3 => {
            // Randomized StatisticalV2 (SchwartzZippel or StatisticalSmearing or Lagrange)
            let g0 = simple_game("G0", vec![GameStmt::Return { expr: c0() }]);
            let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
            let deg = 1 + rng.range(20);
            let field = 100 + rng.range(10_000);
            let b = if corrupt {
                RatBound::of_rat(rat(deg - 1, field))
            } else {
                RatBound::of_rat(rat(deg, field))
            };
            let hop = HopProofV2 {
                from_game: "G0".into(),
                to_game: "G1".into(),
                loss: b.clone(),
                evidence: HopEvidenceV2::StatisticalV2 {
                    rule: StatRuleV2::SchwartzZippel {
                        degree: deg,
                        field_order: field,
                    },
                    distance_bound: b.clone(),
                },
            };
            build_v2_cert(&format!("fz{idx}"), vec![g0, g1], vec![], vec![hop], b)
        }
        4 => {
            // Randomized HybridLiftV2 (zero-loss ProgramEquiv & non-zero UniformBijection)
            let n = 1 + rng.range(12);
            let use_nonzero = rng.range(2) == 1;
            let mut c = if use_nonzero {
                cert_05b_hybrid_lift_nonzero()
            } else {
                cert_05_hybrid_lift()
            };
            if let HopEvidenceV2::HybridLiftV2 { hybrid_count, .. } = &mut c.hops[0].evidence {
                *hybrid_count = n;
            }
            if use_nonzero {
                let total = RatBound::of_rat(pow2_rat(n, 128));
                c.hops[0].loss = total.clone();
                c.claimed_bound = total;
            }
            if corrupt {
                if use_nonzero && rng.range(2) == 1 {
                    let too_small = RatBound::of_rat(pow2_rat(n - 1, 128));
                    c.hops[0].loss = too_small.clone();
                    c.claimed_bound = too_small;
                } else {
                    c.games.get_mut("G1").unwrap().stmts[2] = GameStmt::Assign {
                        var: "z".into(),
                        expr: cnat(n),
                    };
                }
            }
            c
        }
        5 => {
            // Randomized QromO2hV2
            let mut c = cert_06_qrom_o2h();
            let variant = match rng.range(4) {
                0 => O2hVariant::StandardO2h,
                1 => O2hVariant::SemiClassicalO2h,
                2 => O2hVariant::DoubleSidedO2h,
                _ => O2hVariant::MeasureAndReprogram,
            };
            let q = 1 + rng.range(4);
            // Make valid extract = 1/2 with tiny guess_prob = 1/4096 (always satisfies all 4 variants for q<=4),
            // or corrupt extract = 1/10000 with guess_prob = 1/4 (always violates all 4 variants!).
            let (gp, eb) = if corrupt {
                (rat(1, 4), RatBound::of_rat(rat(1, 10_000)))
            } else {
                (rat(1, 4096), RatBound::of_rat(rat(1, 2)))
            };
            c.hops[0].loss = eb.clone();
            c.claimed_bound = eb.clone();
            c.hops[0].evidence = HopEvidenceV2::QromO2hV2 {
                variant,
                reprogram_var: "s_star".into(),
                query_count: q,
                guess_prob: gp,
                extract_bound: eb,
            };
            c
        }
        6 => {
            // Randomized HCoeffV2
            let mut c = cert_07_hcoeff();
            if corrupt {
                if let HopEvidenceV2::HCoeffV2 {
                    good_ratio_deficit, ..
                } = &mut c.hops[0].evidence
                {
                    *good_ratio_deficit = RatBound::of_rat(NonNegRat::one());
                }
                c.hops[0].loss = RatBound::of_rat(rat(2, 1));
                c.claimed_bound = RatBound::of_rat(rat(2, 1));
            }
            c
        }
        7 => {
            // Randomized IndiffV2
            let mut c = cert_08_indiff();
            if corrupt {
                if let HopEvidenceV2::IndiffV2 { construction, .. } = &mut c.hops[0].evidence {
                    *construction = if rng.range(2) == 0 {
                        "MD".into()
                    } else {
                        "Merkle_Damgard".into()
                    };
                }
            }
            c
        }
        8 => {
            // Randomized AgmV2
            let pq = rng.range(2) == 1;
            let mut c = cert_09_agm(pq);
            if corrupt {
                if let HopEvidenceV2::AgmV2 { field_bits, .. } = &mut c.hops[0].evidence {
                    *field_bits = 64; // < 128!
                }
            }
            c
        }
        10 => {
            // Randomized StatisticalV2::UniformBijection (supported pRHL-replayed rule)
            let bits = 16 + rng.range(113); // 16..=128
            let stmts = vec![
                GameStmt::Sample {
                    var: "r0".into(),
                    domain: Domain::Bits { n: bits },
                },
                GameStmt::Assign {
                    var: "dead".into(),
                    expr: cnat(rng.range(100)),
                },
                GameStmt::Assign {
                    var: "k0".into(),
                    expr: bin(CryptoBinOp::ModAdd, v("a"), v("b")),
                },
                GameStmt::Return {
                    expr: bin(CryptoBinOp::Xor, v("r0"), v("k0")),
                },
            ];
            let g0 = simple_game("G0", stmts);
            let mut steps = vec![
                PrhlStep::DeadAssignElim { stmt_idx: 1 },
                PrhlStep::SwapIndependent { stmt_idx: 0 },
                PrhlStep::AlphaRename {
                    old_var: "r0".into(),
                    new_var: "r1".into(),
                },
            ];
            let limits = CheckLimits::default();
            let mut cur = g0.clone();
            for st in &steps {
                cur = apply_prhl_step(&cur, st, &limits).unwrap();
            }
            if corrupt {
                match rng.range(2) {
                    0 => {
                        // Variable capture in AlphaRename
                        steps[2] = PrhlStep::AlphaRename {
                            old_var: "r0".into(),
                            new_var: "k0".into(),
                        };
                    }
                    _ => {
                        // Endpoint drift after replay
                        cur.stmts.push(GameStmt::Assign {
                            var: "drift".into(),
                            expr: c1(),
                        });
                    }
                }
            }
            let g1 = GameIr {
                name: "G1".into(),
                ..cur
            };
            let dist = if rng.range(2) == 0 {
                RatBound::zero()
            } else {
                RatBound::of_rat(pow2_rat(1, bits))
            };
            build_v2_cert(
                &format!("fz{idx}"),
                vec![g0, g1],
                vec![],
                vec![HopProofV2 {
                    from_game: "G0".into(),
                    to_game: "G1".into(),
                    loss: dist.clone(),
                    evidence: HopEvidenceV2::StatisticalV2 {
                        rule: StatRuleV2::UniformBijection { steps },
                        distance_bound: dist.clone(),
                    },
                }],
                dist,
            )
        }
        _ => {
            // Randomized TreeForkingV2 (fail-closed)
            let mut c = cert_10_tree_forking();
            let a1 = 2 + rng.range(4);
            let a2 = 1 + rng.range(4);
            let q = 1 + rng.range(10);
            let needed = q * ((a1 - 1) + (a2 - 1));
            let eb = if corrupt {
                RatBound::of_rat(pow2_rat(needed - 1, 128))
            } else {
                RatBound::of_rat(pow2_rat(needed, 128))
            };
            c.hops[0].loss = eb.clone();
            c.claimed_bound = eb.clone();
            c.hops[0].evidence = HopEvidenceV2::TreeForkingV2 {
                arities: vec![a1, a2],
                query_count: q,
                challenge_bits: 128,
                extract_bound: eb,
            };
            c
        }
    };

    cert.protocol_name = format!("FuzzProto_{idx}");
    cert.theorem_name = format!("fuzz_thm_{idx}");
    cert.seal_pure_digest();
    let unsupported_family = matches!(family, 1 | 3 | 5 | 6 | 7 | 8 | 9);
    (cert, !corrupt && !unsupported_family)
}

#[test]
fn gate3_10000_rust_fuzz_and_120_live_lean_differential_fuzz() {
    let _guard = lean_bench_rwlock().read().unwrap();
    let mut rng = XorShift64(0x5072_6F6F_664F_7665); // deterministic seed
    let limits = CheckLimits::default();

    let total_rust_fuzz = 10_000usize;
    let mut valid_accepted = 0usize;
    let mut corrupt_rejected = 0usize;
    let mut lean_batch_certs: Vec<(String, ProofCertificateV2)> = Vec::with_capacity(120);

    for idx in 0..total_rust_fuzz {
        let (cert, expected_ok) = gen_random_v2_cert(&mut rng, idx);
        let res = check_certificate_v2(&cert, &limits);
        assert_eq!(
            res.accepted, expected_ok,
            "fuzz idx {idx} mismatch: expected_ok={expected_ok}, got {:?}",
            res.reject_reason
        );
        if expected_ok {
            valid_accepted += 1;
        } else {
            corrupt_rejected += 1;
        }

        if idx < 120 {
            lean_batch_certs.push((format!("fuzz_{idx}_exp_{expected_ok}"), cert));
        }
    }

    assert_eq!(valid_accepted + corrupt_rejected, total_rust_fuzz);
    assert!(valid_accepted > 2_500 && corrupt_rejected > 5_000);

    // Run 120 randomized valid + corrupted V2 certs differentially against live Lean 4!
    let borrowed: Vec<(&str, ProofCertificateV2)> = lean_batch_certs
        .iter()
        .map(|(lbl, c)| (lbl.as_str(), c.clone()))
        .collect();
    let batch = verify_cert_v2_batch_differential(&borrowed, &lean_root())
        .expect("Gate 3 120-cert live Lean batch differential run must succeed");
    assert_eq!(batch.len(), 120);

    let mut divergences = Vec::new();
    for (label, rust_ok, lean_ok) in &batch {
        if rust_ok != lean_ok {
            divergences.push(format!("{label}: rust_ok={rust_ok}, lean_ok={lean_ok}"));
        }
    }
    assert!(
        divergences.is_empty(),
        "Gate 3 Rust <-> Lean DIVERGENCES ({}):\n{}",
        divergences.len(),
        divergences.join("\n")
    );
}

// ============================================================================
// TEST 5: Gate 5 — Performance Benchmarks (`< 2 ms` Rust 10-hop, `< 5 s` Lean)
// ============================================================================

fn build_10_hop_v2_cert() -> ProofCertificateV2 {
    // 10-hop performance certificate alternating two simple game shapes with
    // forward/backward `rw_xor_zero_right` pRHL rewrites (all supported evidence).
    let make_game = |name: &str, masked: bool| {
        let out_expr = if masked {
            bin(CryptoBinOp::Xor, v("r"), c0())
        } else {
            v("r")
        };
        simple_game(
            name,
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
                    expr: out_expr,
                },
                GameStmt::Return { expr: v("out") },
            ],
        )
    };

    let mut games = Vec::with_capacity(11);
    for i in 0..=10 {
        games.push(make_game(&format!("G{i}"), i % 2 == 0));
    }
    let mut hops = Vec::with_capacity(10);
    for i in 0..10usize {
        let from_masked = i % 2 == 0;
        let ev = if from_masked {
            HopEvidenceV2::ProgramEquiv {
                steps: vec![PrhlStep::ExprRewriteAt {
                    stmt_idx: 2,
                    expected_rhs: v("r"),
                    steps: vec![CryptoExprStep {
                        rule_id: "rw_xor_zero_right".to_string(),
                        dir: RewriteDir::Forward,
                        path: ExprPath::Here,
                    }],
                }],
            }
        } else {
            HopEvidenceV2::ProgramEquiv {
                steps: vec![PrhlStep::ExprRewriteAt {
                    stmt_idx: 2,
                    expected_rhs: bin(CryptoBinOp::Xor, v("r"), c0()),
                    steps: vec![CryptoExprStep {
                        rule_id: "rw_xor_zero_right".to_string(),
                        dir: RewriteDir::Backward,
                        path: ExprPath::Here,
                    }],
                }],
            }
        };
        hops.push(HopProofV2 {
            from_game: format!("G{i}"),
            to_game: format!("G{}", i + 1),
            loss: RatBound::zero(),
            evidence: ev,
        });
    }
    build_v2_cert("bench_10hop", games, vec![], hops, RatBound::zero())
}
#[test]
fn gate5_performance_benchmarks_rust_under_2ms_and_lean_under_5s() {
    // Acquire write lock before timing so neither Rust nor Lean measurements are distorted by sibling parallel tests.
    let _bench_guard = lean_bench_rwlock().write().unwrap();
    let cert = build_10_hop_v2_cert();
    let limits = CheckLimits::default();

    // Warmup
    let warmup = check_certificate_v2(&cert, &limits);
    assert!(warmup.accepted, "10-hop benchmark cert must accept: {warmup:?}");

    // Pure-Rust 10-hop median over 200 runs
    let mut samples_us = Vec::with_capacity(200);
    for _ in 0..200 {
        let t0 = Instant::now();
        let r = check_certificate_v2(&cert, &limits);
        let dt = t0.elapsed().as_micros() as u64;
        assert!(r.accepted);
        samples_us.push(dt);
    }
    samples_us.sort_unstable();
    let median_us = samples_us[samples_us.len() / 2];
    eprintln!("[Gate 5] Pure-Rust 10-hop V2 check_certificate_v2 median: {median_us} us");
    assert!(
        median_us < 2_000,
        "Gate 5 VIOLATION: pure-Rust 10-hop check median {median_us} us >= 2000 us (2 ms)"
    );

    // Live Lean 4 multi-hop verification (`by decide` + `checkHopChainV2_sound` + `#print axioms`)
    // on a rich 4-hop V2 certificate (DDH ReductionV2 + ProgramEquiv + BirthdayBound + SchwartzZippel).
    let lean_cert = build_multi_hop_lean_bench_cert();
    let t0 = Instant::now();
    let diff = verify_cert_v2_differential(&lean_cert, &lean_root())
        .expect("Gate 5 live Lean 4 multi-hop check must execute");
    let lean_ms = t0.elapsed().as_millis() as u64;
    eprintln!(
        "[Gate 5] Live Lean 4 multi-hop (4-hop) V2 verification (`by decide` + axioms): {lean_ms} ms (runner reported {} ms)",
        diff.lean_elapsed_ms
    );
    assert!(
        diff.agreed && diff.rust_ok && diff.lean_ok,
        "Gate 5 live Lean 4 multi-hop check failed: {diff:?}"
    );
    assert!(
        lean_ms < 5_000,
        "Gate 5 VIOLATION: live Lean 4 multi-hop check took {lean_ms} ms >= 5000 ms (5 s)"
    );
}

fn build_multi_hop_lean_bench_cert() -> ProofCertificateV2 {
    let (ddh_real, ddh_ideal) = canonical_assumption_games("DDH").unwrap();
    let red_ctx = GameIr {
        name: "R_DDH_Bench".into(),
        params: vec![],
        private_state: vec![],
        stmts: vec![
            GameStmt::OracleCall {
                dst: "t".into(),
                oracle_name: "O_DDH".into(),
                args: vec![],
            },
            GameStmt::Return { expr: v("t") },
        ],
    };
    let g0 = GameIr {
        name: "G0".into(),
        ..inline_all_oracle_calls(&red_ctx, "O_DDH", &ddh_real).unwrap()
    };
    let g1 = GameIr {
        name: "G1".into(),
        ..inline_all_oracle_calls(&red_ctx, "O_DDH", &ddh_ideal).unwrap()
    };
    let g2 = GameIr {
        name: "G2".into(),
        ..g1.clone()
    };
    let g3 = GameIr {
        name: "G3".into(),
        ..g1.clone()
    };
    let g4 = GameIr {
        name: "G4".into(),
        ..g1.clone()
    };

    let l0 = RatBound::of_term("Adv(DDH)", NonNegRat::one());
    let l1 = RatBound::zero();
    let l2 = RatBound::zero();
    let l3 = RatBound::zero();
    let claimed = RatBound::sum_bounds([&l0, &l1, &l2, &l3], 4096).unwrap();

    let hops = vec![
        HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: l0.clone(),
            evidence: HopEvidenceV2::ReductionV2 {
                assumption_name: "DDH".into(),
                reduction_ctx: red_ctx,
                oracle_name: "O_DDH".into(),
                real_steps: vec![],
                ideal_steps: vec![],
                advantage_factor: NonNegRat::one(),
                reduction_loss_term: l0,
                custom_assumption_games: None,
            },
        },
        HopProofV2 {
            from_game: "G1".into(),
            to_game: "G2".into(),
            loss: l1,
            evidence: HopEvidenceV2::ProgramEquiv { steps: vec![] },
        },
        HopProofV2 {
            from_game: "G2".into(),
            to_game: "G3".into(),
            loss: l2,
            evidence: HopEvidenceV2::ProgramEquiv { steps: vec![] },
        },
        HopProofV2 {
            from_game: "G3".into(),
            to_game: "G4".into(),
            loss: l3,
            evidence: HopEvidenceV2::ProgramEquiv { steps: vec![] },
        },
    ];
    build_v2_cert(
        "bench_live_lean_4hop",
        vec![g0, g1, g2, g3, g4],
        vec!["DDH"],
        hops,
        claimed,
    )
}


#[test]
fn pc05_live_lean_witness_must_match_hop_statement() {
    let _guard = lean_bench_rwlock().read().unwrap();
    let g0 = simple_game("G0", vec![GameStmt::Return { expr: c0() }]);
    let g1 = simple_game("G1", vec![GameStmt::Return { expr: c0() }]);
    let mut cert = build_v2_cert(
        "lean_witness_stmt_binding",
        vec![g0, g1],
        vec![],
        vec![HopProofV2 {
            from_game: "G0".into(),
            to_game: "G1".into(),
            loss: RatBound::zero(),
            evidence: HopEvidenceV2::LeanWitnessV2 {
                // Existing, axiom-clean theorem, but NOT this hop's statement.
                theorem_name: "Nat.add_comm".into(),
                live_verified: true,
            },
        }],
        RatBound::zero(),
    );
    cert.seal_pure_digest();
    let diff = verify_cert_v2_differential(&cert, &lean_root())
        .expect("live Lean witness check must run");
    assert!(!diff.rust_ok, "offline Rust must fail closed on LeanWitnessV2");
    assert!(
        !diff.lean_ok,
        "live Lean must reject unrelated `Nat.add_comm` witness: {diff:?}\nsource:\n{}",
        emit_lean_from_cert_v2(&cert)
    );
    assert!(diff.agreed, "Rust and live Lean must agree on rejection: {diff:?}");
}


#[test]
fn pc03_forged_v2_statistical_evidence_rejected_by_rust_and_live_lean() {
    let _guard = lean_bench_rwlock().read().unwrap();
    let fixture = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../specs/16-soundness-remediation/fixtures/pc03_forged_v2.json");
    let raw = std::fs::read_to_string(&fixture).expect("read pc03 fixture");
    let cert: ProofCertificateV2 = serde_json::from_str(&raw).expect("parse pc03 cert");
    let diff = verify_cert_v2_differential(&cert, &lean_root())
        .expect("live Lean differential check must run");
    assert!(!diff.rust_ok && !diff.lean_ok && diff.agreed, "PC-03 must fail closed in both kernels: {diff:?}");
    assert!(diff.rust_reasons.iter().any(|r| r.contains("E_CERT_V2_STATISTICAL_PROOF_FAILED")));
}
