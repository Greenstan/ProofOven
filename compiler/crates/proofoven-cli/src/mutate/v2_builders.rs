use proofoven_certcheck::{
    canonical_assumption_games, inline_all_oracle_calls, CryptoBinOp, CryptoConst, CryptoExpr,
    Domain, GameIr, GameStmt, HopEvidenceV2, HopProofV2, NonNegRat, PrBadProof,
    ProofCertificateV2, RatBound, RigorLevel,
};
use std::collections::BTreeMap;

pub(super) fn v2_var(s: &str) -> CryptoExpr {
    CryptoExpr::Var(s.to_string())
}

pub(super) fn v2_c0() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::Zero)
}

pub(super) fn v2_c1() -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::One)
}

pub(super) fn v2_cnat(n: u64) -> CryptoExpr {
    CryptoExpr::Const(CryptoConst::Nat(n))
}

pub(super) fn v2_bin(op: CryptoBinOp, l: CryptoExpr, r: CryptoExpr) -> CryptoExpr {
    CryptoExpr::BinOp(op, Box::new(l), Box::new(r))
}

pub(super) fn v2_app(f: &str, args: Vec<CryptoExpr>) -> CryptoExpr {
    CryptoExpr::App(f.to_string(), args)
}

pub(super) fn v2_pow2_rat(num: u64, bits: u64) -> NonNegRat {
    let mut base = NonNegRat::from_u64_ratio(1, 2).unwrap_or_else(|_| NonNegRat::zero());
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
    NonNegRat::from_u64(num).mul_exact(&acc)
}

pub(super) fn v2_simple_game(name: &str, stmts: Vec<GameStmt>) -> GameIr {
    GameIr {
        name: name.to_string(),
        params: Vec::new(),
        private_state: Vec::new(),
        stmts,
    }
}

pub(super) fn build_v2_mutant_cert(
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
        protocol_name: "V2MutantTarget".to_string(),
        theorem_name: "v2_mutant_security".to_string(),
        typed_ir_blake3: "a".repeat(64),
        proof_pure_digest: String::new(),
        claim_start,
        claim_end,
        games: game_map,
        declared_assumptions: assumptions.into_iter().map(String::from).collect(),
        claimed_bound,
        hops,
        axioms: vec!["propext".to_string(), "Classical.choice".to_string()],
        lrat_proofs: Vec::new(),
    };
    cert.seal_pure_digest();
    cert
}

pub(super) fn make_v2_valid_ddh_reduction_cert() -> ProofCertificateV2 {
    let empty_game = |name: &str| v2_simple_game(name, Vec::new());
    let (ddh_real, ddh_ideal) = canonical_assumption_games("DDH")
        .unwrap_or_else(|| (empty_game("DDH_real"), empty_game("DDH_ideal")));
    let reduction_ctx = GameIr {
        name: "R_DDH".to_string(),
        params: Vec::new(),
        private_state: Vec::new(),
        stmts: vec![
            GameStmt::OracleCall {
                dst: "t".to_string(),
                oracle_name: "O_DDH".to_string(),
                args: Vec::new(),
            },
            GameStmt::AdvCall {
                dst: "out".to_string(),
                adv_id: "A".to_string(),
                args: vec![v2_var("t")],
                read_state: Vec::new(),
                write_state: Vec::new(),
            },
            GameStmt::Return { expr: v2_var("out") },
        ],
    };
    let g0_inlined = inline_all_oracle_calls(&reduction_ctx, "O_DDH", &ddh_real)
        .unwrap_or_else(|_| empty_game("G0"));
    let g1_inlined = inline_all_oracle_calls(&reduction_ctx, "O_DDH", &ddh_ideal)
        .unwrap_or_else(|_| empty_game("G1"));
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
            real_steps: Vec::new(),
            ideal_steps: Vec::new(),
            advantage_factor: NonNegRat::one(),
            reduction_loss_term: loss.clone(),
            custom_assumption_games: None,
        },
    };
    build_v2_mutant_cert(vec![g0, g1], vec!["DDH"], vec![hop], loss)
}

pub(super) fn make_v2_valid_bad_event_cert() -> ProofCertificateV2 {
    let g0 = v2_simple_game(
        "G0",
        vec![
            GameStmt::Sample {
                var: "r".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::If {
                cond: v2_app("eq", vec![v2_var("r"), v2_c0()]),
                then_stmts: vec![
                    GameStmt::SetFlag {
                        bad_flag: "bad".to_string(),
                    },
                    GameStmt::Assign {
                        var: "out".to_string(),
                        expr: v2_c1(),
                    },
                ],
                else_stmts: vec![GameStmt::Assign {
                    var: "out".to_string(),
                    expr: v2_c0(),
                }],
            },
            GameStmt::Return { expr: v2_var("out") },
        ],
    );
    let g1 = v2_simple_game(
        "G1",
        vec![
            GameStmt::Sample {
                var: "r".to_string(),
                domain: Domain::Bits { n: 128 },
            },
            GameStmt::If {
                cond: v2_app("eq", vec![v2_var("r"), v2_c0()]),
                then_stmts: vec![
                    GameStmt::SetFlag {
                        bad_flag: "bad".to_string(),
                    },
                    GameStmt::Assign {
                        var: "out".to_string(),
                        expr: v2_c0(),
                    },
                ],
                else_stmts: vec![GameStmt::Assign {
                    var: "out".to_string(),
                    expr: v2_c0(),
                }],
            },
            GameStmt::Return { expr: v2_var("out") },
        ],
    );
    let bound = RatBound::of_rat(v2_pow2_rat(1, 128));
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
    build_v2_mutant_cert(vec![g0, g1], vec![], vec![hop], bound)
}

pub(super) fn make_v2_valid_hybrid_cert() -> ProofCertificateV2 {
    let make_h = |name: &str, idx_expr: CryptoExpr| {
        v2_simple_game(
            name,
            vec![
                GameStmt::Sample {
                    var: "x".to_string(),
                    domain: Domain::Bits { n: 128 },
                },
                GameStmt::SetFlag {
                    bad_flag: "bad_hyb".to_string(),
                },
                GameStmt::Assign {
                    var: "y".to_string(),
                    expr: v2_app("step_fn", vec![v2_var("x"), idx_expr]),
                },
                GameStmt::Return { expr: v2_var("y") },
            ],
        )
    };
    let g0 = make_h("G0", v2_cnat(0));
    let g1 = make_h("G1", v2_cnat(5));
    let template = make_h("H_i", v2_var("i"));
    let step_loss = RatBound::of_rat(v2_pow2_rat(1, 128));
    let total_loss = RatBound::of_rat(v2_pow2_rat(5, 128));
    let hop = HopProofV2 {
        from_game: "G0".to_string(),
        to_game: "G1".to_string(),
        loss: total_loss.clone(),
        evidence: HopEvidenceV2::HybridLiftV2 {
            index_var: "i".to_string(),
            hybrid_count: 5,
            template,
            start_steps: Vec::new(),
            end_steps: Vec::new(),
            step_loss: step_loss.clone(),
            step_evidence: Box::new(HopEvidenceV2::BadEventV2 {
                bad_flag: "bad_hyb".to_string(),
                pr_bad_proof: PrBadProof::DomainGuess { domain_bits: 128 },
                pr_bad_bound: step_loss,
            }),
        },
    };
    build_v2_mutant_cert(vec![g0, g1], vec![], vec![hop], total_loss)
}
