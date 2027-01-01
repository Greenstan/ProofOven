use crate::crypto_expr::{CryptoBinOp, CryptoConst, CryptoExpr};
use crate::game_ir::{Domain, GameIr, GameStmt, PrhlStep};
use crate::rat::NonNegRat;
use serde::{Deserialize, Serialize};

/// Machine-checkable statistical / information-theoretic distance rule for `StatisticalV2`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum StatRuleV2 {
    UniformBijection {
        steps: Vec<PrhlStep>,
    },
    BirthdayBound {
        queries: u64,
        domain_bits: u64,
    },
    FailureUnionBound {
        count: u64,
        per_step: NonNegRat,
    },
    LeftoverHash {
        min_entropy_bits: u64,
        out_bits: u64,
    },
    SchwartzZippel {
        degree: u64,
        field_order: u64,
    },
    StatisticalSmearing {
        shift: u64,
        noise_bound: u64,
    },
    LagrangeInterpolation {
        threshold: u64,
        share_count: u64,
    },
}

pub(super) fn var_e(name: &str) -> CryptoExpr {
    CryptoExpr::Var(name.to_string())
}

pub(super) fn bin_e(op: CryptoBinOp, l: CryptoExpr, r: CryptoExpr) -> CryptoExpr {
    CryptoExpr::BinOp(op, Box::new(l), Box::new(r))
}

fn app_e(f: &str, args: Vec<CryptoExpr>) -> CryptoExpr {
    CryptoExpr::App(f.to_string(), args)
}

/// Canonical `(L_A, R_A)` assumption game pairs mirroring `ProofOven.Kernel.HopProofV2` 1-to-1.
pub fn canonical_assumption_games(name: &str) -> Option<(GameIr, GameIr)> {
    match name {
        "DDH" | "DDH(G)" => {
            let dom = Domain::Group {
                name: "G".to_string(),
                order_bits: 256,
            };
            let left = GameIr {
                name: "DDH_real".to_string(),
                params: vec![],
                private_state: vec!["a".to_string(), "b".to_string()],
                stmts: vec![
                    GameStmt::Sample {
                        var: "a".to_string(),
                        domain: dom.clone(),
                    },
                    GameStmt::Sample {
                        var: "b".to_string(),
                        domain: dom.clone(),
                    },
                    GameStmt::Assign {
                        var: "ga".to_string(),
                        expr: bin_e(
                            CryptoBinOp::Gexp,
                            CryptoExpr::Const(CryptoConst::Sym("g".to_string())),
                            var_e("a"),
                        ),
                    },
                    GameStmt::Assign {
                        var: "gb".to_string(),
                        expr: bin_e(
                            CryptoBinOp::Gexp,
                            CryptoExpr::Const(CryptoConst::Sym("g".to_string())),
                            var_e("b"),
                        ),
                    },
                    GameStmt::Assign {
                        var: "gab".to_string(),
                        expr: bin_e(
                            CryptoBinOp::Gexp,
                            CryptoExpr::Const(CryptoConst::Sym("g".to_string())),
                            bin_e(CryptoBinOp::ModMul, var_e("a"), var_e("b")),
                        ),
                    },
                    GameStmt::Return {
                        expr: app_e("tuple3", vec![var_e("ga"), var_e("gb"), var_e("gab")]),
                    },
                ],
            };
            let right = GameIr {
                name: "DDH_ideal".to_string(),
                params: vec![],
                private_state: vec!["a".to_string(), "b".to_string(), "c".to_string()],
                stmts: vec![
                    GameStmt::Sample {
                        var: "a".to_string(),
                        domain: dom.clone(),
                    },
                    GameStmt::Sample {
                        var: "b".to_string(),
                        domain: dom.clone(),
                    },
                    GameStmt::Sample {
                        var: "c".to_string(),
                        domain: dom,
                    },
                    GameStmt::Assign {
                        var: "ga".to_string(),
                        expr: bin_e(
                            CryptoBinOp::Gexp,
                            CryptoExpr::Const(CryptoConst::Sym("g".to_string())),
                            var_e("a"),
                        ),
                    },
                    GameStmt::Assign {
                        var: "gb".to_string(),
                        expr: bin_e(
                            CryptoBinOp::Gexp,
                            CryptoExpr::Const(CryptoConst::Sym("g".to_string())),
                            var_e("b"),
                        ),
                    },
                    GameStmt::Assign {
                        var: "gc".to_string(),
                        expr: bin_e(
                            CryptoBinOp::Gexp,
                            CryptoExpr::Const(CryptoConst::Sym("g".to_string())),
                            var_e("c"),
                        ),
                    },
                    GameStmt::Return {
                        expr: app_e("tuple3", vec![var_e("ga"), var_e("gb"), var_e("gc")]),
                    },
                ],
            };
            Some((left, right))
        }
        "PRF" | "PRF(F)" => {
            let left = GameIr {
                name: "PRF_real".to_string(),
                params: vec!["x".to_string()],
                private_state: vec!["prf_k".to_string()],
                stmts: vec![
                    GameStmt::Assign {
                        var: "y".to_string(),
                        expr: app_e("PRF", vec![var_e("prf_k"), var_e("x")]),
                    },
                    GameStmt::Return { expr: var_e("y") },
                ],
            };
            let right = GameIr {
                name: "PRF_ideal".to_string(),
                params: vec!["x".to_string()],
                private_state: vec!["rf_tbl".to_string()],
                stmts: vec![
                    GameStmt::Sample {
                        var: "y".to_string(),
                        domain: Domain::Bits { n: 128 },
                    },
                    GameStmt::Return { expr: var_e("y") },
                ],
            };
            Some((left, right))
        }
        "PRP" | "PRP(E)" => {
            let left = GameIr {
                name: "PRP_real".to_string(),
                params: vec!["x".to_string()],
                private_state: vec!["prp_k".to_string()],
                stmts: vec![
                    GameStmt::Assign {
                        var: "y".to_string(),
                        expr: app_e("PRP", vec![var_e("prp_k"), var_e("x")]),
                    },
                    GameStmt::Return { expr: var_e("y") },
                ],
            };
            let right = GameIr {
                name: "PRP_ideal".to_string(),
                params: vec!["x".to_string()],
                private_state: vec!["rp_tbl".to_string()],
                stmts: vec![
                    GameStmt::Sample {
                        var: "y".to_string(),
                        domain: Domain::Bits { n: 128 },
                    },
                    GameStmt::Return { expr: var_e("y") },
                ],
            };
            Some((left, right))
        }
        "IND_CPA" => {
            let left = GameIr {
                name: "IND_CPA_left".to_string(),
                params: vec!["m0".to_string(), "m1".to_string()],
                private_state: vec!["cpa_sk".to_string()],
                stmts: vec![
                    GameStmt::Assign {
                        var: "ct".to_string(),
                        expr: app_e("Enc", vec![var_e("cpa_sk"), var_e("m0")]),
                    },
                    GameStmt::Return { expr: var_e("ct") },
                ],
            };
            let right = GameIr {
                name: "IND_CPA_right".to_string(),
                params: vec!["m0".to_string(), "m1".to_string()],
                private_state: vec!["cpa_sk".to_string()],
                stmts: vec![
                    GameStmt::Assign {
                        var: "ct".to_string(),
                        expr: app_e("Enc", vec![var_e("cpa_sk"), var_e("m1")]),
                    },
                    GameStmt::Return { expr: var_e("ct") },
                ],
            };
            Some((left, right))
        }
        "MLWE" | "LWE" => {
            let bits256 = Domain::Bits { n: 256 };
            let left = GameIr {
                name: "MLWE_real".to_string(),
                params: vec![],
                private_state: vec!["mlwe_s".to_string(), "mlwe_e".to_string()],
                stmts: vec![
                    GameStmt::Sample {
                        var: "mlwe_A".to_string(),
                        domain: bits256.clone(),
                    },
                    GameStmt::Sample {
                        var: "mlwe_s".to_string(),
                        domain: bits256.clone(),
                    },
                    GameStmt::Sample {
                        var: "mlwe_e".to_string(),
                        domain: bits256.clone(),
                    },
                    GameStmt::Assign {
                        var: "mlwe_b".to_string(),
                        expr: bin_e(
                            CryptoBinOp::ModAdd,
                            bin_e(CryptoBinOp::ModMul, var_e("mlwe_A"), var_e("mlwe_s")),
                            var_e("mlwe_e"),
                        ),
                    },
                    GameStmt::Return {
                        expr: app_e("pair", vec![var_e("mlwe_A"), var_e("mlwe_b")]),
                    },
                ],
            };
            let right = GameIr {
                name: "MLWE_ideal".to_string(),
                params: vec![],
                private_state: vec!["mlwe_u".to_string()],
                stmts: vec![
                    GameStmt::Sample {
                        var: "mlwe_A".to_string(),
                        domain: bits256.clone(),
                    },
                    GameStmt::Sample {
                        var: "mlwe_u".to_string(),
                        domain: bits256,
                    },
                    GameStmt::Return {
                        expr: app_e("pair", vec![var_e("mlwe_A"), var_e("mlwe_u")]),
                    },
                ],
            };
            Some((left, right))
        }
        "SIS" | "MSIS" => {
            let left = GameIr {
                name: "SIS_real".to_string(),
                params: vec!["z".to_string()],
                private_state: vec!["sis_A".to_string()],
                stmts: vec![
                    GameStmt::Assign {
                        var: "ok".to_string(),
                        expr: app_e("SIS_Check", vec![var_e("sis_A"), var_e("z")]),
                    },
                    GameStmt::Return { expr: var_e("ok") },
                ],
            };
            let right = GameIr {
                name: "SIS_ideal".to_string(),
                params: vec!["z".to_string()],
                private_state: vec!["sis_A".to_string()],
                stmts: vec![GameStmt::Return {
                    expr: CryptoExpr::Const(CryptoConst::Zero),
                }],
            };
            Some((left, right))
        }
        _ => None,
    }
}
