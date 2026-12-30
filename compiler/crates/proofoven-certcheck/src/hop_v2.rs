//! Phase 10 V2 game-hop evidence (`HopEvidenceV2`, `HopProofV2`), canonical
//! cryptographic assumption game pairs (`canonical_assumption_games`), exact
//! `Pr[bad]` and statistical bound verifiers (`PrBadProof`, `StatRuleV2`),
//! and full zero-TCB hop validation mirroring `ProofOven.Kernel.HopProofV2` 1-to-1.

use crate::cert::{map_rat_err, CheckLimits, RejectReason};
use crate::crypto_expr::{CryptoBinOp, CryptoConst, CryptoExpr};
use crate::game_ir::{
    game_all_vars, inline_all_oracle_calls, is_identical_until_bad, replay_prhl_steps,
    subst_var_in_stmts, validate_game_limits, Domain, GameIr, GameStmt, PrhlStep, MAX_POW2_BITS,
};
use crate::hop::O2hVariant;
use crate::lrat::{check_lrat_with_limits, CnfFormula, LratStep};
use crate::rat::{NonNegRat, RatBound};
use num_bigint::BigUint;
use num_traits::One;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Exact machine-checkable proof of `Pr[bad] <= claimed` for `BadEventV2` and `HCoeffV2`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum PrBadProof {
    UnionBound {
        queries: u64,
        per_query_num: u64,
        per_query_den: u64,
    },
    BirthdayCollision {
        queries: u64,
        domain_bits: u64,
    },
    DomainGuess {
        domain_bits: u64,
    },
    FailureEvent {
        count: u64,
        failure_prob: NonNegRat,
    },
}

fn pow2_biguint(bits: u64) -> Result<BigUint, String> {
    if bits > MAX_POW2_BITS {
        return Err(format!(
            "exponent {bits} exceeds MAX_POW2_BITS ({MAX_POW2_BITS})"
        ));
    }
    Ok(BigUint::one() << (bits as usize))
}

fn birthday_min_rat(queries: u64, domain_bits: u64, max_bits: u64) -> Result<NonNegRat, String> {
    if queries < 2 {
        return Err("birthday bound queries must be >= 2".to_string());
    }
    if domain_bits == 0 || domain_bits > MAX_POW2_BITS {
        return Err(format!(
            "birthday bound domain_bits {domain_bits} must be in 1..={MAX_POW2_BITS}"
        ));
    }
    let q = BigUint::from(queries);
    let q_minus_1 = BigUint::from(queries - 1);
    let num = q * q_minus_1;
    let den = pow2_biguint(domain_bits)? << 1usize;
    NonNegRat::new_bounded(num, den, max_bits).map_err(|e| e.to_string())
}

impl PrBadProof {
    /// Verify in exact arbitrary-precision rational arithmetic that this proof
    /// establishes `min_bound <= claimed`.
    pub fn check_bound(&self, claimed: &RatBound, limits: &CheckLimits) -> Result<(), String> {
        claimed
            .check_bits(limits.max_rat_bits)
            .map_err(|e| e.to_string())?;

        let min_rat = match self {
            PrBadProof::UnionBound {
                queries,
                per_query_num,
                per_query_den,
            } => {
                if *queries == 0 {
                    return Err("UnionBound queries must be > 0".to_string());
                }
                if *per_query_den == 0 {
                    return Err("UnionBound per_query_den must be > 0".to_string());
                }
                let num = BigUint::from(*queries) * BigUint::from(*per_query_num);
                let den = BigUint::from(*per_query_den);
                NonNegRat::new_bounded(num, den, limits.max_rat_bits).map_err(|e| e.to_string())?
            }
            PrBadProof::BirthdayCollision {
                queries,
                domain_bits,
            } => birthday_min_rat(*queries, *domain_bits, limits.max_rat_bits)?,
            PrBadProof::DomainGuess { domain_bits } => {
                if *domain_bits == 0 || *domain_bits > MAX_POW2_BITS {
                    return Err(format!(
                        "DomainGuess domain_bits {domain_bits} must be in 1..={MAX_POW2_BITS}"
                    ));
                }
                let den = pow2_biguint(*domain_bits)?;
                NonNegRat::new_bounded(BigUint::one(), den, limits.max_rat_bits)
                    .map_err(|e| e.to_string())?
            }
            PrBadProof::FailureEvent {
                count,
                failure_prob,
            } => {
                if *count == 0 {
                    return Err("FailureEvent count must be > 0".to_string());
                }
                failure_prob
                    .checked_mul(&NonNegRat::from_u64(*count), limits.max_rat_bits)
                    .map_err(|e| e.to_string())?
            }
        };

        if RatBound::of_rat(min_rat.clone()).le_bound(claimed) {
            Ok(())
        } else {
            Err(format!(
                "PrBadProof minimum bound {min_rat} exceeds claimed bound {}",
                claimed.const_part
            ))
        }
    }
}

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

fn var_e(name: &str) -> CryptoExpr {
    CryptoExpr::Var(name.to_string())
}

fn bin_e(op: CryptoBinOp, l: CryptoExpr, r: CryptoExpr) -> CryptoExpr {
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

/// Phase 10 V2 game-hop evidence (EasyCrypt-grade structural verification over `GameIr`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum HopEvidenceV2 {
    ProgramEquiv {
        #[serde(default)]
        steps: Vec<PrhlStep>,
    },
    BadEventV2 {
        bad_flag: String,
        pr_bad_proof: PrBadProof,
        pr_bad_bound: RatBound,
    },
    ReductionV2 {
        assumption_name: String,
        reduction_ctx: GameIr,
        oracle_name: String,
        #[serde(default)]
        real_steps: Vec<PrhlStep>,
        #[serde(default)]
        ideal_steps: Vec<PrhlStep>,
        advantage_factor: NonNegRat,
        reduction_loss_term: RatBound,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        custom_assumption_games: Option<(GameIr, GameIr)>,
    },
    StatisticalV2 {
        rule: StatRuleV2,
        distance_bound: RatBound,
    },
    HybridLiftV2 {
        index_var: String,
        hybrid_count: u64,
        template: GameIr,
        #[serde(default)]
        start_steps: Vec<PrhlStep>,
        #[serde(default)]
        end_steps: Vec<PrhlStep>,
        step_loss: RatBound,
        step_evidence: Box<HopEvidenceV2>,
    },
    QromO2hV2 {
        variant: O2hVariant,
        reprogram_var: String,
        query_count: u64,
        guess_prob: NonNegRat,
        extract_bound: RatBound,
    },
    HCoeffV2 {
        bad_flag: String,
        bad_prob_proof: PrBadProof,
        bad_prob_bound: RatBound,
        good_ratio_deficit: RatBound,
    },
    IndiffV2 {
        construction: String,
        ideal_primitive: String,
        simulator_game: GameIr,
        #[serde(default)]
        private_vars: Vec<String>,
        query_budget: u64,
        capacity_bits: u64,
        dist_bound: RatBound,
    },
    AgmV2 {
        group_name: String,
        assumption_name: String,
        poly_degree: u64,
        field_bits: u64,
        #[serde(default)]
        linear_rep_vars: Vec<String>,
        extract_bound: RatBound,
        #[serde(default)]
        quantum_threat: bool,
    },
    TreeForkingV2 {
        #[serde(default)]
        arities: Vec<u64>,
        query_count: u64,
        challenge_bits: u64,
        extract_bound: RatBound,
    },
    LratUnsatV2 {
        cnf: CnfFormula,
        steps: Vec<LratStep>,
    },
    LeanWitnessV2 {
        theorem_name: String,
        #[serde(default)]
        live_verified: bool,
    },
}

/// A single V2 game hop referencing named `GameIr` endpoints in `ProofCertificateV2::games`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HopProofV2 {
    pub from_game: String,
    pub to_game: String,
    pub loss: RatBound,
    pub evidence: HopEvidenceV2,
}

fn is_unchopped_merkle_damgard(construction: &str) -> bool {
    let norm: String = construction
        .chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .map(|c| c.to_ascii_lowercase())
        .collect();
    let is_md = norm == "md" || norm.contains("merkledamgard");
    let has_mitigation = norm.contains("chop")
        || norm.contains("prefixfree")
        || norm.contains("hmac")
        || norm.contains("nmac")
        || norm.contains("widepipe");
    is_md && !has_mitigation
}

fn norm_disjunct_base(raw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return String::new();
    }
    let lowered = trimmed.to_ascii_lowercase();
    let no_prefix = lowered.strip_prefix("std.assump.").unwrap_or(&lowered);
    let base = no_prefix
        .split_once('(')
        .map(|(b, _)| b.trim())
        .unwrap_or(no_prefix);
    base.chars().filter(|c| c.is_ascii_alphanumeric()).collect()
}

fn is_pq_safe_family_key(key: &str) -> bool {
    matches!(
        key,
        "mlwe"
            | "rlwe"
            | "lwe"
            | "msis"
            | "sis"
            | "ringsis"
            | "mlkem"
            | "mlkem512"
            | "mlkem768"
            | "mlkem1024"
            | "kyber"
            | "kyber512"
            | "kyber768"
            | "kyber1024"
            | "mldsa"
            | "mldsa44"
            | "mldsa65"
            | "mldsa87"
            | "dilithium"
            | "dilithium2"
            | "dilithium3"
            | "dilithium5"
            | "slhdsa"
            | "slhdsa128"
            | "slhdsa192"
            | "slhdsa256"
            | "sphincs"
            | "ntru"
            | "ntcf"
            | "latticetlp"
            | "pqtlp"
            | "lweltp"
            | "mlweltp"
            | "fndsa"
            | "falcon"
    )
}

fn split_top_level_pipe(s: &str) -> Option<Vec<&str>> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => {
                if depth == 0 {
                    return None;
                }
                depth -= 1;
            }
            '|' if depth == 0 => {
                parts.push(&s[start..idx]);
                start = idx + ch.len_utf8();
            }
            _ => {}
        }
    }
    if depth != 0 {
        return None;
    }
    parts.push(&s[start..]);
    Some(parts)
}

fn is_pq_hybrid_disjunction(s: &str) -> bool {
    let Some(parts) = split_top_level_pipe(s) else {
        return false;
    };
    if parts.len() < 2 {
        return false;
    }
    let bases: Vec<String> = parts.into_iter().map(norm_disjunct_base).collect();
    if bases.iter().any(|b| b.is_empty()) {
        return false;
    }
    bases.iter().any(|b| is_pq_safe_family_key(b))
}

fn decl_guards_assumption_as_pq_hybrid(decl: &str, target: &str) -> bool {
    let t = norm_disjunct_base(target);
    let Some(parts) = split_top_level_pipe(decl) else {
        return false;
    };
    if parts.len() < 2 {
        return false;
    }
    let bases: Vec<String> = parts.into_iter().map(norm_disjunct_base).collect();
    if bases.iter().any(|b| b.is_empty()) {
        return false;
    }
    bases.iter().any(|b| b == &t) && bases.iter().any(|b| b != &t && is_pq_safe_family_key(b))
}

fn is_pq_hybrid_assumption(assumption: &str, declared: &BTreeSet<&str>) -> bool {
    is_pq_hybrid_disjunction(assumption)
        || declared
            .iter()
            .any(|a| decl_guards_assumption_as_pq_hybrid(a, assumption))
}

fn scale_rat_bound(
    bound: &RatBound,
    factor: &NonNegRat,
    max_bits: u64,
) -> Result<RatBound, RejectReason> {
    let const_part = bound
        .const_part
        .checked_mul(factor, max_bits)
        .map_err(map_rat_err)?;
    let mut terms = BTreeMap::new();
    for (k, v) in &bound.terms {
        let scaled = v.checked_mul(factor, max_bits).map_err(map_rat_err)?;
        if !scaled.is_zero() {
            terms.insert(k.clone(), scaled);
        }
    }
    Ok(RatBound { const_part, terms })
}

fn instantiate_hybrid_template(
    template: &GameIr,
    index_var: &str,
    rep: &CryptoExpr,
    suffix: &str,
) -> GameIr {
    GameIr {
        name: format!("{}_{suffix}", template.name),
        params: template.params.clone(),
        private_state: template.private_state.clone(),
        stmts: subst_var_in_stmts(&template.stmts, index_var, rep),
    }
}

fn map_inline_err(hop_index: usize, detail: String) -> RejectReason {
    if detail.starts_with("private_state_leak:") {
        RejectReason::ReductionPrivateStateLeak { hop_index, detail }
    } else {
        RejectReason::ReductionInliningFailed { hop_index, detail }
    }
}

fn validate_stat_rule_v2(
    hop_index: usize,
    g_from: &GameIr,
    g_to: &GameIr,
    rule: &StatRuleV2,
    distance_bound: &RatBound,
    limits: &CheckLimits,
) -> Result<(), RejectReason> {
    match rule {
        StatRuleV2::UniformBijection { .. } => {
            // UniformBijection is the only StatRuleV2 variant with a semantic
            // pRHL replay against the actual endpoint game ASTs.
            validate_stat_rule_v2_arithmetic(
                hop_index,
                g_from,
                g_to,
                rule,
                distance_bound,
                limits,
            )
        }
        // PC-03 (S1): all remaining variants are arithmetic-only and never inspect
        // the games they relate. Preserve precise arithmetic diagnostics, but fail
        // closed as unsupported once their arithmetic instance is satisfied.
        _ => {
            validate_stat_rule_v2_arithmetic(
                hop_index,
                g_from,
                g_to,
                rule,
                distance_bound,
                limits,
            )?;
            Err(RejectReason::StatisticalProofFailed {
                hop_index,
                detail: format!(
                    "unsupported StatRuleV2 variant `{}`: arithmetic-only rule is not checked against the hop's game ASTs (fail closed)",
                    stat_rule_v2_kind(rule)
                ),
            })
        }
    }
}

fn stat_rule_v2_kind(rule: &StatRuleV2) -> &'static str {
    match rule {
        StatRuleV2::UniformBijection { .. } => "uniform_bijection",
        StatRuleV2::BirthdayBound { .. } => "birthday_bound",
        StatRuleV2::FailureUnionBound { .. } => "failure_union_bound",
        StatRuleV2::LeftoverHash { .. } => "leftover_hash",
        StatRuleV2::SchwartzZippel { .. } => "schwartz_zippel",
        StatRuleV2::StatisticalSmearing { .. } => "statistical_smearing",
        StatRuleV2::LagrangeInterpolation { .. } => "lagrange_interpolation",
    }
}

fn validate_stat_rule_v2_arithmetic(
    hop_index: usize,
    g_from: &GameIr,
    g_to: &GameIr,
    rule: &StatRuleV2,
    distance_bound: &RatBound,
    limits: &CheckLimits,
) -> Result<(), RejectReason> {
    match rule {
        StatRuleV2::UniformBijection { steps } => {
            replay_prhl_steps(g_from, g_to, steps, limits).map_err(|detail| {
                RejectReason::StatisticalProofFailed {
                    hop_index,
                    detail: format!("UniformBijection pRHL replay failed: {detail}"),
                }
            })
        }
        StatRuleV2::BirthdayBound {
            queries,
            domain_bits,
        } => {
            let min_rat = birthday_min_rat(*queries, *domain_bits, limits.max_rat_bits).map_err(
                |detail| RejectReason::StatisticalProofFailed { hop_index, detail },
            )?;
            if !RatBound::of_rat(min_rat.clone()).le_bound(distance_bound) {
                return Err(RejectReason::StatisticalProofFailed {
                    hop_index,
                    detail: format!(
                        "BirthdayBound requires >= {min_rat}, got {}",
                        distance_bound.const_part
                    ),
                });
            }
            Ok(())
        }
        StatRuleV2::FailureUnionBound { count, per_step } => {
            if *count == 0 {
                return Err(RejectReason::StatisticalProofFailed {
                    hop_index,
                    detail: "FailureUnionBound count must be > 0".to_string(),
                });
            }
            let min_rat = per_step
                .checked_mul(&NonNegRat::from_u64(*count), limits.max_rat_bits)
                .map_err(map_rat_err)?;
            if !RatBound::of_rat(min_rat.clone()).le_bound(distance_bound) {
                return Err(RejectReason::StatisticalProofFailed {
                    hop_index,
                    detail: format!(
                        "FailureUnionBound requires >= {min_rat}, got {}",
                        distance_bound.const_part
                    ),
                });
            }
            Ok(())
        }
        StatRuleV2::LeftoverHash {
            min_entropy_bits,
            out_bits,
        } => {
            if *out_bits == 0 {
                return Err(RejectReason::StatisticalProofFailed {
                    hop_index,
                    detail: "LeftoverHash out_bits must be > 0".to_string(),
                });
            }
            if *min_entropy_bits < *out_bits {
                return Err(RejectReason::StatisticalProofFailed {
                    hop_index,
                    detail: format!(
                        "LeftoverHash min_entropy_bits {min_entropy_bits} < out_bits {out_bits}"
                    ),
                });
            }
            let gap = *min_entropy_bits - *out_bits;
            if gap > MAX_POW2_BITS {
                return Err(RejectReason::StatisticalProofFailed {
                    hop_index,
                    detail: format!(
                        "LeftoverHash entropy gap {gap} exceeds MAX_POW2_BITS ({MAX_POW2_BITS})"
                    ),
                });
            }
            // Exact Leftover Hash Lemma: eps >= 2^{-(gap/2) - 1} <=> q^2 <= p^2 * 2^{gap + 2}.
            let p = distance_bound.const_part.num();
            let q = distance_bound.const_part.den();
            let lhs = q * q;
            let rhs = (p * p) << ((gap + 2) as usize);
            if lhs > rhs {
                return Err(RejectReason::StatisticalProofFailed {
                    hop_index,
                    detail: format!(
                        "LeftoverHash bound {} violates 2^(-({gap}/2 + 1))",
                        distance_bound.const_part
                    ),
                });
            }
            Ok(())
        }
        StatRuleV2::SchwartzZippel {
            degree,
            field_order,
        } => {
            if *degree == 0 || *field_order == 0 {
                return Err(RejectReason::StatisticalProofFailed {
                    hop_index,
                    detail: "SchwartzZippel degree and field_order must be > 0".to_string(),
                });
            }
            let min_rat = NonNegRat::from_u64_ratio(*degree, *field_order).map_err(map_rat_err)?;
            if !RatBound::of_rat(min_rat.clone()).le_bound(distance_bound) {
                return Err(RejectReason::StatisticalProofFailed {
                    hop_index,
                    detail: format!(
                        "SchwartzZippel requires >= {min_rat}, got {}",
                        distance_bound.const_part
                    ),
                });
            }
            Ok(())
        }
        StatRuleV2::StatisticalSmearing { shift, noise_bound } => {
            if *noise_bound == 0 {
                return Err(RejectReason::StatisticalProofFailed {
                    hop_index,
                    detail: "StatisticalSmearing noise_bound must be > 0".to_string(),
                });
            }
            if *shift > *noise_bound {
                return Err(RejectReason::StatisticalProofFailed {
                    hop_index,
                    detail: format!(
                        "StatisticalSmearing shift {shift} exceeds noise_bound {noise_bound}"
                    ),
                });
            }
            let min_rat = NonNegRat::from_u64_ratio(*shift, *noise_bound).map_err(map_rat_err)?;
            if !RatBound::of_rat(min_rat.clone()).le_bound(distance_bound) {
                return Err(RejectReason::StatisticalProofFailed {
                    hop_index,
                    detail: format!(
                        "StatisticalSmearing requires >= {min_rat}, got {}",
                        distance_bound.const_part
                    ),
                });
            }
            Ok(())
        }
        StatRuleV2::LagrangeInterpolation {
            threshold,
            share_count,
        } => {
            if *threshold == 0 {
                return Err(RejectReason::StatisticalProofFailed {
                    hop_index,
                    detail: "LagrangeInterpolation threshold must be > 0".to_string(),
                });
            }
            if *share_count >= *threshold {
                return Err(RejectReason::StatisticalProofFailed {
                    hop_index,
                    detail: format!(
                        "LagrangeInterpolation share_count {share_count} >= threshold {threshold} reveals secret"
                    ),
                });
            }
            Ok(())
        }
    }
}

/// Verify that every `PrhlStep::InlineCall` in `steps` references a `callee` that is
/// registered identically in `games` (`W1-P2-11`), preventing forged inline oracle bodies.
fn check_inline_calls_registered(
    hop_index: usize,
    steps: &[PrhlStep],
    games: &BTreeMap<String, GameIr>,
) -> Result<(), RejectReason> {
    for (step_index, step) in steps.iter().enumerate() {
        if let PrhlStep::InlineCall { callee, .. } = step {
            if games.get(&callee.name) != Some(callee) {
                return Err(RejectReason::PrhlReplayFailed {
                    hop_index,
                    step_index: Some(step_index),
                    detail: format!(
                        "InlineCall callee `{}` is not registered identically in cert.games (`W1-P2-11`)",
                        callee.name
                    ),
                });
            }
        }
    }
    Ok(())
}

/// Validate a single V2 game hop between concrete `GameIr` endpoints `g_from` and `g_to`
/// without a `cert.games` table (any `InlineCall` step fails closed).
#[allow(clippy::too_many_arguments)]
pub fn validate_hop_v2(
    hop_index: usize,
    g_from: &GameIr,
    g_to: &GameIr,
    hop_loss: &RatBound,
    evidence: &HopEvidenceV2,
    declared_assumptions: &BTreeSet<&str>,
    limits: &CheckLimits,
    nesting_depth: usize,
) -> Result<(), RejectReason> {
    let empty_games = BTreeMap::new();
    validate_hop_v2_with_games(
        hop_index,
        g_from,
        g_to,
        hop_loss,
        evidence,
        &empty_games,
        declared_assumptions,
        limits,
        nesting_depth,
    )
}

/// Validate a single V2 game hop between concrete `GameIr` endpoints `g_from` and `g_to`,
/// binding any `PrhlStep::InlineCall` callees to `games` (`W1-P2-11`).
#[allow(clippy::too_many_arguments)]
pub fn validate_hop_v2_with_games(
    hop_index: usize,
    g_from: &GameIr,
    g_to: &GameIr,
    hop_loss: &RatBound,
    evidence: &HopEvidenceV2,
    games: &BTreeMap<String, GameIr>,
    declared_assumptions: &BTreeSet<&str>,
    limits: &CheckLimits,
    nesting_depth: usize,
) -> Result<(), RejectReason> {
    if nesting_depth > limits.max_expr_depth {
        return Err(RejectReason::ResourceLimitExceeded {
            resource: "max_expr_depth".to_string(),
            actual: nesting_depth as u64,
            limit: limits.max_expr_depth as u64,
        });
    }

    match evidence {
        HopEvidenceV2::ProgramEquiv { steps } => {
            if !hop_loss.is_zero() {
                return Err(RejectReason::PrhlReplayFailed {
                    hop_index,
                    step_index: None,
                    detail: "ProgramEquiv hop must have zero loss".to_string(),
                });
            }
            check_inline_calls_registered(hop_index, steps, games)?;
            replay_prhl_steps(g_from, g_to, steps, limits).map_err(|detail| {
                RejectReason::PrhlReplayFailed {
                    hop_index,
                    step_index: None,
                    detail,
                }
            })
        }

        HopEvidenceV2::BadEventV2 {
            bad_flag,
            pr_bad_proof,
            pr_bad_bound,
        } => {
            if bad_flag.trim().is_empty() {
                return Err(RejectReason::EmptyBadFlag { hop_index });
            }
            pr_bad_bound
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_err)?;
            is_identical_until_bad(g_from, g_to, bad_flag).map_err(|detail| {
                RejectReason::IdenticalUntilBadFailed { hop_index, detail }
            })?;
            pr_bad_proof
                .check_bound(pr_bad_bound, limits)
                .map_err(|detail| RejectReason::PrBadProofFailed { hop_index, detail })?;
            if !pr_bad_bound.le_bound(hop_loss) {
                return Err(RejectReason::HopLossExceedsClaim {
                    hop_index,
                    detail: "BadEventV2 pr_bad_bound exceeds hop loss".to_string(),
                });
            }
            Err(RejectReason::PrBadProofFailed {
                hop_index,
                detail: "unsupported BadEventV2 evidence: PrBadProof arithmetic is not bound to the hop's game ASTs (fail closed)".to_string(),
            })
        }
        HopEvidenceV2::ReductionV2 {
            assumption_name,
            reduction_ctx,
            oracle_name,
            real_steps,
            ideal_steps,
            advantage_factor,
            reduction_loss_term,
            custom_assumption_games,
        } => {
            if assumption_name.trim().is_empty()
                || !declared_assumptions.contains(assumption_name.as_str())
            {
                return Err(RejectReason::UndeclaredAssumption {
                    hop_index,
                    assumption_name: assumption_name.clone(),
                });
            }
            if oracle_name.trim().is_empty() {
                return Err(RejectReason::ReductionInliningFailed {
                    hop_index,
                    detail: "ReductionV2 oracle_name must be non-empty".to_string(),
                });
            }
            advantage_factor
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_err)?;
            if !advantage_factor.is_positive() {
                return Err(RejectReason::ZeroAdvantageFactor { hop_index });
            }
            if *advantage_factor < NonNegRat::one() {
                return Err(RejectReason::InvalidReductionEvidence {
                    hop_index,
                    detail: format!(
                        "ReductionV2 advantage_factor {advantage_factor} must be >= 1"
                    ),
                });
            }
            reduction_loss_term
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_err)?;
            if reduction_loss_term.is_zero() {
                return Err(RejectReason::InvalidReductionEvidence {
                    hop_index,
                    detail: "ReductionV2 reduction_loss_term must be non-zero".to_string(),
                });
            }
            if let Some((zero_key, _)) = reduction_loss_term
                .terms
                .iter()
                .find(|(_, coeff)| coeff.is_zero())
            {
                return Err(RejectReason::InvalidReductionEvidence {
                    hop_index,
                    detail: format!(
                        "ReductionV2 symbolic term `{zero_key}` has zero coefficient (forbidden)"
                    ),
                });
            }
            if reduction_loss_term.terms.is_empty() {
                return Err(RejectReason::InvalidReductionEvidence {
                    hop_index,
                    detail: format!(
                        "ReductionV2 reduction_loss_term must carry an explicit symbolic advantage term for `{assumption_name}`"
                    ),
                });
            }
            {
                let adv_paren = format!("Adv({assumption_name})");
                let adv_under = format!("Adv_{assumption_name}");
                let matched_coeff = reduction_loss_term
                    .terms
                    .get(assumption_name.as_str())
                    .or_else(|| reduction_loss_term.terms.get(&adv_paren))
                    .or_else(|| reduction_loss_term.terms.get(&adv_under));
                match matched_coeff {
                    Some(coeff) if coeff >= advantage_factor => {}
                    Some(coeff) => {
                        return Err(RejectReason::InvalidReductionEvidence {
                            hop_index,
                            detail: format!(
                                "ReductionV2 symbolic coefficient {coeff} for `{assumption_name}` is smaller than advantage_factor {advantage_factor}"
                            ),
                        });
                    }
                    None => {
                        return Err(RejectReason::InvalidReductionEvidence {
                            hop_index,
                            detail: format!(
                                "ReductionV2 symbolic terms do not include assumption `{assumption_name}`"
                            ),
                        });
                    }
                }
            }
            if !reduction_loss_term.le_bound(hop_loss) {
                return Err(RejectReason::HopLossExceedsClaim {
                    hop_index,
                    detail: "ReductionV2 reduction_loss_term exceeds hop loss".to_string(),
                });
            }

            if custom_assumption_games.is_some() {
                return Err(RejectReason::InvalidReductionEvidence {
                    hop_index,
                    detail: "unsupported ReductionV2 custom_assumption_games: arbitrary assumption games are not bound to a verified assumption definition (fail closed)".to_string(),
                });
            }
            let (l_a, r_a) = canonical_assumption_games(assumption_name).ok_or_else(|| {
                RejectReason::InvalidReductionEvidence {
                    hop_index,
                    detail: format!(
                        "unknown assumption `{assumption_name}` (no canonical assumption games)"
                    ),
                }
            })?;

            validate_game_limits(reduction_ctx, limits).map_err(|detail| {
                RejectReason::InvalidGameIr {
                    game_name: reduction_ctx.name.clone(),
                    detail,
                }
            })?;

            check_inline_calls_registered(hop_index, real_steps, games)?;
            check_inline_calls_registered(hop_index, ideal_steps, games)?;

            let inst_real = inline_all_oracle_calls(reduction_ctx, oracle_name, &l_a)
                .map_err(|e| map_inline_err(hop_index, e))?;
            let inst_ideal = inline_all_oracle_calls(reduction_ctx, oracle_name, &r_a)
                .map_err(|e| map_inline_err(hop_index, e))?;

            let fwd_real = replay_prhl_steps(g_from, &inst_real, real_steps, limits);
            let fwd_ideal = replay_prhl_steps(&inst_ideal, g_to, ideal_steps, limits);
            if fwd_real.is_ok() && fwd_ideal.is_ok() {
                return Ok(());
            }

            let rev_real = replay_prhl_steps(g_from, &inst_ideal, real_steps, limits);
            let rev_ideal = replay_prhl_steps(&inst_real, g_to, ideal_steps, limits);
            if rev_real.is_ok() && rev_ideal.is_ok() {
                return Ok(());
            }

            if let Err(detail) = fwd_real {
                return Err(RejectReason::ReductionEndpointEquivFailed {
                    hop_index,
                    endpoint: "real".to_string(),
                    detail,
                });
            }
            let detail = fwd_ideal
                .err()
                .unwrap_or_else(|| "ideal endpoint equivalence failed".to_string());
            Err(RejectReason::ReductionEndpointEquivFailed {
                hop_index,
                endpoint: "ideal".to_string(),
                detail,
            })
        }

        HopEvidenceV2::StatisticalV2 {
            rule,
            distance_bound,
        } => {
            distance_bound
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_err)?;
            if let StatRuleV2::UniformBijection { steps } = rule {
                check_inline_calls_registered(hop_index, steps, games)?;
            }
            validate_stat_rule_v2(hop_index, g_from, g_to, rule, distance_bound, limits)?;
            if !distance_bound.le_bound(hop_loss) {
                return Err(RejectReason::HopLossExceedsClaim {
                    hop_index,
                    detail: "StatisticalV2 distance_bound exceeds hop loss".to_string(),
                });
            }
            Ok(())
        }

        HopEvidenceV2::HybridLiftV2 {
            index_var,
            hybrid_count,
            template,
            start_steps,
            end_steps,
            step_loss,
            step_evidence,
        } => {
            if index_var.trim().is_empty() {
                return Err(RejectReason::HybridTemplateFailed {
                    hop_index,
                    detail: "HybridLiftV2 index_var must be non-empty".to_string(),
                });
            }
            if *hybrid_count == 0 || *hybrid_count > 1_000_000_000 {
                return Err(RejectReason::HybridTemplateFailed {
                    hop_index,
                    detail: format!(
                        "HybridLiftV2 hybrid_count {hybrid_count} must be in 1..=1_000_000_000"
                    ),
                });
            }
            validate_game_limits(template, limits).map_err(|detail| {
                RejectReason::HybridTemplateFailed {
                    hop_index,
                    detail: format!("invalid hybrid template: {detail}"),
                }
            })?;
            step_loss
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_err)?;

            let h_0 = instantiate_hybrid_template(
                template,
                index_var,
                &CryptoExpr::Const(CryptoConst::Nat(0)),
                "0",
            );
            let h_n = instantiate_hybrid_template(
                template,
                index_var,
                &CryptoExpr::Const(CryptoConst::Nat(*hybrid_count)),
                "N",
            );

            check_inline_calls_registered(hop_index, start_steps, games)?;
            check_inline_calls_registered(hop_index, end_steps, games)?;
            replay_prhl_steps(g_from, &h_0, start_steps, limits).map_err(|detail| {
                RejectReason::HybridTemplateFailed {
                    hop_index,
                    detail: format!("H(0) endpoint equivalence failed: {detail}"),
                }
            })?;
            replay_prhl_steps(&h_n, g_to, end_steps, limits).map_err(|detail| {
                RejectReason::HybridTemplateFailed {
                    hop_index,
                    detail: format!("H(N) endpoint equivalence failed: {detail}"),
                }
            })?;

            let h_i = template.clone();
            let h_i_next_nat1 = instantiate_hybrid_template(
                template,
                index_var,
                &bin_e(
                    CryptoBinOp::ModAdd,
                    var_e(index_var),
                    CryptoExpr::Const(CryptoConst::Nat(1)),
                ),
                "next",
            );
            let h_i_next_one = instantiate_hybrid_template(
                template,
                index_var,
                &bin_e(
                    CryptoBinOp::ModAdd,
                    var_e(index_var),
                    CryptoExpr::Const(CryptoConst::One),
                ),
                "next",
            );

            let scaled_loss = scale_rat_bound(
                step_loss,
                &NonNegRat::from_u64(*hybrid_count),
                limits.max_rat_bits,
            )?;
            if !scaled_loss.le_bound(hop_loss) {
                return Err(RejectReason::HopLossExceedsClaim {
                    hop_index,
                    detail: format!(
                        "HybridLiftV2 scaled loss ({hybrid_count} * step_loss) exceeds hop loss"
                    ),
                });
            }

            if let Err(first_err) = validate_hop_v2_with_games(
                hop_index,
                &h_i,
                &h_i_next_nat1,
                step_loss,
                step_evidence,
                games,
                declared_assumptions,
                limits,
                nesting_depth + 1,
            ) {
                validate_hop_v2_with_games(
                    hop_index,
                    &h_i,
                    &h_i_next_one,
                    step_loss,
                    step_evidence,
                    games,
                    declared_assumptions,
                    limits,
                    nesting_depth + 1,
                )
                .map_err(|_| first_err)?;
            }
            Ok(())
        }

        HopEvidenceV2::QromO2hV2 {
            variant,
            reprogram_var,
            query_count,
            guess_prob,
            extract_bound,
        } => {
            if reprogram_var.trim().is_empty() {
                return Err(RejectReason::InvalidQromO2h {
                    hop_index,
                    detail: "QromO2hV2 reprogram_var must be non-empty".to_string(),
                });
            }
            if *query_count == 0 {
                return Err(RejectReason::InvalidQromO2h {
                    hop_index,
                    detail: "QromO2hV2 query_count must be > 0".to_string(),
                });
            }
            let vars_from = game_all_vars(g_from);
            let vars_to = game_all_vars(g_to);
            if !vars_from.contains(reprogram_var.as_str())
                && !vars_to.contains(reprogram_var.as_str())
            {
                return Err(RejectReason::InvalidQromO2h {
                    hop_index,
                    detail: format!(
                        "QromO2hV2 reprogram_var `{reprogram_var}` does not appear in endpoint games"
                    ),
                });
            }
            guess_prob
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_err)?;
            extract_bound
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_err)?;
            if !guess_prob.is_positive() || *guess_prob > NonNegRat::one() {
                return Err(RejectReason::InvalidQromO2h {
                    hop_index,
                    detail: format!(
                        "QromO2hV2 guess_prob {guess_prob} must satisfy 0 < guess_prob <= 1"
                    ),
                });
            }

            // Exact squared rational O2H check: eps^2 >= coeff * guess_prob
            // <=> p^2 * b >= coeff * a * q^2 where eps = p/q and guess_prob = a/b.
            let q_big = BigUint::from(*query_count);
            let coeff = match variant {
                O2hVariant::StandardO2h | O2hVariant::DoubleSidedO2h => {
                    BigUint::from(4u64) * &q_big * &q_big
                }
                O2hVariant::SemiClassicalO2h => BigUint::from(4u64) * &q_big,
                O2hVariant::MeasureAndReprogram => {
                    let two_q_plus_1 = BigUint::from(2u64) * &q_big + BigUint::one();
                    &two_q_plus_1 * &two_q_plus_1
                }
            };
            let p = extract_bound.const_part.num();
            let q = extract_bound.const_part.den();
            let lhs = p * p * guess_prob.den();
            let rhs = coeff * guess_prob.num() * q * q;
            if lhs < rhs {
                return Err(RejectReason::InvalidQromO2h {
                    hop_index,
                    detail: format!(
                        "QromO2hV2 extract_bound {} is smaller than required {:?} bound for Q={query_count}, P={guess_prob}",
                        extract_bound.const_part, variant
                    ),
                });
            }
            if !extract_bound.le_bound(hop_loss) {
                return Err(RejectReason::HopLossExceedsClaim {
                    hop_index,
                    detail: "QromO2hV2 extract_bound exceeds hop loss".to_string(),
                });
            }
            // S17-A-02 / PC-03: arithmetic-only O2H bound does not bind reprogram_var
            // semantics to the hop's endpoint games; fail closed.
            Err(RejectReason::InvalidQromO2h {
                hop_index,
                detail: "unsupported QromO2hV2 evidence: arithmetic-only O2H bound is not bound to the hop's game ASTs (fail closed)".to_string(),
            })
        }

        HopEvidenceV2::HCoeffV2 {
            bad_flag,
            bad_prob_proof,
            bad_prob_bound,
            good_ratio_deficit,
        } => {
            if bad_flag.trim().is_empty() {
                return Err(RejectReason::InvalidHCoeff {
                    hop_index,
                    detail: "HCoeffV2 bad_flag must be non-empty".to_string(),
                });
            }
            bad_prob_bound
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_err)?;
            good_ratio_deficit
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_err)?;
            bad_prob_proof
                .check_bound(bad_prob_bound, limits)
                .map_err(|detail| RejectReason::PrBadProofFailed { hop_index, detail })?;
            let total = bad_prob_bound
                .checked_add(good_ratio_deficit, limits.max_rat_bits)
                .map_err(map_rat_err)?;
            if total.const_part >= NonNegRat::one() {
                return Err(RejectReason::VacuousHCoeffBound { hop_index });
            }
            if !total.le_bound(hop_loss) {
                return Err(RejectReason::HopLossExceedsClaim {
                    hop_index,
                    detail: "HCoeffV2 bad_prob_bound + good_ratio_deficit exceeds hop loss"
                        .to_string(),
                });
            }
            Err(RejectReason::InvalidHCoeff {
                hop_index,
                detail: "unsupported HCoeffV2 evidence: arithmetic-only bounds are not bound to the hop's game ASTs (fail closed)".to_string(),
            })
        }
        HopEvidenceV2::IndiffV2 {
            construction,
            ideal_primitive,
            simulator_game,
            private_vars,
            query_budget,
            capacity_bits,
            dist_bound,
        } => {
            if construction.trim().is_empty() || ideal_primitive.trim().is_empty() {
                return Err(RejectReason::InvalidIndiff {
                    hop_index,
                    detail: "IndiffV2 construction and ideal_primitive must be non-empty"
                        .to_string(),
                });
            }
            if is_unchopped_merkle_damgard(construction) {
                return Err(RejectReason::IndiffUnchoppedMerkleDamgard {
                    hop_index,
                    construction: construction.clone(),
                });
            }
            if *query_budget == 0 {
                return Err(RejectReason::InvalidIndiff {
                    hop_index,
                    detail: "IndiffV2 query_budget must be > 0".to_string(),
                });
            }
            if *capacity_bits == 0 || *capacity_bits > MAX_POW2_BITS {
                return Err(RejectReason::InvalidIndiff {
                    hop_index,
                    detail: format!(
                        "IndiffV2 capacity_bits {capacity_bits} must be in 1..={MAX_POW2_BITS}"
                    ),
                });
            }
            validate_game_limits(simulator_game, limits).map_err(|detail| {
                RejectReason::InvalidIndiff {
                    hop_index,
                    detail: format!("invalid simulator_game: {detail}"),
                }
            })?;
            if simulator_game.stmts.is_empty() {
                return Err(RejectReason::InvalidIndiff {
                    hop_index,
                    detail: "IndiffV2 simulator_game must be non-empty".to_string(),
                });
            }

            // Structural simulator isolation: simulator must never reference any private variable.
            let sim_vars = game_all_vars(simulator_game);
            for pv in private_vars {
                if sim_vars.contains(pv.as_str()) {
                    return Err(RejectReason::IndiffSimulatorNotIsolated { hop_index });
                }
            }

            dist_bound
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_err)?;

            let min_rat = if *query_budget >= 2 {
                birthday_min_rat(*query_budget, *capacity_bits, limits.max_rat_bits).map_err(
                    |detail| RejectReason::InvalidIndiff { hop_index, detail },
                )?
            } else {
                let den = pow2_biguint(*capacity_bits)
                    .map_err(|detail| RejectReason::InvalidIndiff { hop_index, detail })?;
                NonNegRat::new_bounded(BigUint::one(), den, limits.max_rat_bits)
                    .map_err(map_rat_err)?
            };
            if !RatBound::of_rat(min_rat.clone()).le_bound(dist_bound) {
                return Err(RejectReason::InvalidIndiff {
                    hop_index,
                    detail: format!(
                        "IndiffV2 dist_bound {} is smaller than capacity bound {min_rat}",
                        dist_bound.const_part
                    ),
                });
            }
            if !dist_bound.le_bound(hop_loss) {
                return Err(RejectReason::HopLossExceedsClaim {
                    hop_index,
                    detail: "IndiffV2 dist_bound exceeds hop loss".to_string(),
                });
            }
            // S17-A-02 / PC-03: arithmetic-only capacity bound does not verify
            // simulator equivalence against the hop's endpoint games; fail closed.
            Err(RejectReason::InvalidIndiff {
                hop_index,
                detail: "unsupported IndiffV2 evidence: simulator/capacity arithmetic is not bound to the hop's game ASTs (fail closed)".to_string(),
            })
        }

        HopEvidenceV2::AgmV2 {
            group_name,
            assumption_name,
            poly_degree,
            field_bits,
            linear_rep_vars,
            extract_bound,
            quantum_threat,
        } => {
            if group_name.trim().is_empty() || assumption_name.trim().is_empty() {
                return Err(RejectReason::InvalidAgm {
                    hop_index,
                    detail: "AgmV2 group_name and assumption_name must be non-empty".to_string(),
                });
            }
            if !declared_assumptions.contains(assumption_name.as_str()) {
                return Err(RejectReason::UndeclaredAssumption {
                    hop_index,
                    assumption_name: assumption_name.clone(),
                });
            }
            if *poly_degree == 0 {
                return Err(RejectReason::InvalidAgm {
                    hop_index,
                    detail: "AgmV2 poly_degree must be > 0".to_string(),
                });
            }
            if *field_bits < 128 || *field_bits > MAX_POW2_BITS {
                return Err(RejectReason::InvalidAgm {
                    hop_index,
                    detail: format!(
                        "AgmV2 field_bits {field_bits} must be in 128..={MAX_POW2_BITS}"
                    ),
                });
            }
            if linear_rep_vars.is_empty() {
                return Err(RejectReason::InvalidAgm {
                    hop_index,
                    detail: "AgmV2 linear_rep_vars must be non-empty".to_string(),
                });
            }
            let vars_from = game_all_vars(g_from);
            let vars_to = game_all_vars(g_to);
            for lv in linear_rep_vars {
                if lv.trim().is_empty()
                    || (!vars_from.contains(lv.as_str()) && !vars_to.contains(lv.as_str()))
                {
                    return Err(RejectReason::InvalidAgm {
                        hop_index,
                        detail: format!(
                            "AgmV2 linear_rep_var `{lv}` does not appear in endpoint games"
                        ),
                    });
                }
            }
            if *quantum_threat && !is_pq_hybrid_assumption(assumption_name, declared_assumptions) {
                return Err(RejectReason::AgmQuantumThreatWithoutPqHybrid { hop_index });
            }
            extract_bound
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_err)?;
            let den = pow2_biguint(*field_bits)
                .map_err(|detail| RejectReason::InvalidAgm { hop_index, detail })?;
            let min_rat =
                NonNegRat::new_bounded(BigUint::from(*poly_degree), den, limits.max_rat_bits)
                    .map_err(map_rat_err)?;
            if !RatBound::of_rat(min_rat.clone()).le_bound(extract_bound) {
                return Err(RejectReason::InvalidAgm {
                    hop_index,
                    detail: format!(
                        "AgmV2 extract_bound {} violates Schwartz-Zippel minimum {min_rat}",
                        extract_bound.const_part
                    ),
                });
            }
            if !extract_bound.le_bound(hop_loss) {
                return Err(RejectReason::HopLossExceedsClaim {
                    hop_index,
                    detail: "AgmV2 extract_bound exceeds hop loss".to_string(),
                });
            }
            // S17-A-02 / PC-03: arithmetic-only Schwartz-Zippel bound does not verify
            // algebraic extraction on the hop's endpoint games; fail closed.
            Err(RejectReason::InvalidAgm {
                hop_index,
                detail: "unsupported AgmV2 evidence: arithmetic-only AGM bound is not bound to the hop's game ASTs (fail closed)".to_string(),
            })
        }

        HopEvidenceV2::TreeForkingV2 {
            arities,
            query_count,
            challenge_bits,
            extract_bound,
        } => {
            if arities.is_empty() {
                return Err(RejectReason::TreeForkingInvalid {
                    hop_index,
                    detail: "TreeForkingV2 arities must be non-empty".to_string(),
                });
            }
            if *query_count == 0 {
                return Err(RejectReason::TreeForkingInvalid {
                    hop_index,
                    detail: "TreeForkingV2 query_count must be > 0".to_string(),
                });
            }
            if *challenge_bits == 0 || *challenge_bits > MAX_POW2_BITS {
                return Err(RejectReason::TreeForkingInvalid {
                    hop_index,
                    detail: format!(
                        "TreeForkingV2 challenge_bits {challenge_bits} must be in 1..={MAX_POW2_BITS}"
                    ),
                });
            }
            let challenge_space = pow2_biguint(*challenge_bits)
                .map_err(|detail| RejectReason::TreeForkingInvalid { hop_index, detail })?;

            let mut sum_k_minus_1 = BigUint::from(0u64);
            for &k in arities {
                if k == 0 {
                    return Err(RejectReason::TreeForkingInvalid {
                        hop_index,
                        detail: "TreeForkingV2 arity must be >= 1".to_string(),
                    });
                }
                let km1 = BigUint::from(k - 1);
                if km1 > challenge_space {
                    return Err(RejectReason::TreeForkingInvalid {
                        hop_index,
                        detail: format!(
                            "TreeForkingV2 arity {k} exceeds challenge space 2^{challenge_bits}"
                        ),
                    });
                }
                sum_k_minus_1 += km1;
            }
            if sum_k_minus_1 == BigUint::from(0u64) {
                return Err(RejectReason::TreeForkingInvalid {
                    hop_index,
                    detail: "TreeForkingV2 must have at least one round with arity >= 2"
                        .to_string(),
                });
            }

            extract_bound
                .check_bits(limits.max_rat_bits)
                .map_err(map_rat_err)?;
            let num = BigUint::from(*query_count) * sum_k_minus_1;
            let min_rat = NonNegRat::new_bounded(num, challenge_space, limits.max_rat_bits)
                .map_err(map_rat_err)?;
            if !RatBound::of_rat(min_rat.clone()).le_bound(extract_bound) {
                return Err(RejectReason::TreeForkingInvalid {
                    hop_index,
                    detail: format!(
                        "TreeForkingV2 extract_bound {} is smaller than AFK21 bound {min_rat}",
                        extract_bound.const_part
                    ),
                });
            }
            if !extract_bound.le_bound(hop_loss) {
                return Err(RejectReason::HopLossExceedsClaim {
                    hop_index,
                    detail: "TreeForkingV2 extract_bound exceeds hop loss".to_string(),
                });
            }
            // S17-A-02: arithmetic-only forking bound never inspects the hop's endpoint
            // games (`g_from`, `g_to`); fail closed.
            Err(RejectReason::TreeForkingInvalid {
                hop_index,
                detail: "unsupported TreeForkingV2 evidence: arithmetic-only forking bound is not bound to the hop's game ASTs (fail closed)".to_string(),
            })
        }

        HopEvidenceV2::LratUnsatV2 { cnf, steps } => {
            check_lrat_with_limits(cnf, steps, limits.max_lrat_clauses).map_err(|err| {
                RejectReason::LratInvalid {
                    detail: err.to_string(),
                }
            })?;
            // DEEP-SLV-01: standalone LRAT UNSAT refutation is not linked to the hop's
            // endpoint games (`g_from`, `g_to`); fail closed.
            Err(RejectReason::LratInvalid {
                detail: "unsupported LratUnsatV2 hop evidence: CNF formula is not linked to the hop's endpoint games (fail closed)".to_string(),
            })
        }

        HopEvidenceV2::LeanWitnessV2 {
            theorem_name,
            live_verified: _,
        } => {
            if theorem_name.trim().is_empty() {
                return Err(RejectReason::InvalidLeanWitness {
                    hop_index,
                    detail: "LeanWitnessV2 theorem_name must be non-empty".to_string(),
                });
            }
            // Spec 14 PRF-18: Offline pure-Rust `proofoven-certcheck` cannot audit
            // Lean 4 theorem definitions or axiom cones, so self-asserted
            // `live_verified: true` MUST fail closed here.
            Err(RejectReason::LeanWitnessUnverified {
                hop_index,
                theorem_name: theorem_name.clone(),
            })
        }
    }
}

#[cfg(test)]
mod pq_hybrid_parity_tests {
    use super::*;

    #[test]
    fn m4_pq_hybrid_lowercase_prefix_and_target_membership() {
        assert!(is_pq_hybrid_assumption(
            "RSA(2048) | STD.ASSUMP.MLWE",
            &BTreeSet::new()
        ));
        let mut declared = BTreeSet::new();
        declared.insert("RSA(2048) | MLWE(768)");
        assert!(!is_pq_hybrid_assumption("DDH(P256)", &declared));
        assert!(is_pq_hybrid_assumption("RSA(2048)", &declared));
    }
}
