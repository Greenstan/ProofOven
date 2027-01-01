use super::assumptions::StatRuleV2;
use super::pr_bad::birthday_min_rat;
use crate::cert::{map_rat_err, CheckLimits, RejectReason};
use crate::crypto_expr::CryptoExpr;
use crate::game_ir::{replay_prhl_steps, subst_var_in_stmts, GameIr, PrhlStep, MAX_POW2_BITS};
use crate::rat::{NonNegRat, RatBound};
use std::collections::BTreeMap;

pub(super) fn scale_rat_bound(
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

pub(super) fn instantiate_hybrid_template(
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

pub(super) fn map_inline_err(hop_index: usize, detail: String) -> RejectReason {
    if detail.starts_with("private_state_leak:") {
        RejectReason::ReductionPrivateStateLeak { hop_index, detail }
    } else {
        RejectReason::ReductionInliningFailed { hop_index, detail }
    }
}

pub(super) fn validate_stat_rule_v2(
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
pub(super) fn check_inline_calls_registered(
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
