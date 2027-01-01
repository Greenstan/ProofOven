use super::assumptions::{bin_e, canonical_assumption_games, var_e, StatRuleV2};
use super::check_advanced::{
    validate_agm_v2, validate_h_coeff_v2, validate_indiff_v2, validate_lean_witness_v2,
    validate_lrat_unsat_v2, validate_qrom_o2h_v2, validate_tree_forking_v2,
};
use super::stat::{
    check_inline_calls_registered, instantiate_hybrid_template, map_inline_err, scale_rat_bound,
    validate_stat_rule_v2,
};
use super::types::HopEvidenceV2;
use crate::cert::{map_rat_err, CheckLimits, RejectReason};
use crate::crypto_expr::{CryptoBinOp, CryptoConst, CryptoExpr};
use crate::game_ir::{
    inline_all_oracle_calls, is_identical_until_bad, replay_prhl_steps, validate_game_limits,
    GameIr,
};
use crate::rat::{NonNegRat, RatBound};
use std::collections::{BTreeMap, BTreeSet};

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
        } => validate_qrom_o2h_v2(
            hop_index,
            g_from,
            g_to,
            hop_loss,
            variant,
            reprogram_var,
            *query_count,
            guess_prob,
            extract_bound,
            limits,
        ),

        HopEvidenceV2::HCoeffV2 {
            bad_flag,
            bad_prob_proof,
            bad_prob_bound,
            good_ratio_deficit,
        } => validate_h_coeff_v2(
            hop_index,
            hop_loss,
            bad_flag,
            bad_prob_proof,
            bad_prob_bound,
            good_ratio_deficit,
            limits,
        ),

        HopEvidenceV2::IndiffV2 {
            construction,
            ideal_primitive,
            simulator_game,
            private_vars,
            query_budget,
            capacity_bits,
            dist_bound,
        } => validate_indiff_v2(
            hop_index,
            hop_loss,
            construction,
            ideal_primitive,
            simulator_game,
            private_vars,
            *query_budget,
            *capacity_bits,
            dist_bound,
            limits,
        ),

        HopEvidenceV2::AgmV2 {
            group_name,
            assumption_name,
            poly_degree,
            field_bits,
            linear_rep_vars,
            extract_bound,
            quantum_threat,
        } => validate_agm_v2(
            hop_index,
            g_from,
            g_to,
            hop_loss,
            group_name,
            assumption_name,
            *poly_degree,
            *field_bits,
            linear_rep_vars,
            extract_bound,
            *quantum_threat,
            declared_assumptions,
            limits,
        ),

        HopEvidenceV2::TreeForkingV2 {
            arities,
            query_count,
            challenge_bits,
            extract_bound,
        } => validate_tree_forking_v2(
            hop_index,
            hop_loss,
            arities,
            *query_count,
            *challenge_bits,
            extract_bound,
            limits,
        ),

        HopEvidenceV2::LratUnsatV2 { cnf, steps } => validate_lrat_unsat_v2(cnf, steps, limits),

        HopEvidenceV2::LeanWitnessV2 {
            theorem_name,
            live_verified: _,
        } => validate_lean_witness_v2(hop_index, theorem_name),
    }
}
