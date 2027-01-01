//! Lean 4 V2 pRHL step & `HopEvidenceV2` serializers.

use super::lean_terms::{
    lean_cnf_formula, lean_crypto_expr, lean_game_ir, lean_lrat_steps, lean_nat_list,
    lean_non_neg_rat, lean_o2h_variant, lean_rat_bound, lean_rewrite_dir, lean_string_list,
};
use crate::emit::lean_string;
use proofoven_certcheck::{
    apply_prhl_step, apply_rule_at, canonical_assumption_games, inline_all_oracle_calls,
    lookup_rule_ref, replay_prhl_steps, subst_expr, subst_var_in_stmts, CheckLimits, CryptoConst,
    CryptoExpr, CryptoExprStep, GameIr, GameStmt, HopEvidenceV2, PrBadProof, PrhlStep, RatBound,
    StatRuleV2,
};
use std::collections::BTreeMap;

fn lean_crypto_expr_steps(
    lhs: &CryptoExpr,
    rhs: &CryptoExpr,
    steps: &[CryptoExprStep],
) -> (String, String) {
    if steps.is_empty() {
        return ("[]".to_string(), "true".to_string());
    }
    let mut cur = lhs.clone();
    let mut step_lits = Vec::with_capacity(steps.len());

    for (idx, step) in steps.iter().enumerate() {
        let indices = step.path.to_indices().unwrap_or_else(|| vec![999_999]);
        let path_lit = format!(
            "[{}]",
            indices
                .iter()
                .map(usize::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        );
        let computed_next = lookup_rule_ref(&step.rule_id)
            .and_then(|rule| apply_rule_at(rule, step.dir, &step.path, &cur));
        let (after_expr, advance) = match computed_next {
            Some(next) => (next.clone(), Some(next)),
            None => {
                let fallback = if idx + 1 == steps.len() {
                    rhs.clone()
                } else {
                    cur.clone()
                };
                (fallback, None)
            }
        };
        step_lits.push(format!(
            "{{ ruleId := {}, dir := {}, path := {path_lit}, before := {}, after := {} }}",
            lean_string(&step.rule_id),
            lean_rewrite_dir(step.dir),
            lean_crypto_expr(&cur),
            lean_crypto_expr(&after_expr)
        ));
        if let Some(next) = advance {
            cur = next;
        }
    }

    let steps_lit = format!("[{}]", step_lits.join(", "));
    let fresh_check = format!("({steps_lit}).all checkStepBinderFresh");
    (steps_lit, fresh_check)
}

fn subst_single_expr(expr: &CryptoExpr, x: &str, rep: &CryptoExpr) -> CryptoExpr {
    let mut map = BTreeMap::new();
    map.insert(x.to_string(), rep.clone());
    subst_expr(&map, expr)
}

/// Serialize a `Vec<PrhlStep>` into Lean `List GameIr.PrhlStep`, advancing `cur_game` via
/// `apply_prhl_step` so every `ExprRewriteAt` and `BijectiveSample` carries exact `before`/`after`
/// expressions for Lean's `CryptoExpr.CryptoExprStep`!
fn lean_prhl_steps(
    start_game: Option<&GameIr>,
    steps: &[PrhlStep],
    extra_checks: &mut Vec<String>,
) -> String {
    if steps.is_empty() {
        return "[]".to_string();
    }
    let limits = CheckLimits::default();
    let mut cur: Option<GameIr> = start_game.cloned();
    let mut lits = Vec::with_capacity(steps.len());

    for step in steps {
        let lit = match step {
            PrhlStep::AlphaRename { old_var, new_var } => {
                format!(
                    "(.alphaRename {} {})",
                    lean_string(old_var),
                    lean_string(new_var)
                )
            }
            PrhlStep::DeadAssignElim { stmt_idx } => format!("(.deadAssignElim {stmt_idx})"),
            PrhlStep::SwapIndependent { stmt_idx } => format!("(.swapIndependent {stmt_idx})"),
            PrhlStep::BijectiveSample {
                stmt_idx,
                var,
                param_var,
                fwd_expr,
                inv_expr,
                fwd_inv_steps,
                inv_fwd_steps,
            } => {
                let comp1 = subst_single_expr(fwd_expr, param_var, inv_expr);
                let comp2 = subst_single_expr(inv_expr, param_var, fwd_expr);
                let target = CryptoExpr::Var(param_var.clone());
                let (fi_lit, fi_fresh) = lean_crypto_expr_steps(&comp1, &target, fwd_inv_steps);
                let (if_lit, if_fresh) = lean_crypto_expr_steps(&comp2, &target, inv_fwd_steps);
                if fi_fresh != "true" {
                    extra_checks.push(fi_fresh);
                }
                if if_fresh != "true" {
                    extra_checks.push(if_fresh);
                }
                format!(
                    "(.bijectiveSample {stmt_idx} {} {} {} {} {fi_lit} {if_lit})",
                    lean_string(var),
                    lean_string(param_var),
                    lean_crypto_expr(fwd_expr),
                    lean_crypto_expr(inv_expr)
                )
            }
            PrhlStep::ExprRewriteAt {
                stmt_idx,
                expected_rhs,
                steps: ce_steps,
            } => {
                let lhs_expr = cur
                    .as_ref()
                    .and_then(|g| g.stmts.get(*stmt_idx))
                    .and_then(|st| match st {
                        GameStmt::Assign { expr, .. }
                        | GameStmt::Return { expr }
                        | GameStmt::If { cond: expr, .. } => Some(expr.clone()),
                        _ => None,
                    })
                    .unwrap_or(CryptoExpr::Const(CryptoConst::Bot));
                let (steps_lit, fresh) =
                    lean_crypto_expr_steps(&lhs_expr, expected_rhs, ce_steps);
                if fresh != "true" {
                    extra_checks.push(fresh);
                }
                format!(
                    "(.exprRewriteAt {stmt_idx} {} {steps_lit})",
                    lean_crypto_expr(expected_rhs)
                )
            }
            PrhlStep::InlineCall { stmt_idx, callee } => {
                format!("(.inlineCall {stmt_idx} {})", lean_game_ir(callee))
            }
            PrhlStep::LoopUnroll { stmt_idx } => format!("(.loopUnroll {stmt_idx})"),
            PrhlStep::BranchCollapse { stmt_idx } => format!("(.branchCollapse {stmt_idx})"),
        };
        lits.push(lit);
        cur = cur.and_then(|g| apply_prhl_step(&g, step, &limits).ok());
    }

    format!("[{}]", lits.join(", "))
}

fn lean_pr_bad_proof(p: &PrBadProof) -> String {
    match p {
        PrBadProof::UnionBound {
            queries,
            per_query_num,
            per_query_den,
        } => format!("(.unionBound {queries} {per_query_num} {per_query_den})"),
        PrBadProof::BirthdayCollision {
            queries,
            domain_bits,
        } => format!("(.birthdayCollision {queries} {domain_bits})"),
        PrBadProof::DomainGuess { domain_bits } => format!("(.domainGuess {domain_bits})"),
        PrBadProof::FailureEvent {
            count,
            failure_prob,
        } => format!("(.failureEvent {count} {})", lean_non_neg_rat(failure_prob)),
    }
}

fn lean_stat_rule_v2(
    rule: &StatRuleV2,
    g_from: Option<&GameIr>,
    extra_checks: &mut Vec<String>,
) -> String {
    match rule {
        StatRuleV2::UniformBijection { steps } => {
            let steps_lit = lean_prhl_steps(g_from, steps, extra_checks);
            format!("(.uniformBijection {steps_lit})")
        }
        StatRuleV2::BirthdayBound {
            queries,
            domain_bits,
        } => format!("(.birthdayBound {queries} {domain_bits})"),
        StatRuleV2::FailureUnionBound { count, per_step } => {
            format!("(.failureUnionBound {count} {})", lean_non_neg_rat(per_step))
        }
        StatRuleV2::LeftoverHash {
            min_entropy_bits,
            out_bits,
        } => format!("(.leftoverHash {min_entropy_bits} {out_bits})"),
        StatRuleV2::SchwartzZippel {
            degree,
            field_order,
        } => format!("(.schwartzZippel {degree} {field_order})"),
        StatRuleV2::StatisticalSmearing { shift, noise_bound } => {
            format!("(.statisticalSmearing {shift} {noise_bound})")
        }
        StatRuleV2::LagrangeInterpolation {
            threshold,
            share_count,
        } => format!("(.lagrangeInterpolation {threshold} {share_count})"),
    }
}

pub(super) fn lean_hop_evidence_v2(
    ev: &HopEvidenceV2,
    g_from: Option<&GameIr>,
    _g_to: Option<&GameIr>,
    _hop_loss: &RatBound,
    extra_checks: &mut Vec<String>,
    live_witnesses: &mut Vec<(String, String)>,
) -> String {
    let limits = CheckLimits::default();
    match ev {
        HopEvidenceV2::ProgramEquiv { steps } => {
            let steps_lit = lean_prhl_steps(g_from, steps, extra_checks);
            format!("(.programEquiv {steps_lit})")
        }
        HopEvidenceV2::BadEventV2 {
            bad_flag,
            pr_bad_proof,
            pr_bad_bound,
        } => format!(
            "(.badEventV2 {} {} {})",
            lean_string(bad_flag),
            lean_pr_bad_proof(pr_bad_proof),
            lean_rat_bound(pr_bad_bound)
        ),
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
            // AUD-CERT-36 / R3-BRG-06 / R4-PRV-02: Mirror fail-closed ReductionV2 checks in Lean parity.
            if custom_assumption_games.is_some()
                || reduction_loss_term.terms.is_empty()
                || reduction_loss_term.terms.values().any(|v| v.is_zero())
            {
                extra_checks.push("false".to_string());
            }
            let assump_pair = if custom_assumption_games.is_some() {
                None
            } else {
                canonical_assumption_games(assumption_name)
            };
            let ideal_start = match assump_pair {
                Some((l_a, r_a)) => {
                    let inst_r = inline_all_oracle_calls(reduction_ctx, oracle_name, &l_a);
                    let inst_i = inline_all_oracle_calls(reduction_ctx, oracle_name, &r_a);
                    match (inst_r, inst_i) {
                        (Ok(ir_g), Ok(ii_g)) => {
                            let fwd_ok = g_from.is_some_and(|gf| {
                                replay_prhl_steps(gf, &ir_g, real_steps, &limits).is_ok()
                            });
                            if fwd_ok {
                                Some(ii_g)
                            } else {
                                Some(ir_g)
                            }
                        }
                        _ => {
                            extra_checks.push("false".to_string());
                            None
                        }
                    }
                }
                None => {
                    extra_checks.push("false".to_string());
                    None
                }
            };

            let real_steps_lit = lean_prhl_steps(g_from, real_steps, extra_checks);
            let ideal_steps_lit =
                lean_prhl_steps(ideal_start.as_ref(), ideal_steps, extra_checks);
            let custom_lit = match custom_assumption_games {
                Some((l, r)) => format!("(some ({}, {}))", lean_game_ir(l), lean_game_ir(r)),
                None => "none".to_string(),
            };
            format!(
                "(.reductionV2 {} {} {} {real_steps_lit} {ideal_steps_lit} {} {} {custom_lit})",
                lean_string(assumption_name),
                lean_game_ir(reduction_ctx),
                lean_string(oracle_name),
                lean_non_neg_rat(advantage_factor),
                lean_rat_bound(reduction_loss_term)
            )
        }
        HopEvidenceV2::StatisticalV2 {
            rule,
            distance_bound,
        } => format!(
            "(.statisticalV2 {} {})",
            lean_stat_rule_v2(rule, g_from, extra_checks),
            lean_rat_bound(distance_bound)
        ),
        HopEvidenceV2::HybridLiftV2 {
            index_var,
            hybrid_count,
            template,
            start_steps,
            end_steps,
            step_loss,
            step_evidence,
        } => {
            let h_n = GameIr {
                name: format!("{}_N", template.name),
                params: template.params.clone(),
                private_state: template.private_state.clone(),
                stmts: subst_var_in_stmts(
                    &template.stmts,
                    index_var,
                    &CryptoExpr::Const(CryptoConst::Nat(*hybrid_count)),
                ),
            };
            let start_lit = lean_prhl_steps(g_from, start_steps, extra_checks);
            let end_lit = lean_prhl_steps(Some(&h_n), end_steps, extra_checks);
            let step_ev_lit = lean_hop_evidence_v2(
                step_evidence,
                Some(template),
                None,
                step_loss,
                extra_checks,
                live_witnesses,
            );
            format!(
                "(.hybridLiftV2 {} {hybrid_count} {} {start_lit} {end_lit} {} {step_ev_lit})",
                lean_string(index_var),
                lean_game_ir(template),
                lean_rat_bound(step_loss)
            )
        }
        HopEvidenceV2::QromO2hV2 {
            variant,
            reprogram_var,
            query_count,
            guess_prob,
            extract_bound,
        } => {
            // S17-A-02 / PC-03: fail closed in Lean parity as well.
            extra_checks.push("false".to_string());
            format!(
                "(.qromO2hV2 {} {} {query_count} {} {})",
                lean_o2h_variant(*variant),
                lean_string(reprogram_var),
                lean_non_neg_rat(guess_prob),
                lean_rat_bound(extract_bound)
            )
        }
        HopEvidenceV2::HCoeffV2 {
            bad_flag,
            bad_prob_proof,
            bad_prob_bound,
            good_ratio_deficit,
        } => {
            extra_checks.push("false".to_string());
            format!(
                "(.hCoeffV2 {} {} {} {})",
                lean_string(bad_flag),
                lean_pr_bad_proof(bad_prob_proof),
                lean_rat_bound(bad_prob_bound),
                lean_rat_bound(good_ratio_deficit)
            )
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
            extra_checks.push("false".to_string());
            format!(
                "(.indiffV2 {} {} {} {} {query_budget} {capacity_bits} {})",
                lean_string(construction),
                lean_string(ideal_primitive),
                lean_game_ir(simulator_game),
                lean_string_list(private_vars),
                lean_rat_bound(dist_bound)
            )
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
            extra_checks.push("false".to_string());
            format!(
                "(.agmV2 {} {} {poly_degree} {field_bits} {} {} {quantum_threat})",
                lean_string(group_name),
                lean_string(assumption_name),
                lean_string_list(linear_rep_vars),
                lean_rat_bound(extract_bound)
            )
        }
        HopEvidenceV2::TreeForkingV2 {
            arities,
            query_count,
            challenge_bits,
            extract_bound,
        } => {
            extra_checks.push("false".to_string());
            format!(
                "(.treeForkingV2 {} {query_count} {challenge_bits} {})",
                lean_nat_list(arities),
                lean_rat_bound(extract_bound)
            )
        }
        HopEvidenceV2::LratUnsatV2 { cnf, steps } => {
            extra_checks.push("false".to_string());
            format!(
                "(.lratUnsatV2 {} {})",
                lean_cnf_formula(cnf),
                lean_lrat_steps(steps)
            )
        }
        HopEvidenceV2::LeanWitnessV2 {
            theorem_name,
            live_verified,
        } => {
            // PC-05 / R2-LEAN-05: fail closed unconditionally for unverified LeanWitnessV2.
            extra_checks.push("false".to_string());
            let _ = live_witnesses;
            format!("(.leanWitnessV2 {} {live_verified})", lean_string(theorem_name))
        }
    }
}
