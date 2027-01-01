use std::collections::BTreeSet;

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_rewrite::{EggBudget, EquivOutcome};
use proofoven_syntax::Expr;

use crate::bound_algebra::BoundExpr;
use crate::game_lower::{check_adjacent_games_equiv_with_file_context, GameEquivResult};
use crate::types::HopStatus;

use super::context::ProofContext;
use super::hop_ctx::{HopEnv, HopState};
use super::helpers_decls::{endpoint_model_name, is_egraph_saturation_without_refutation};
use super::helpers_builtins::expr_string_or_compact;

impl<'a> ProofContext<'a> {
    pub(super) fn eval_hop_equiv(
        &self,
        env: &HopEnv<'_>,
        st: &mut HopState<'_>,
    ) -> bool {
        let case_name = env.case_name;
        let is_corrupt_case = env.is_corrupt_case;
        let corrupted_parties = env.corrupted_parties;
        let headers = env.headers;
        let from_game = env.from_game;
        let to_game = env.to_game;
        let strategy = env.strategy;
        let explicit_loss = &env.explicit_loss;
        let span = env.span;
        let claim_anchors = env.claim_anchors;
        let defined_games = env.defined_games;
        let local_games = env.local_games;
        // 1. Exact equivalence MUST have loss == 0 (never non-zero or negative!).
        if let Some(loss) = explicit_loss {
            if !loss.is_zero() || loss.has_negative_term() {
                st.status = HopStatus::Failed;
                *st.has_failure = true;
                st.detail = format!(
                    "rewrite hop '{from_game} ~> {to_game}' claims non-zero loss '{}'",
                    loss.format_canonical()
                );
                st.diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_REWRITE_NONZERO_LOSS",
                        OvenVerdict::Burnt,
                        span,
                        st.detail.clone(),
                    )
                    .with_cause(BurnCause::BoundFalsified)
                    .with_repair("`by egg` / `by rewrite` only proves exact (0-loss) equivalences."),
                );
                if loss.has_negative_term() {
                    st.hop_loss = BoundExpr::zero();
                }
            }
        }

        // 2. Validate that both game endpoints exist or are canonical anchors / claim endpoints.
        if !self.is_valid_game_ref(from_game, defined_games, claim_anchors)
            || !self.is_valid_game_ref(to_game, defined_games, claim_anchors)
        {
            st.status = HopStatus::Failed;
            *st.has_failure = true;
            st.detail = format!(
                "rewrite hop references undefined game endpoint(s): '{from_game}' ~> '{to_game}'"
            );
            st.diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNKNOWN_GAME",
                    OvenVerdict::Burnt,
                    span,
                    st.detail.clone(),
                )
                .with_repair("Define intermediate games with `game H = ...` or use canonical Real/Ideal/H*/G* anchors."),
            );
        }

        // 3. Check secret escape in strategy arguments when inside a corrupt/simulator case.
        if is_corrupt_case {
            let mut lb = BTreeSet::new();
            let mut esc = false;
            let claim_target_func = headers.claim.as_ref().and_then(|c| match &c.node {
                Expr::Realizes { func, .. } => Some(endpoint_model_name(&func.node)),
                _ => None,
            });
            for a in &strategy.args {
                self.check_expr_secret_escape(
                    &a.node,
                    a.span,
                    case_name,
                    corrupted_parties,
                    claim_target_func.as_deref(),
                    &mut lb,
                    &mut esc,
                    st.diags,
                );
            }
            if esc {
                st.status = HopStatus::Failed;
                *st.has_failure = true;
                st.detail = "secret escape in rewrite hop arguments".to_string();
            }
        }

        // 3b. Pillar 6.1a — Direct `.oven` game AST canonicalization & lowering:
        // When both `from_game` and `to_game` are concrete `.oven` `game` ASTs in scope
        // and no explicit S-expr rewrite args (or `canonicalize`/`auto`/`game_equiv`) are given,
        // canonicalize and lower directly into `CryptoExpr` + `proofoven-rewrite`!
        let concrete_games_present =
            local_games.contains_key(from_game) && local_games.contains_key(to_game);
        let wants_direct_game_lower = strategy.args.is_empty()
            || (strategy.args.len() == 1
                && matches!(
                    expr_string_or_compact(&strategy.args[0].node).as_str(),
                    "canonicalize" | "auto" | "game_equiv" | "game_lower"
                ));
        if wants_direct_game_lower {
            let g_from = local_games.get(from_game);
            let g_to = local_games.get(to_game);
            if let (Some(rf), Some(rt)) = (g_from, g_to) {
                // R3-PRV-09: Reject games with broken `with:` patches, unknown bases, or cycles.
                if !rf.patch_errors.is_empty() || !rt.patch_errors.is_empty() {
                    let all_errs: Vec<String> = rf
                        .patch_errors
                        .iter()
                        .chain(rt.patch_errors.iter())
                        .cloned()
                        .collect();
                    st.status = HopStatus::Failed;
                    *st.has_failure = true;
                    st.detail = format!(
                        "invalid game patch/inheritance on '{from_game} ~> {to_game}': {}",
                        all_errs.join("; ")
                    );
                    st.diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_INVALID_GAME_PATCH",
                            OvenVerdict::Burnt,
                            span,
                            st.detail.clone(),
                        )
                        .with_cause(BurnCause::BoundFalsified),
                    );
                    st.proof_trace = None;
                    return true;
                }
                let mut p1 = rf.params.clone();
                p1.extend(self.impure_fns.iter().cloned());
                let mut p2 = rt.params.clone();
                p2.extend(self.impure_fns.iter().cloned());
                match check_adjacent_games_equiv_with_file_context(
                    &rf.body,
                    &p1,
                    &rf.param_types,
                    &rf.group_params,
                    &rf.non_group_params,
                    &rt.body,
                    &p2,
                    &rt.param_types,
                    &rt.group_params,
                    &rt.non_group_params,
                    &self.file_lower_ctx,
                ) {
                    GameEquivResult::CanonIdentical { lhs_expr, .. } => {
                        if st.status == HopStatus::Verified {
                            st.detail = format!(
                                "direct game AST canonicalization proved {from_game} == {to_game} ({})",
                                lhs_expr.to_sexp()
                            );
                        }
                        st.proof_trace = Some(proofoven_rewrite::RewriteProofTrace {
                                    lhs: lhs_expr.to_sexp(),
                                    rhs: lhs_expr.to_sexp(),
                                    steps: Vec::new(),
                                    used_rules: vec!["rw_game_alpha_rename".to_string()],
                                    replayed_valid: true,
                                    reversed: false,
                                });
                    return true;
                    }
                    GameEquivResult::RewriteProved { trace, .. } => {
                        if st.status == HopStatus::Verified {
                            st.detail = format!(
                                "direct game AST lowering proved {from_game} == {to_game} in {} rewrite step(s)",
                                trace.steps.len()
                            );
                        }
                        st.proof_trace = Some(trace);
                    return true;
                    }
                    GameEquivResult::NotEquivalent {
                        reason,
                        unchecked_reason,
                        ..
                    } => {
                        if let Some(unchecked) = unchecked_reason {
                            st.status = HopStatus::Admitted;
                            st.detail = format!(
                                "direct game lowering between '{from_game}' and '{to_game}' failed closed as unchecked: {unchecked}"
                            );
                            self.record_unchecked_rewrite_gap(
                                &st.detail,
                                span,
                                st.admit_count,
                                st.has_underbaked,
                                st.diags,
                            );
                        } else if is_egraph_saturation_without_refutation(&reason) {
                            st.status = HopStatus::Inconclusive;
                            st.detail = format!(
                                "direct game lowering between '{from_game}' and '{to_game}' incomplete without refutation: {reason}"
                            );
                            self.record_unchecked_rewrite_gap(
                                &st.detail,
                                span,
                                st.admit_count,
                                st.has_underbaked,
                                st.diags,
                            );
                        } else {
                            st.status = HopStatus::Failed;
                            *st.has_failure = true;
                            st.detail = format!(
                                "direct game lowering failed to equate '{from_game}' and '{to_game}': {reason}"
                            );
                            st.diags.push(DiagnosticEnvelope::error(
                                "E_PROVER_REWRITE_FAIL",
                                OvenVerdict::Burnt,
                                span,
                                st.detail.clone(),
                            ));
                        }
                        st.proof_trace = None;
                    return true;
                    }
                }
            }
        }

        // 4. Two S-expression arguments: MUST pass `proofoven_rewrite::prove_equiv` + `replay_trace`
        //    (still falls through to Spec 15 F3 because standalone S-exprs are not bound to the endpoint game ASTs).
        let mut handled_sexpr = false;
        if strategy.args.len() == 2 {
            let a0 = expr_string_or_compact(&strategy.args[0].node);
            let a1 = expr_string_or_compact(&strategy.args[1].node);
            if a0.starts_with('(') || a1.starts_with('(') {
                handled_sexpr = true;
                match proofoven_rewrite::prove_equiv(&a0, &a1, EggBudget::default()) {
                    EquivOutcome::Proved(trace) => {
                        if let Err(e) = proofoven_rewrite::replay_trace(&trace) {
                            st.status = HopStatus::Failed;
                            *st.has_failure = true;
                            st.detail = format!("rewrite trace replay failed: {e}");
                            st.diags.push(DiagnosticEnvelope::error(
                                "E_PROVER_REWRITE_REPLAY",
                                OvenVerdict::Burnt,
                                span,
                                st.detail.clone(),
                            ));
                        } else {
                            if st.status == HopStatus::Verified {
                                st.detail = format!(
                                    "proved equivalent in {} rewrite step(s)",
                                    trace.steps.len()
                                );
                            }
                            st.proof_trace = Some(trace);
                        }
                    }
                    EquivOutcome::NotEquivalent { reason } => {
                        if is_egraph_saturation_without_refutation(&reason) {
                            st.status = HopStatus::Inconclusive;
                            st.detail = format!("rewrite equivalence incomplete without refutation: {reason}");
                            self.record_unchecked_rewrite_gap(
                                &st.detail,
                                span,
                                st.admit_count,
                                st.has_underbaked,
                                st.diags,
                            );
                        } else {
                            st.status = HopStatus::Failed;
                            *st.has_failure = true;
                            st.detail = format!("rewrite equivalence failed: {reason}");
                            st.diags.push(DiagnosticEnvelope::error(
                                "E_PROVER_REWRITE_FAIL",
                                OvenVerdict::Burnt,
                                span,
                                st.detail.clone(),
                            ));
                        }
                    }
                    EquivOutcome::BudgetExhausted { reason, .. } => {
                        st.status = HopStatus::Inconclusive;
                        *st.has_underbaked = true;
                        *st.admit_count += 1;
                        st.detail = format!("rewrite budget exhausted: {reason}");
                        st.diags.push(DiagnosticEnvelope::error(
                            "E_PROVER_REWRITE_BUDGET",
                            OvenVerdict::Underbaked,
                            span,
                            st.detail.clone(),
                        ));
                    }
                    EquivOutcome::SideConditionRejected { code, reason, .. } => {
                        st.status = HopStatus::Failed;
                        *st.has_failure = true;
                        st.detail =
                            format!("rewrite side-condition rejected ({code}): {reason}");
                        st.diags.push(DiagnosticEnvelope::error(
                            code,
                            OvenVerdict::Burnt,
                            span,
                            st.detail.clone(),
                        ));
                    }
                }
            }
        }
        self.eval_hop_equiv_hints(env, st, concrete_games_present, handled_sexpr);
        false
    }
}
