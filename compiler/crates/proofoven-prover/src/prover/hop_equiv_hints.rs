use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use proofoven_rewrite::{EggBudget, EquivOutcome};
use proofoven_syntax::Level;

use crate::game_lower::{check_adjacent_games_equiv_with_file_context, GameEquivResult};
use crate::types::HopStatus;

use super::context::ProofContext;
use super::hop_ctx::{HopEnv, HopState};
use super::helpers_ast::{real_protocol_name, algebraic_obligation_for_hint};
use super::helpers_otp::protocol_otp_mask_precondition;
use super::helpers_decls::is_egraph_saturation_without_refutation;
use super::helpers_builtins::{assump_in_cone, expr_string_or_compact};

impl<'a> ProofContext<'a> {
    pub(super) fn eval_hop_equiv_hints(
        &self,
        env: &HopEnv<'_>,
        st: &mut HopState<'_>,
        concrete_games_present: bool,
        handled_sexpr: bool,
    ) {
        let case_name = env.case_name;
        let in_declared_sim_case = env.in_declared_sim_case;
        let current_scope = env.current_scope;
        let headers = env.headers;
        let from_game = env.from_game;
        let to_game = env.to_game;
        let is_standalone_by = env.is_standalone_by;
        let strategy = env.strategy;
        let kind = env.kind;
        let span = env.span;
        let assumption_cone = env.assumption_cone;
        let local_games = env.local_games;
        let lemma_proved = env.lemma_proved;
        let lemma_verdicts = env.lemma_verdicts;
        let admit_count = &mut *st.admit_count;
        let has_failure = &mut *st.has_failure;
        let has_underbaked = &mut *st.has_underbaked;
        let diags = &mut *st.diags;
        // 5. High-level `.oven` rewrite hint verification (NO blind whitelist!).
        if handled_sexpr {
            // Already validated S-expr pair above; S17-A-06: defer V3 simulation hops as Inconclusive.
            if st.status == HopStatus::Verified && in_declared_sim_case {
                st.status = HopStatus::Inconclusive;
            }
        } else if strategy.args.is_empty() {
            if in_declared_sim_case && st.status == HopStatus::Verified {
                // Spec 15 Slice 3 / S17-A-06: Inside a declared-simulator `realizes` case,
                // defer exact simulation equivalence to Stage 4 `CoreV3Sim` (never mark
                // `mechanically_verified = true` in Stage 3!).
                st.status = HopStatus::Inconclusive;
                st.detail = format!(
                    "simulation equivalence '{from_game} ~> {to_game}' deferred to CoreV3Sim"
                );
            } else {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!("hop '{from_game} ~> {to_game}' via {kind} has no rewrite rule or S-expression obligation");
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_UNKNOWN_REWRITE",
                        OvenVerdict::Burnt,
                        span,
                        st.detail.clone(),
                    )
                    .with_repair("Supply a registered Lean-sound rewrite rule ID or two CryptoLang s-expressions."),
                );
            }
        } else {
            // PC-01: distributional/masking rewrite hints must have their
            // side conditions checked against the actual protocol when the
            // hop targets a protocol/simulator simulation case.
            let hint_names: Vec<String> = strategy
                .args
                .iter()
                .map(|a| expr_string_or_compact(&a.node))
                .collect();
            let uses_otp_hint = hint_names.iter().any(|h| {
                matches!(
                    h.as_str(),
                    "otp_perfect"
                        | "rw_otp_mask_elim"
                        | "vigenere_otp"
                        | "rw_add_mask_elim"
                        | "rw_xor_mask_left_elim"
                )
            });
            let distributional_hint = hint_names.iter().any(|h| {
                matches!(
                    h.as_str(),
                    "otp_perfect"
                        | "rw_otp_mask_elim"
                        | "vigenere_otp"
                        | "shamir_blind"
                        | "shamir_perfect"
                        | "bijective_reparam"
                        | "rw_add_mask_elim"
                        | "rw_xor_mask_left_elim"
                        | "rw_gexp_blind"
                        | "rw_add_mask_left_elim"
                        | "rw_mul_mask_left_elim"
                )
            });
            if concrete_games_present && distributional_hint {
                if let (Some(rf), Some(rt)) =
                    (local_games.get(from_game), local_games.get(to_game))
                {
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
                        GameEquivResult::CanonIdentical { .. }
                        | GameEquivResult::RewriteProved { .. } => {}
                        GameEquivResult::NotEquivalent {
                            reason,
                            unchecked_reason,
                            ..
                        } => {
                            if let Some(unchecked) = unchecked_reason {
                                st.status = HopStatus::Admitted;
                                st.detail = format!(
                                    "rewrite hint side-condition between '{from_game}' and '{to_game}' failed closed as unchecked: {unchecked}"
                                );
                                self.record_unchecked_rewrite_gap(
                                    &st.detail,
                                    span,
                                    admit_count,
                                    has_underbaked,
                                    diags,
                                );
                            } else if is_egraph_saturation_without_refutation(&reason) {
                                st.status = HopStatus::Inconclusive;
                                st.detail = format!(
                                    "rewrite hint side-condition between '{from_game}' and '{to_game}' incomplete without refutation: {reason}"
                                );
                                self.record_unchecked_rewrite_gap(
                                    &st.detail,
                                    span,
                                    admit_count,
                                    has_underbaked,
                                    diags,
                                );
                            } else {
                                st.status = HopStatus::Failed;
                                *has_failure = true;
                                st.detail = format!(
                                    "rewrite hint side-condition failed between '{from_game}' and '{to_game}': {reason}"
                                );
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_REWRITE_FAIL",
                                        OvenVerdict::Burnt,
                                        span,
                                        st.detail.clone(),
                                    )
                                    .with_repair(
                                        "Make the typed game endpoints satisfy the rewrite rule's width/modulus/independence side conditions, or remove the hint.",
                                    ),
                                );
                            }
                        }
                    }
                }
            }
            if uses_otp_hint
                && in_declared_sim_case
                && self.ir.level == Level::L3
                && !self.defined_simulators.is_empty()
            {
                if let Some(proto_name) = real_protocol_name(from_game) {
                    if let Some(proto_body) = self.protocol_body(&proto_name) {
                        if let Err(reason) = protocol_otp_mask_precondition(proto_body) {
                            st.status = HopStatus::Failed;
                            st.detail = format!(
                                "OTP/mask rewrite hint side-condition failed on protocol '{proto_name}': {reason}"
                            );
                            // The hint is not mechanically justified on this protocol;
                            // fail closed as an unchecked tactic gap (Underbaked) without
                            // marking the hop verified.
                            self.record_unchecked_tactic_gap(
                                &st.detail,
                                span,
                                admit_count,
                                has_underbaked,
                                diags,
                            );
                        }
                    }
                }
            }
            let mut unknown_hints = Vec::new();
            let mut checked_hints = Vec::new();
            for arg in &strategy.args {
                let h = expr_string_or_compact(&arg.node);
                checked_hints.push(h.clone());

                // (a) Registered Lean-sound rule ID in `proofoven-rewrite` manifest.
                if self.is_registered_rewrite_rule(&h) {
                    continue;
                }

                // (b) Domain-level algebraic/distributional obligation compiled to CryptoLang
                //     and actually proved + replayed by `proofoven-rewrite`!
                if let Some((lhs_s, rhs_s)) = algebraic_obligation_for_hint(&h) {
                    match proofoven_rewrite::prove_equiv(lhs_s, rhs_s, EggBudget::default())
                    {
                        EquivOutcome::Proved(trace) => {
                            if let Err(e) = proofoven_rewrite::replay_trace(&trace) {
                                st.status = HopStatus::Failed;
                                *has_failure = true;
                                st.detail = format!("obligation '{h}' trace replay failed: {e}");
                                diags.push(DiagnosticEnvelope::error(
                                    "E_PROVER_REWRITE_REPLAY",
                                    OvenVerdict::Burnt,
                                    arg.span,
                                    st.detail.clone(),
                                ));
                            } else if st.proof_trace.is_none() {
                                st.proof_trace = Some(trace);
                            }
                        }
                        EquivOutcome::NotEquivalent { reason }
                            if is_egraph_saturation_without_refutation(&reason) =>
                        {
                            st.status = HopStatus::Inconclusive;
                            st.detail = format!(
                                "rewrite obligation '{h}' incomplete without refutation: {reason}"
                            );
                            self.record_unchecked_rewrite_gap(
                                &st.detail,
                                arg.span,
                                admit_count,
                                has_underbaked,
                                diags,
                            );
                        }
                        EquivOutcome::BudgetExhausted { reason, .. } => {
                            st.status = HopStatus::Inconclusive;
                            *has_underbaked = true;
                            *admit_count += 1;
                            st.detail = format!(
                                "rewrite obligation '{h}' budget exhausted: {reason}"
                            );
                            diags.push(DiagnosticEnvelope::error(
                                "E_PROVER_REWRITE_BUDGET",
                                OvenVerdict::Underbaked,
                                arg.span,
                                st.detail.clone(),
                            ));
                        }
                        other => {
                            st.status = HopStatus::Failed;
                            *has_failure = true;
                            st.detail = format!(
                                "rewrite obligation '{h}' failed e-graph discharge: {other:?}"
                            );
                            diags.push(DiagnosticEnvelope::error(
                                "E_PROVER_REWRITE_FAIL",
                                OvenVerdict::Burnt,
                                arg.span,
                                st.detail.clone(),
                            ));
                        }
                    }
                    continue;
                }

                // (c) Honest-case ZKP completeness: ONLY valid in `case honest(...)` with ZKP in scope.
                if h == "zkp_complete"
                    && case_name.starts_with("honest")
                    && self.has_zkp_in_scope(headers)
                {
                    continue;
                }

                // (d) Declared zero-loss `lemma` in scope (AUD-PRV-02 + DS:EXT-GW5-155: lexical scope).
                if let Some(lkey) = self.resolve_lemma_key(current_scope, &h) {
                    if lemma_proved.get(&lkey) != Some(&true) {
                        self.check_cited_lemma_proved(
                            current_scope,
                            &h,
                            arg.span,
                            lemma_proved,
                            lemma_verdicts,
                            &mut st.status,
                            admit_count,
                            has_underbaked,
                            diags,
                        );
                    } else {
                        if let Some(lb) = self.lemma_bounds.get(&lkey) {
                            if !lb.is_zero() {
                                st.status = HopStatus::Failed;
                                *has_failure = true;
                                st.detail = format!(
                                    "lemma '{h}' has non-zero bound '{}' and cannot be discharged by exact `egg` hop",
                                    lb.format_canonical()
                                );
                                diags.push(DiagnosticEnvelope::error(
                                    "E_PROVER_REWRITE_NONZERO_LOSS",
                                    OvenVerdict::Burnt,
                                    arg.span,
                                    st.detail.clone(),
                                ));
                            }
                        }
                        if let Some((lem_lhs, lem_rhs)) = self.lemma_claims.get(&lkey) {
                            let ep_match = (lem_lhs == from_game && lem_rhs == to_game)
                                || (lem_lhs == to_game && lem_rhs == from_game);
                            if !ep_match && !is_standalone_by {
                                st.status = HopStatus::Failed;
                                *has_failure = true;
                                st.detail = format!(
                                    "cited lemma '{h}' proves '{lem_lhs} ~ {lem_rhs}', which does not match hop '{from_game} ~> {to_game}'"
                                );
                                diags.push(DiagnosticEnvelope::error(
                                    "E_PROVER_LEMMA_ENDPOINT_MISMATCH",
                                    OvenVerdict::Burnt,
                                    arg.span,
                                    st.detail.clone(),
                                ));
                            }
                        }
                        if let Some(lem_assumps) = self.lemma_assumptions.get(&lkey) {
                            for a in lem_assumps {
                                if !a.is_empty() && !assump_in_cone(a, assumption_cone) {
                                    st.status = HopStatus::Failed;
                                    *has_failure = true;
                                    st.detail = format!(
                                        "cited lemma '{h}' requires undeclared assumption '{a}'"
                                    );
                                    diags.push(DiagnosticEnvelope::error(
                                        "E_PROVER_UNSAT_OBLIGATION",
                                        OvenVerdict::Burnt,
                                        arg.span,
                                        st.detail.clone(),
                                    ));
                                }
                            }
                        }
                    }
                    continue;
                }

                unknown_hints.push(h);
            }

            if !unknown_hints.is_empty() {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!("unregistered rewrite hint(s): {}", unknown_hints.join(", "));
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_UNKNOWN_REWRITE",
                        OvenVerdict::Burnt,
                        span,
                        format!(
                            "hop '{from_game} ~> {to_game}' uses unrecognized/unverified rewrite hint(s): {}",
                            unknown_hints.join(", ")
                        ),
                    )
                    .with_repair("Use a registered Lean-sound rule ID from proofoven-rewrite or explicit CryptoLang s-expressions."),
                );
            } else if st.status == HopStatus::Verified {
                if in_declared_sim_case {
                    st.status = HopStatus::Inconclusive;
                }
                st.detail = format!("verified rewrite obligation(s): {}", checked_hints.join(", "));
            }
        }
    }
}
