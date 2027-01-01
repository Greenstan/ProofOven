use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::Expr;

use crate::bound_algebra::{
    canonical_assump_name,
    format_expr_compact,
    parse_bound_ast_with_consts,
    parse_bound_str,
    BoundExpr,
};
use crate::types::HopStatus;

use super::context::ProofContext;
use super::hop_ctx::{HopEnv, HopState};
use super::helpers_builtins::assump_in_cone;

impl<'a> ProofContext<'a> {
    pub(super) fn eval_hop_bad_event(
        &self,
        env: &HopEnv<'_>,
        st: &mut HopState<'_>,
    ) {
        let current_scope = env.current_scope;
        let scoped_consts = env.scoped_consts;
        let headers = env.headers;
        let from_game = env.from_game;
        let to_game = env.to_game;
        let strategy = env.strategy;
        let explicit_loss = &env.explicit_loss;
        let span = env.span;
        let assumption_cone = env.assumption_cone;
        let scheme_notion_ctx = env.scheme_notion_ctx;
        let proof_has_reduce = env.proof_has_reduce;
        let saw_bad_event_hop = &mut *st.saw_bad_event_hop;
        let has_failure = &mut *st.has_failure;
        let diags = &mut *st.diags;
        // Pillar 6.1c (`MUT-BADEVENT-DIFF-OUTSIDE`): reject any bad_event hop where
        // `identical_outside = false` / `identicalOutside = false` / `diff_outside` is declared.
        let diff_outside = strategy.detail.to_ascii_lowercase().contains("diff_outside")
            || strategy
                .detail
                .to_ascii_lowercase()
                .replace(' ', "")
                .contains("identical_outside=false")
            || strategy
                .detail
                .to_ascii_lowercase()
                .replace(' ', "")
                .contains("identicaloutside=false")
            || strategy.args.iter().any(|a| {
                let s = format_expr_compact(&a.node)
                    .to_ascii_lowercase()
                    .replace(' ', "");
                s == "false"
                    || s.contains("identical_outside=false")
                    || s.contains("identicaloutside=false")
                    || s.contains("diff_outside")
                    || matches!(
                        &a.node,
                        Expr::Binary {
                            op: proofoven_syntax::BinOp::Eq,
                            lhs,
                            rhs
                        } if matches!(
                            format_expr_compact(&lhs.node).to_ascii_lowercase().as_str(),
                            "identical_outside" | "identicaloutside"
                        ) && matches!(&rhs.node, Expr::Bool(false))
                    )
            });
        if diff_outside {
            st.status = HopStatus::Failed;
            *has_failure = true;
            st.detail = format!(
                "bad_event hop '{from_game} ~> {to_game}' violates identical-until-bad invariant (identicalOutside = false)"
            );
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_BADEVENT_DIFF_OUTSIDE",
                    OvenVerdict::Burnt,
                    span,
                    st.detail.clone(),
                )
                .with_cause(BurnCause::BoundFalsified)
                .with_repair("Ensure both games execute identically whenever the bad event flag is false."),
            );
        }

        let using_lemma = if !strategy.detail.is_empty()
            && !strategy.detail.contains("identical_outside")
            && !strategy.detail.contains("identicalOutside")
        {
            Some(canonical_assump_name(&strategy.detail))
        } else {
            None
        };

        let is_euf_cma_with_reduce = proof_has_reduce
            && matches!(scheme_notion_ctx, Some((_, "EUF_CMA", true)));
        let has_claimed_stat_term = headers.bound.as_ref().is_some_and(|b| {
            let pb = parse_bound_ast_with_consts(&b.node, scoped_consts);
            !pb.exact_stat_terms.is_empty() || pb.exact_constant.is_pos()
        });
        let slice2_bad_event_form = is_euf_cma_with_reduce && has_claimed_stat_term;
        if using_lemma.is_none() && !slice2_bad_event_form {
            st.status = HopStatus::Failed;
            *has_failure = true;
            st.detail = format!(
                "bad_event hop '{from_game} ~> {to_game}' requires `using <bound_lemma>` justification (or the Slice 2 EUF_CMA guessing-bound form)"
            );
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNSAT_OBLIGATION",
                    OvenVerdict::Burnt,
                    span,
                    st.detail.clone(),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(
                    "Attach a declared justification lemma with `by bad_event(flag) using <bound_lemma> | loss: ...`.",
                ),
            );
        }

        if let Some(ref lem) = using_lemma {
            if !self.known_decls.contains(lem) && !assump_in_cone(lem, assumption_cone) {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!("bad_event justification lemma '{lem}' not declared");
                diags.push(DiagnosticEnvelope::error(
                    "E_PROVER_UNSAT_OBLIGATION",
                    OvenVerdict::Burnt,
                    span,
                    st.detail.clone(),
                ));
            }
        }

        if let Some(exp_b) = explicit_loss {
            if exp_b.is_zero() || exp_b.has_negative_term() {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!(
                    "bad_event hop requires a strictly positive statistical/collision loss, got '{}'",
                    exp_b.format_canonical()
                );
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_BAD_EVENT_INVALID_LOSS",
                        OvenVerdict::Burnt,
                        span,
                        st.detail.clone(),
                    )
                    .with_cause(BurnCause::BoundFalsified),
                );
            } else {
                for k in exp_b.adv_terms.keys() {
                    if !assump_in_cone(&k.name, assumption_cone) {
                        st.status = HopStatus::Failed;
                        *has_failure = true;
                        st.detail = format!(
                            "bad_event loss references undeclared assumption 'Adv({})'",
                            k.name
                        );
                        diags.push(DiagnosticEnvelope::error(
                            "E_PROVER_UNSAT_OBLIGATION",
                            OvenVerdict::Burnt,
                            span,
                            st.detail.clone(),
                        ));
                    }
                }
                if let Some(lem) = &using_lemma {
                    if let Some(lem_b) = self
                        .resolve_lemma_key(current_scope, lem)
                        .and_then(|k| self.lemma_bounds.get(&k))
                    {
                        if !lem_b.is_zero() {
                            let mms = lem_b.check_le(exp_b);
                            if !mms.is_empty() {
                                st.status = HopStatus::Failed;
                                *has_failure = true;
                                st.detail = format!(
                                    "bad_event loss '{}' is below justification lemma '{}' bound '{}'",
                                    exp_b.format_canonical(),
                                    lem,
                                    lem_b.format_canonical()
                                );
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_LEAN_BOUND_MISMATCH",
                                        OvenVerdict::Burnt,
                                        span,
                                        st.detail.clone(),
                                    )
                                    .with_cause(BurnCause::BoundFalsified),
                                );
                            }
                        }
                    }
                }
            }
        } else if let Some(lem) = &using_lemma {
            if let Some(b) = self
                .resolve_lemma_key(current_scope, lem)
                .and_then(|k| self.lemma_bounds.get(&k))
            {
                st.hop_loss = b.clone();
                if st.hop_loss.is_zero() || st.hop_loss.has_negative_term() {
                    st.status = HopStatus::Failed;
                    *has_failure = true;
                    st.detail = format!(
                        "bad_event lemma '{lem}' has zero/negative bound '{}'",
                        st.hop_loss.format_canonical()
                    );
                    diags.push(DiagnosticEnvelope::error(
                        "E_PROVER_BAD_EVENT_INVALID_LOSS",
                        OvenVerdict::Burnt,
                        span,
                        st.detail.clone(),
                    ));
                }
            } else if self.known_decls.contains(lem) {
                st.hop_loss = parse_bound_str("negl(lambda)");
            }
        } else {
        if slice2_bad_event_form {
            // Spec 15 Slice 2: `by bad_event(...)` without inline `| loss:` on an
            // `EUF_CMA` theorem with a positive guessing term in `bound:` defers exact
            // `q_V / 2^tag_bits` verification to Stage 4 `CoreV3Mac`.
            st.hop_loss = BoundExpr::zero();
        } else {
            st.status = HopStatus::Failed;
            *has_failure = true;
            st.detail =
                "bad_event hop requires a non-zero statistical/collision loss expression or justification lemma"
                    .to_string();
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_BAD_EVENT_INVALID_LOSS",
                    OvenVerdict::Burnt,
                    span,
                    st.detail.clone(),
                )
                .with_cause(BurnCause::BoundFalsified),
            );
        }
        }

        // R5-PRV-04: Always enforce that every assumption in `hop_loss` and in the cited
        // lemma's `assuming` header is declared by the citing theorem even when `| loss:` is omitted!
        for k in st.hop_loss.adv_terms.keys() {
            if !assump_in_cone(&k.name, assumption_cone) {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!(
                    "bad_event loss references undeclared assumption 'Adv({})'",
                    k.name
                );
                diags.push(DiagnosticEnvelope::error(
                    "E_PROVER_UNSAT_OBLIGATION",
                    OvenVerdict::Burnt,
                    span,
                    st.detail.clone(),
                ));
            }
        }
        if let Some(lem) = &using_lemma {
            if let Some(lem_assumps) = self
                .resolve_lemma_key(current_scope, lem)
                .and_then(|k| self.lemma_assumptions.get(&k))
            {
                for a in lem_assumps {
                    if !a.is_empty() && !assump_in_cone(a, assumption_cone) {
                        st.status = HopStatus::Failed;
                        *has_failure = true;
                        st.detail = format!(
                            "cited bad_event lemma '{lem}' requires undeclared assumption '{a}'"
                        );
                        diags.push(DiagnosticEnvelope::error(
                            "E_PROVER_UNSAT_OBLIGATION",
                            OvenVerdict::Burnt,
                            span,
                            st.detail.clone(),
                        ));
                    }
                }
            }
        }

        if st.status == HopStatus::Verified {
            if is_euf_cma_with_reduce {
                // S17-A-06: Defer Stage 4 CoreV3Mac verification as Inconclusive, never Verified!
                st.status = HopStatus::Inconclusive;
                *saw_bad_event_hop = true;
            }
            st.detail = format!(
                "identical-until-bad hop{}",
                using_lemma
                    .as_deref()
                    .map(|l| format!(" using '{l}'"))
                    .unwrap_or_default()
            );
        }
    }
}
