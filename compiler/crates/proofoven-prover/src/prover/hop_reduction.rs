use std::collections::BTreeSet;

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{Expr, Level};

use crate::bound_algebra::{
    canonical_assump_name,
    format_expr_compact,
    AdvKey,
    BoundExpr,
    ExactRat,
    SymCoeff,
};
use crate::types::HopStatus;

use super::context::ProofContext;
use super::hop_ctx::{HopEnv, HopState};
use super::helpers_decls::endpoint_model_name;
use super::helpers_builtins::{split_assump_base_and_params, assump_matches, assump_in_cone};

impl<'a> ProofContext<'a> {
    pub(super) fn eval_hop_reduction(
        &self,
        env: &HopEnv<'_>,
        st: &mut HopState<'_>,
    ) {
        let case_name = env.case_name;
        let corrupted_parties = env.corrupted_parties;
        let headers = env.headers;
        let from_game = env.from_game;
        let to_game = env.to_game;
        let strategy = env.strategy;
        let explicit_loss = &env.explicit_loss;
        let span = env.span;
        let assuming_only = env.assuming_only;
        let assumption_cone = env.assumption_cone;
        let scheme_notion_ctx = env.scheme_notion_ctx;
        let local_games = env.local_games;
        let target_assump = if !strategy.detail.is_empty() {
            canonical_assump_name(&strategy.detail)
        } else if let Some(a0) = strategy.args.first() {
            canonical_assump_name(&format_expr_compact(&a0.node))
        } else {
            String::new()
        };

        // Secret escape check in reduction arguments.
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
            st.detail = "secret escape in reduction argument".to_string();
        }

        // Spec 14 PRF-06: Check that the target assumption is resolved (if not already
        // flagged on the theorem's `assuming` header). Fail closed at L2 and L3.
        if !target_assump.is_empty()
            && !assump_in_cone(&target_assump, assuming_only)
            && !self.is_resolved_assumption(&target_assump)
        {
            *st.has_underbaked = true;
            st.diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNKNOWN_ASSUMPTION",
                    OvenVerdict::Underbaked,
                    span,
                    format!(
                        "hop '{from_game} ~> {to_game}' reduces to unknown assumption '{target_assump}' (not declared in scope or registered in std.assump)"
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(format!(
                    "Declare `assumption {}:` in scope or import a standard assumption from `std.assump.*`.",
                    split_assump_base_and_params(&target_assump).0
                )),
            );
        }

        // Target assumption MUST be declared in theorem's `assuming` or `requires`.
        if target_assump.is_empty() || !assump_in_cone(&target_assump, assumption_cone) {
            st.status = HopStatus::Failed;
            *st.has_failure = true;
            st.detail = format!(
                "assumption '{target_assump}' is not declared in theorem's assuming/requires cone"
            );
            st.diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNSAT_OBLIGATION",
                    OvenVerdict::Burnt,
                    span,
                    format!(
                        "hop '{from_game} ~> {to_game}' reduces to undeclared assumption '{target_assump}'"
                    ),
                )
                .with_repair(format!(
                    "Add '{target_assump}' to the theorem's `assuming` or `requires` header."
                )),
            );
        }

        // Validate explicit loss when supplied: must be non-zero, non-negative, declared,
        // and reference `Adv(<target_assump>)` (or a declared underlying assumption for `requires` capabilities).
        if let Some(exp_b) = explicit_loss {
            if exp_b.is_zero() || exp_b.has_negative_term() {
                st.status = HopStatus::Failed;
                *st.has_failure = true;
                st.detail = format!(
                    "reduction to '{target_assump}' cannot claim zero or negative loss '{}'",
                    exp_b.format_canonical()
                );
                st.diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_REDUCE_INVALID_LOSS",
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
                        *st.has_failure = true;
                        st.detail = format!(
                            "reduction loss references undeclared assumption 'Adv({})'",
                            k.name
                        );
                        st.diags.push(DiagnosticEnvelope::error(
                            "E_PROVER_UNSAT_OBLIGATION",
                            OvenVerdict::Burnt,
                            span,
                            st.detail.clone(),
                        ));
                    }
                }
                if !target_assump.is_empty()
                    && assump_in_cone(&target_assump, assuming_only)
                {
                    let references_target = exp_b
                        .adv_terms
                        .keys()
                        .any(|k| assump_matches(&k.name, &target_assump));
                    if !references_target {
                        st.status = HopStatus::Failed;
                        *st.has_failure = true;
                        st.detail = format!(
                            "reduction to '{target_assump}' must reference Adv({target_assump}) in its loss, got '{}'",
                            exp_b.format_canonical()
                        );
                        st.diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_REDUCE_INVALID_LOSS",
                                OvenVerdict::Burnt,
                                span,
                                st.detail.clone(),
                            )
                            .with_cause(BurnCause::BoundFalsified),
                        );
                    } else {
                        // W1-P2-26: Enforce coefficient >= 1 on Adv(target_assump) (reject
                        // fractional reduction losses like `(1 / 10^9) * Adv(DDH(G))`).
                        let linear_target = AdvKey::linear(&target_assump);
                        let mut target_coeff = SymCoeff::default();
                        for (k, c) in &exp_b.adv_terms {
                            if assump_matches(&k.name, &target_assump)
                                && k.root_exponent_le(&linear_target)
                            {
                                target_coeff.add_assign(c);
                            }
                        }
                        let one_coeff = SymCoeff::constant_exact(ExactRat::one());
                        if !one_coeff.is_le(&target_coeff) {
                            st.status = HopStatus::Failed;
                            *st.has_failure = true;
                            st.detail = format!(
                                "reduction to '{target_assump}' cannot claim fractional loss below 1 * Adv({target_assump}), got '{}'",
                                exp_b.format_canonical()
                            );
                            st.diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_REDUCE_INVALID_LOSS",
                                    OvenVerdict::Burnt,
                                    span,
                                    st.detail.clone(),
                                )
                                .with_cause(BurnCause::BoundFalsified),
                            );
                        }
                    }
                } else if !target_assump.is_empty()
                    && exp_b.adv_terms.is_empty()
                    && exp_b.stat_terms.is_empty()
                {
                    st.status = HopStatus::Failed;
                    *st.has_failure = true;
                    st.detail = format!(
                        "reduction to '{target_assump}' requires an Adv(...) or concrete asymptotic loss term, got '{}'",
                        exp_b.format_canonical()
                    );
                    st.diags.push(DiagnosticEnvelope::error(
                        "E_PROVER_REDUCE_INVALID_LOSS",
                        OvenVerdict::Burnt,
                        span,
                        st.detail.clone(),
                    ));
                } else if !target_assump.is_empty() && !exp_b.adv_terms.is_empty() {
                    // W1-P2-26: Also reject fractional Adv(...) loss (< 1) on capability reductions.
                    let linear_any = AdvKey::linear(&target_assump);
                    let mut total_adv_coeff = SymCoeff::default();
                    for (k, c) in &exp_b.adv_terms {
                        if k.root_exponent_le(&linear_any) {
                            total_adv_coeff.add_assign(c);
                        }
                    }
                    let one_coeff = SymCoeff::constant_exact(ExactRat::one());
                    if !one_coeff.is_le(&total_adv_coeff) {
                        st.status = HopStatus::Failed;
                        *st.has_failure = true;
                        st.detail = format!(
                            "reduction to '{target_assump}' cannot claim fractional Adv(...) loss below 1, got '{}'",
                            exp_b.format_canonical()
                        );
                        st.diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_REDUCE_INVALID_LOSS",
                                OvenVerdict::Burnt,
                                span,
                                st.detail.clone(),
                            )
                            .with_cause(BurnCause::BoundFalsified),
                        );
                    }
                }
            }
        } else if !target_assump.is_empty() {
            st.hop_loss = BoundExpr::adv(&target_assump, SymCoeff::constant(1.0));
        }

        if st.status == HopStatus::Verified {
            st.detail = format!("reduced to declared assumption '{target_assump}'");

            // Step 4 — Verifiable `reduction` block two-endpoint equivalence checking.
            let red_name = strategy.args.get(1).map(|a| {
                let raw = format_expr_compact(&a.node);
                raw.split('(').next().unwrap_or(&raw).trim().to_string()
            });
            let g_from = local_games
                .get(from_game)
                .map(|g| g.body.as_slice())
                .filter(|b| !b.is_empty());
            let g_to = local_games
                .get(to_game)
                .map(|g| g.body.as_slice())
                .filter(|b| !b.is_empty());
            let both_endpoints_are_defined_games = g_from.is_some() && g_to.is_some();

            if let Some((rname, rdecl)) = red_name
                .as_deref()
                .and_then(|rn| self.reductions.get(rn).map(|rd| (rn, rd)))
            {
                // PRF-15: Reject reductions missing `for <Assumption>` or with empty body/methods!
                if rdecl.assumption.is_none()
                    || (rdecl.body.is_empty() && rdecl.methods.is_empty())
                {
                    st.status = HopStatus::Failed;
                    *st.has_underbaked = true;
                    st.detail = format!(
                        "reduction '{rname}' is invalid (missing `for <Assumption>` or empty body)"
                    );
                    st.diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_INVALID_REDUCTION",
                            OvenVerdict::Underbaked,
                            span,
                            st.detail.clone(),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Declare `reduction {rname}(ch) for {target_assump}:` with a non-empty body."
                        )),
                    );
                } else if let Some(red_assump_expr) = rdecl.assumption {
                    let red_assump = canonical_assump_name(&format_expr_compact(
                        &red_assump_expr.node,
                    ));
                    if (!target_assump.is_empty()
                        && !assump_matches(&red_assump, &target_assump))
                        || !assump_in_cone(&red_assump, assumption_cone)
                    {
                        st.status = HopStatus::Failed;
                        *st.has_failure = true;
                        st.detail = format!(
                            "reduction '{rname}' is declared for '{red_assump}', which does not match target '{target_assump}' / theorem assumptions"
                        );
                        st.diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_REDUCTION_ENDPOINT_MISMATCH",
                                OvenVerdict::Burnt,
                                span,
                                st.detail.clone(),
                            )
                            .with_cause(BurnCause::BoundFalsified)
                            .with_repair(format!(
                                "Match the reduction header `reduction {rname}(...) for {target_assump}:` with the declared assumption."
                            )),
                        );
                    }
                }

                self.eval_hop_reduction_endpoints(
                    env, st, &target_assump, rname, rdecl, g_from, g_to, both_endpoints_are_defined_games,
                );
            } else {
                let rlabel = red_name.as_deref().unwrap_or("Red");
                let repair_tpl = format!(
                    "Declare a verifiable reduction block:\nreduction {rlabel}(ch) for {target_assump}:\n  return ch"
                );
                if scheme_notion_ctx.is_some()
                    || self.ir.level == Level::L3
                    || self.cfg.strict_l3
                {
                    if scheme_notion_ctx.is_some()
                        || self.cfg.cli_strict
                        || both_endpoints_are_defined_games
                    {
                        st.status = HopStatus::Failed;
                        *st.has_underbaked = true;
                        st.detail = format!(
                            "opaque reduction '{rlabel}' in hop '{from_game} ~> {to_game}' has no `reduction` declaration in scope"
                        );
                        st.diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_OPAQUE_REDUCTION",
                                OvenVerdict::Underbaked,
                                span,
                                st.detail.clone(),
                            )
                            .with_cause(BurnCause::CapabilityGap)
                            .with_repair(repair_tpl),
                        );
                    }
                } else {
                    st.diags.push(
                        DiagnosticEnvelope::warning(
                            "W_PROVER_OPAQUE_REDUCTION",
                            span,
                            format!(
                                "opaque reduction '{rlabel}' in hop '{from_game} ~> {to_game}' has no `reduction` declaration in scope (L2 warning)"
                            ),
                        )
                        .with_repair(repair_tpl),
                    );
                }
            }
        }
    }
}
