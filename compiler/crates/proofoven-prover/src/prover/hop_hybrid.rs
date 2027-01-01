use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};

use crate::bound_algebra::{
    canonical_assump_name,
    format_expr_compact,
    try_extract_hybrid_multiplier,
    BoundExpr,
    SymCoeff,
};
use crate::types::{HopStatus, SchemeNotionClaimInfo};

use super::context::ProofContext;
use super::hop_ctx::{HopEnv, HopState};
use super::helpers_builtins::assump_in_cone;

impl<'a> ProofContext<'a> {
    pub(super) fn eval_hop_hybrid(
        &self,
        env: &HopEnv<'_>,
        st: &mut HopState<'_>,
    ) {
        let current_scope = env.current_scope;
        let from_game = env.from_game;
        let to_game = env.to_game;
        let strategy = env.strategy;
        let explicit_loss = &env.explicit_loss;
        let span = env.span;
        let assuming_only = env.assuming_only;
        let assumption_cone = env.assumption_cone;
        let scheme_notion_ctx = env.scheme_notion_ctx;
        let claimed_bound_str = env.claimed_bound_str;
        let scheme_notion_claim = &mut *st.scheme_notion_claim;
        let has_failure = &mut *st.has_failure;
        let diags = &mut *st.diags;
        let is_functor_ind_cpa = matches!(
            scheme_notion_ctx,
            Some((sname, "IND_CPA", true)) if self.defined_functor_schemes.contains(sname)
        );

        // Check negative loss or undeclared assumptions in explicit loss.
        if let Some(exp_b) = explicit_loss {
            if exp_b.has_negative_term() {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!("hybrid hop has negative loss '{}'", exp_b.format_canonical());
                diags.push(DiagnosticEnvelope::error(
                    "E_LEAN_COST_MISMATCH",
                    OvenVerdict::Burnt,
                    span,
                    st.detail.clone(),
                ));
            }
            for k in exp_b.adv_terms.keys() {
                if !assump_in_cone(&k.name, assumption_cone) {
                    st.status = HopStatus::Failed;
                    *has_failure = true;
                    st.detail = format!(
                        "hybrid loss references undeclared assumption 'Adv({})'",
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
        }

        if is_functor_ind_cpa {
            // Spec 15 Slice 4: Declared functor scheme `claim: S is IND_CPA` proved via `by hybrid`
            // hands off cleanly to Stage 4 `CoreV3Hybrid` (which verifies the 2-step KEM-DEM
            // hybrid ASTs in Rust + Lean 4 and fails closed on any error).
            let using_ref = strategy
                .args
                .get(1)
                .map(|a| canonical_assump_name(&format_expr_compact(&a.node)))
                .unwrap_or_default();
            let ref_known = using_ref.is_empty()
                || using_ref == "Hybrid_KEM_DEM"
                || self.known_decls.contains(&using_ref)
                || assump_in_cone(&using_ref, assumption_cone);
            if !ref_known {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!("hybrid step lemma/assumption '{using_ref}' not found");
                diags.push(DiagnosticEnvelope::error(
                    "E_PROVER_UNSAT_OBLIGATION",
                    OvenVerdict::Burnt,
                    span,
                    format!(
                        "hop '{from_game} ~> {to_game}' references unknown hybrid lemma '{using_ref}'"
                    ),
                ));
            } else if let Some(exp_b) = explicit_loss {
                st.hop_loss = exp_b.clone();
            } else if let Some(step_b) = self
                .resolve_lemma_key(current_scope, &using_ref)
                .and_then(|k| self.lemma_bounds.get(&k))
            {
                let range_expr = strategy.args.first().map(|a| &a.node);
                let mult = match range_expr {
                    Some(re) => match try_extract_hybrid_multiplier(re) {
                        Ok(m) => m,
                        Err(err) => {
                            st.status = HopStatus::Failed;
                            *has_failure = true;
                            st.detail = err.clone();
                            diags.push(DiagnosticEnvelope::error(
                                "E_PROVER_INVALID_HYBRID_RANGE",
                                OvenVerdict::Burnt,
                                span,
                                err,
                            ));
                            SymCoeff::constant_int(0)
                        }
                    },
                    None => SymCoeff::constant(1.0),
                };
                st.hop_loss = step_b.mul_by_coeff(&mult);
            } else {
                let mut sum_adv = BoundExpr::zero();
                for a in assuming_only {
                    if !a.is_empty() {
                        sum_adv.add_assign(&BoundExpr::adv(a, SymCoeff::constant(1.0)));
                    }
                }
                st.hop_loss = sum_adv;
            }

            if st.status == HopStatus::Verified {
                if let Some((sname, "IND_CPA", true)) = scheme_notion_ctx {
                    let first_assump = assuming_only.first().cloned().unwrap_or_default();
                    *scheme_notion_claim = Some(SchemeNotionClaimInfo {
                        scheme_name: sname.to_string(),
                        notion_name: "IND_CPA".to_string(),
                        assumption_name: first_assump,
                        reduction_name: "Hybrid_KEM_DEM".to_string(),
                        assumptions: assuming_only.to_vec(),
                        has_bad_event_hop: false,
                        is_hybrid_kem_dem: true,
                        claimed_bound: claimed_bound_str.to_string(),
                    });
                    // S17-A-06: Defer Stage 4 CoreV3Hybrid verification as Inconclusive, never Verified!
                    st.status = HopStatus::Inconclusive;
                    st.detail = format!(
                        "functor hybrid KEM-DEM proof for '{sname} is IND_CPA' (deferred to CoreV3Hybrid)"
                    );
                }
            }
        } else {
            let range_expr = strategy.args.first().map(|a| &a.node);
            let mult = match range_expr {
                Some(re) => match try_extract_hybrid_multiplier(re) {
                    Ok(m) => m,
                    Err(err) => {
                        st.status = HopStatus::Failed;
                        *has_failure = true;
                        st.detail = err.clone();
                        diags.push(DiagnosticEnvelope::error(
                            "E_PROVER_INVALID_HYBRID_RANGE",
                            OvenVerdict::Burnt,
                            span,
                            err,
                        ));
                        SymCoeff::constant_int(0)
                    }
                },
                None => SymCoeff::var("delta"),
            };
            let using_ref = strategy
                .args
                .get(1)
                .map(|a| canonical_assump_name(&format_expr_compact(&a.node)))
                .unwrap_or_default();

            let using_lemma_key = self.resolve_lemma_key(current_scope, &using_ref);
            let ref_known = using_ref.is_empty()
                || using_lemma_key.is_some()
                || assump_in_cone(&using_ref, assumption_cone);

            if !ref_known {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!("hybrid step lemma/assumption '{using_ref}' not found");
                diags.push(DiagnosticEnvelope::error(
                    "E_PROVER_UNSAT_OBLIGATION",
                    OvenVerdict::Burnt,
                    span,
                    format!(
                        "hop '{from_game} ~> {to_game}' references unknown hybrid lemma '{using_ref}'"
                    ),
                ));
            } else {
                let lemma_step_bound = using_lemma_key
                    .as_deref()
                    .and_then(|k| self.lemma_bounds.get(k))
                    .cloned();
                match (explicit_loss, lemma_step_bound) {
                    (None, Some(step_b)) => {
                        st.hop_loss = step_b.mul_by_coeff(&mult);
                    }
                    (Some(exp_b), Some(step_b)) => {
                        let expected = step_b.mul_by_coeff(&mult);
                        if !step_b.is_zero() {
                            let mms = expected.check_le(&exp_b);
                            if !mms.is_empty() {
                                st.status = HopStatus::Failed;
                                *has_failure = true;
                                let first = &mms[0];
                                st.detail =
                                    format!("hybrid loss undercounted: {}", first.message());
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_LEAN_COST_MISMATCH",
                                        OvenVerdict::Burnt,
                                        span,
                                        format!(
                                            "hybrid hop '{from_game} ~> {to_game}' expected loss '{}' but claimed '{}'",
                                            expected.format_canonical(),
                                            exp_b.format_canonical()
                                        ),
                                    )
                                    .with_cause(BurnCause::BoundFalsified),
                                );
                            }
                        }
                        st.hop_loss = exp_b.clone();
                    }
                    (Some(exp_b), None) => {
                        st.hop_loss = exp_b.clone();
                    }
                    (None, None) => {
                        if using_ref.to_ascii_lowercase().contains("hvzk") {
                            st.hop_loss = BoundExpr::zero();
                        } else if !using_ref.is_empty() {
                            st.hop_loss = BoundExpr::adv(&using_ref, mult.clone());
                        }
                    }
                }
                // R5-PRV-04: Always enforce that every assumption in `hop_loss` AND in the
                // cited lemma's own `assuming` header is declared by the citing theorem,
                // EVEN when `| loss:` is omitted!
                for k in st.hop_loss.adv_terms.keys() {
                    if !assump_in_cone(&k.name, assumption_cone) {
                        st.status = HopStatus::Failed;
                        *has_failure = true;
                        st.detail = format!(
                            "hybrid loss references undeclared assumption 'Adv({})'",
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
                if let Some(lem_assumps) = using_lemma_key
                    .as_deref()
                    .and_then(|k| self.lemma_assumptions.get(k))
                {
                    for a in lem_assumps {
                        if !a.is_empty() && !assump_in_cone(a, assumption_cone) {
                            st.status = HopStatus::Failed;
                            *has_failure = true;
                            st.detail = format!(
                                "cited hybrid lemma '{using_ref}' requires undeclared assumption '{a}'"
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
                if st.status == HopStatus::Verified {
                    st.detail = format!(
                        "hybrid induction over {} using '{}' (multiplier {})",
                        strategy.detail,
                        using_ref,
                        mult.format_inline()
                    );
                }
            }
        }
    }
}
