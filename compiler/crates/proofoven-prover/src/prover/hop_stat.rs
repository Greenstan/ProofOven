use std::collections::BTreeSet;

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::Expr;

use crate::bound_algebra::{
    canonical_assump_name,
    format_expr_compact,
    parse_bound_ast_with_consts,
    BoundExpr,
    SymCoeff,
};
use crate::types::HopStatus;

use super::context::ProofContext;
use super::hop_ctx::{HopEnv, HopState};
use super::helpers_decls::endpoint_model_name;
use super::helpers_builtins::{split_assump_base_and_params, assump_in_cone};

impl<'a> ProofContext<'a> {
    pub(super) fn eval_hop_stat_tvd(
        &self,
        env: &HopEnv<'_>,
        st: &mut HopState<'_>,
    ) {
        let in_declared_sim_case = env.in_declared_sim_case;
        let scoped_consts = env.scoped_consts;
        let headers = env.headers;
        let from_game = env.from_game;
        let to_game = env.to_game;
        let is_standalone_by = env.is_standalone_by;
        let strategy = env.strategy;
        let kind = env.kind;
        let explicit_loss = &env.explicit_loss;
        let span = env.span;
        let assuming_only = env.assuming_only;
        let has_failure = &mut *st.has_failure;
        let diags = &mut *st.diags;
        // Verify statistical/IT step: no negative loss and no computational `Adv(...)` terms!
        if st.hop_loss.has_negative_term() {
            st.status = HopStatus::Failed;
            *has_failure = true;
            st.detail = format!(
                "stat_tvd hop has negative loss '{}'",
                st.hop_loss.format_canonical()
            );
            diags.push(DiagnosticEnvelope::error(
                "E_PROVER_STAT_TVD_INVALID_LOSS",
                OvenVerdict::Burnt,
                span,
                st.detail.clone(),
            ));
        }

        if !st.hop_loss.adv_terms.is_empty() {
            st.status = HopStatus::Failed;
            *has_failure = true;
            st.detail = format!(
                "stat_tvd hop cannot hide computational advantage term(s) in loss '{}'",
                st.hop_loss.format_canonical()
            );
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_STAT_TVD_COMPUTATIONAL",
                    OvenVerdict::Burnt,
                    span,
                    st.detail.clone(),
                )
                .with_repair("Use `reduce` or `hybrid` for computational assumptions; `stat_tvd` is strictly for statistical/IT bounds."),
            );
        }

        // Check arguments don't smuggle computational assumptions or secret escapes.
        for a in &strategy.args {
            let txt = format_expr_compact(&a.node);
            let parsed_arg = parse_bound_ast_with_consts(&a.node, scoped_consts);
            if !parsed_arg.adv_terms.is_empty()
                || (!assuming_only.is_empty() && assump_in_cone(&txt, assuming_only))
            {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!(
                    "stat_tvd argument '{txt}' references computational assumption; statistical TVD hops cannot rely on computational hardness"
                );
                diags.push(DiagnosticEnvelope::error(
                    "E_PROVER_STAT_TVD_COMPUTATIONAL",
                    OvenVerdict::Burnt,
                    a.span,
                    st.detail.clone(),
                ));
            }
        }

        // Standalone `by stat_tvd` with no explicit loss cannot discharge a computational theorem bound.
        if is_standalone_by && explicit_loss.is_none() {
            if let Some(hb) = &headers.bound {
                let parsed_hb = parse_bound_ast_with_consts(&hb.node, scoped_consts);
                if !parsed_hb.adv_terms.is_empty() {
                    st.status = HopStatus::Failed;
                    *has_failure = true;
                    st.detail = format!(
                        "standalone `by stat_tvd` cannot discharge computational bound '{}'",
                        parsed_hb.format_canonical()
                    );
                    diags.push(DiagnosticEnvelope::error(
                        "E_PROVER_STAT_TVD_COMPUTATIONAL",
                        OvenVerdict::Burnt,
                        span,
                        st.detail.clone(),
                    ));
                }
            }
        }

        if explicit_loss.is_none() {
            let allow_lossless = is_standalone_by
                && (in_declared_sim_case || headers.claim.is_none());
            if !allow_lossless {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!(
                    "`{kind}` hop '{from_game} ~> {to_game}' requires an explicit `| loss: ...` bound (missing loss is not zero)"
                );
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_STAT_TVD_INVALID_LOSS",
                        OvenVerdict::Burnt,
                        span,
                        st.detail.clone(),
                    )
                    .with_cause(BurnCause::BoundFalsified)
                    .with_repair("Add an explicit non-negative `| loss: <bound>` to the statistical hop."),
                );
            }
            st.hop_loss = BoundExpr::zero();
        }
        if st.status == HopStatus::Verified {
            if in_declared_sim_case && kind == "stat_tvd" {
                // S17-A-06: Defer Stage 4 CoreV3Sim verification as Inconclusive, never Verified!
                st.status = HopStatus::Inconclusive;
                st.detail = format!(
                    "statistical TVD simulation hop '{from_game} ~> {to_game}' deferred to CoreV3Sim"
                );
            } else {
                st.detail = "statistical TVD hop verified".to_string();
            }
        }
    }

    pub(super) fn eval_hop_forking(
        &self,
        env: &HopEnv<'_>,
        st: &mut HopState<'_>,
    ) {
        let headers = env.headers;
        let from_game = env.from_game;
        let to_game = env.to_game;
        let strategy = env.strategy;
        let explicit_loss = &env.explicit_loss;
        let span = env.span;
        let assumption_cone = env.assumption_cone;
        let has_failure = &mut *st.has_failure;
        let forked_assumptions = &mut *st.forked_assumptions;
        let diags = &mut *st.diags;
        let target_assump = strategy
            .args
            .first()
            .map(|a| canonical_assump_name(&format_expr_compact(&a.node)))
            .unwrap_or_default();
        if !target_assump.is_empty() {
            forked_assumptions.insert(target_assump.clone());
        }

        // 1. Forking lemma REQUIRES a ROM oracle or Fiat-Shamir transform in scope.
        if !self.has_rom_or_fs_in_scope(headers) {
            st.status = HopStatus::Failed;
            *has_failure = true;
            st.detail = "forking-lemma hop requires a ROM oracle or FiatShamir transform in scope"
                .to_string();
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_FORKING_REQUIRES_ROM",
                    OvenVerdict::Burnt,
                    span,
                    format!(
                        "hop '{from_game} ~> {to_game}' invokes `forking` without a ROM oracle or FiatShamir transform in scope"
                    ),
                )
                .with_repair("Declare `in ROM(H)` on the theorem `threat` header or add a `ROM` / `FiatShamir` oracle in scope."),
            );
        }

        // 2. Target assumption must be declared in `assuming` or `requires`.
        if target_assump.is_empty() || !assump_in_cone(&target_assump, assumption_cone) {
            st.status = HopStatus::Failed;
            *has_failure = true;
            st.detail = format!(
                "forking target assumption '{target_assump}' is not declared in theorem's assuming/requires cone"
            );
            diags.push(DiagnosticEnvelope::error(
                "E_PROVER_UNSAT_OBLIGATION",
                OvenVerdict::Burnt,
                span,
                st.detail.clone(),
            ));
        }

        // 3. Require a strictly non-zero, non-negative loss term with a root exponent
        //    (`exp_den >= 2`, `exp_num * 2 <= exp_den`, i.e. `sqrt(...)`) specifically
        //    on the forked target assumption (`AUD-PRV-03`, `H6`).
        if let Some(exp_b) = explicit_loss {
            let target_key = proofoven_ir::assumptions::normalize_ident_key(&target_assump);
            let target_base = split_assump_base_and_params(&target_assump).0;
            let target_base_key =
                proofoven_ir::assumptions::normalize_ident_key(target_base);
            let target_has_parens = target_assump.contains('(');
            let matches_target = |k: &crate::bound_algebra::AdvKey| {
                let k_canon = canonical_assump_name(&k.name);
                let k_key = proofoven_ir::assumptions::normalize_ident_key(&k_canon);
                if !target_key.is_empty() && k_key == target_key {
                    return true;
                }
                let k_base = split_assump_base_and_params(&k_canon).0;
                let k_base_key = proofoven_ir::assumptions::normalize_ident_key(k_base);
                let k_has_parens = k_canon.contains('(');
                !target_base_key.is_empty()
                    && k_base_key == target_base_key
                    && (!target_has_parens || !k_has_parens)
            };
            let has_root_exp = exp_b.adv_terms.keys().any(|k| {
                matches_target(k) && k.exp_den >= 2 && k.exp_num.saturating_mul(2) <= k.exp_den
            });
            if exp_b.is_zero() || exp_b.has_negative_term() || !has_root_exp {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = if !has_root_exp && !exp_b.is_zero() && !exp_b.has_negative_term()
                {
                    format!(
                        "forking hop requires a root loss term (e.g. sqrt(Adv(...))), got linear '{}'",
                        exp_b.format_canonical()
                    )
                } else {
                    format!(
                        "forking hop requires a non-zero loss term, got '{}'",
                        exp_b.format_canonical()
                    )
                };
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_FORKING_INVALID_LOSS",
                        OvenVerdict::Burnt,
                        span,
                        st.detail.clone(),
                    )
                    .with_cause(BurnCause::BoundFalsified),
                );
            }
        } else if !target_assump.is_empty() {
            st.hop_loss = BoundExpr::adv_sqrt(&target_assump, SymCoeff::var("q_H"));
        }

        if st.status == HopStatus::Verified {
            st.detail =
                format!("forking-lemma hop (alpha = 1/2 root loss on '{target_assump}')");
        }
    }

    pub(super) fn eval_hop_sim_synth(
        &self,
        env: &HopEnv<'_>,
        st: &mut HopState<'_>,
    ) {
        let case_name = env.case_name;
        let corrupted_parties = env.corrupted_parties;
        let headers = env.headers;
        let strategy = env.strategy;
        let has_failure = &mut *st.has_failure;
        let checked_simulators = &mut *st.checked_simulators;
        let diags = &mut *st.diags;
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
                diags,
            );
            let sim_txt = format_expr_compact(&a.node);
            let sim_base = sim_txt.split('(').next().unwrap_or(&sim_txt).trim();
            if let Some((_, sim_body)) = self.simulators.get(sim_base) {
                checked_simulators.insert(sim_base.to_string());
                let mut sim_lb = BTreeSet::new();
                self.check_stmts_secret_escape(
                    sim_body,
                    &format!("{case_name} / simulator {sim_base}"),
                    corrupted_parties,
                    claim_target_func.as_deref(),
                    &mut sim_lb,
                    &mut esc,
                    diags,
                );
            }
        }
        if esc {
            st.status = HopStatus::Failed;
            *has_failure = true;
            st.detail = "simulator secret escape detected".to_string();
        } else {
            st.detail = "simulator synthesis hop validated".to_string();
        }
    }
}
