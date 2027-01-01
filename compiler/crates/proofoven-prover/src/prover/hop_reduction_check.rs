use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{Level, Param, Spanned, Stmt, TopDecl};

use crate::game_lower::{check_reduction_hop_with_file_context, ReductionCheckResult};
use crate::types::{HopStatus, SchemeNotionClaimInfo};

use super::context::{ProofContext, ReductionDecl};
use super::hop_ctx::{HopEnv, HopState};
use super::helpers_decls::{stmts_are_non_trivial, extract_primary_reduction_method};

impl<'a> ProofContext<'a> {
    pub(super) fn eval_hop_reduction_endpoints(
        &self,
        env: &HopEnv<'_>,
        st: &mut HopState<'_>,
        target_assump: &str,
        rname: &str,
        rdecl: &ReductionDecl<'a>,
        g_from: Option<&[Spanned<Stmt>]>,
        g_to: Option<&[Spanned<Stmt>]>,
        both_endpoints_are_defined_games: bool,
    ) {
        let from_game = env.from_game;
        let to_game = env.to_game;
        let is_standalone_by = env.is_standalone_by;
        let span = env.span;
        let assuming_only = env.assuming_only;
        let scheme_notion_ctx = env.scheme_notion_ctx;
        let claimed_bound_str = env.claimed_bound_str;
        let local_games = env.local_games;
        let saw_bad_event_hop = &mut *st.saw_bad_event_hop;
        let scheme_notion_claim = &mut *st.scheme_notion_claim;
        let has_failure = &mut *st.has_failure;
        let has_underbaked = &mut *st.has_underbaked;
        let diags = &mut *st.diags;
        if st.status == HopStatus::Verified {
            if (is_standalone_by || !both_endpoints_are_defined_games)
                && matches!(scheme_notion_ctx, Some((_, _, true)))
            {
                if let Some((sname, nname, true)) = scheme_notion_ctx {
                    // Spec 16 VD-06 / D8: a scheme-notion reduction cannot be
                    // marked mechanically verified at Stage 3: there are no
                    // concrete game endpoints for `check_reduction_hop` here,
                    // and Stage 4's V3 semantic certificate is the verifier.
                    // Kimi:RT-1-25: Reject trivial constant-return methods/bodies
                    // such as `distinguish(X, Y, Z): return true`.
                    let has_adversary_method = rdecl.methods.iter().any(|m| {
                        match &m.node {
                            TopDecl::Fn { body, .. } => stmts_are_non_trivial(body),
                            TopDecl::Stmt(s) => {
                                let sp = Spanned::new(s.clone(), m.span);
                                stmts_are_non_trivial(std::slice::from_ref(&sp))
                            }
                            _ => false,
                        }
                    });
                    let non_trivial_body = stmts_are_non_trivial(rdecl.body);
                    if !has_adversary_method && !non_trivial_body {
                        st.status = HopStatus::Failed;
                        *has_underbaked = true;
                        st.detail = format!(
                            "unchecked scheme-notion reduction '{rname}' for '{sname} is {nname}' has no adversary method or implementation"
                        );
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_OPAQUE_REDUCTION",
                                OvenVerdict::Underbaked,
                                span,
                                st.detail.clone(),
                            )
                            .with_cause(BurnCause::CapabilityGap)
                            .with_repair(format!(
                                "Implement the reduction's adversary method (e.g. `distinguish(...)`) mapping scheme '{sname}' to assumption '{target_assump}', or remove the unsupported reduction."
                            )),
                        );
                    } else {
                        *scheme_notion_claim = Some(SchemeNotionClaimInfo {
                            scheme_name: sname.to_string(),
                            notion_name: nname.to_string(),
                            assumption_name: target_assump.to_string(),
                            reduction_name: rname.to_string(),
                            assumptions: assuming_only.to_vec(),
                            has_bad_event_hop: *saw_bad_event_hop,
                            is_hybrid_kem_dem: self
                                .defined_functor_schemes
                                .contains(sname),
                            claimed_bound: claimed_bound_str.to_string(),
                        });
                        st.status = HopStatus::Inconclusive;
                        st.detail = format!(
                            "scheme-notion reduction '{rname}' for '{sname} is {nname}' to '{target_assump}' is structurally linked; endpoint equivalence deferred to Stage 4 V3 semantic certification"
                        );
                    }
                }
            } else if let (Some(from_stmts), Some(to_stmts)) = (g_from, g_to) {
                // DS:EXT-GW5-197: Lower declared reduction `methods` (e.g.
                // `identify(X, Y, Z): return (X, Y, Z)`) consistently with body form.
                let method_stmt_buf: Vec<Spanned<Stmt>>;
                let (eff_params, eff_body): (&[Param], &[Spanned<Stmt>]) =
                    if !rdecl.body.is_empty() {
                        (rdecl.params, rdecl.body)
                    } else if let Some((mparams, mbody)) =
                        extract_primary_reduction_method(rdecl.methods)
                    {
                        (
                            if mparams.is_empty() {
                                rdecl.params
                            } else {
                                mparams
                            },
                            mbody,
                        )
                    } else {
                        method_stmt_buf = rdecl
                            .methods
                            .iter()
                            .filter_map(|m| match &m.node {
                                TopDecl::Stmt(s) => {
                                    Some(Spanned::new(s.clone(), m.span))
                                }
                                _ => None,
                            })
                            .collect();
                        (rdecl.params, method_stmt_buf.as_slice())
                    };
                if !eff_body.is_empty() {
                let assump_base_low = target_assump
                    .split('(')
                    .next()
                    .unwrap_or(&target_assump)
                    .trim()
                    .to_ascii_lowercase();
                let user_games = self
                    .assumption_games
                    .get(&assump_base_low)
                    .map(|(r, i)| (r.as_slice(), i.as_slice()));
                let empty_params: &[String] = &[];
                let empty_types = BTreeMap::new();
                let empty_groups = BTreeSet::new();
                let (from_params, from_types, from_groups, from_non_groups) =
                    local_games
                        .get(from_game)
                        .map(|g| {
                            (
                                g.params.as_slice(),
                                &g.param_types,
                                &g.group_params,
                                &g.non_group_params,
                            )
                        })
                        .unwrap_or((
                            empty_params,
                            &empty_types,
                            &empty_groups,
                            &empty_groups,
                        ));
                let (to_params, to_types, to_groups, to_non_groups) = local_games
                    .get(to_game)
                    .map(|g| {
                        (
                            g.params.as_slice(),
                            &g.param_types,
                            &g.group_params,
                            &g.non_group_params,
                        )
                    })
                    .unwrap_or((
                        empty_params,
                        &empty_types,
                        &empty_groups,
                        &empty_groups,
                    ));
                match check_reduction_hop_with_file_context(
                    &target_assump,
                    user_games,
                    eff_params,
                    eff_body,
                    from_stmts,
                    from_params,
                    from_types,
                    from_groups,
                    from_non_groups,
                    to_stmts,
                    to_params,
                    to_types,
                    to_groups,
                    to_non_groups,
                    &self.impure_fns,
                    &self.file_lower_ctx,
                ) {
                    ReductionCheckResult::Verified {
                        real_trace,
                        ideal_trace,
                        swapped,
                    } => {
                        st.mechanically_verified = true;
                        st.reduction_real_trace = Some(real_trace);
                        st.reduction_ideal_trace = Some(ideal_trace);
                        st.detail = format!(
                            "verified reduction '{rname}' to '{target_assump}' (both real & ideal endpoints proved equivalent{})",
                            if swapped { ", reversed orientation" } else { "" }
                        );
                    }
                    ReductionCheckResult::Mismatch {
                        endpoint,
                        detail: mm_detail,
                    } => {
                        st.status = HopStatus::Failed;
                        *has_failure = true;
                        st.detail = format!(
                            "reduction '{rname}' endpoint mismatch on {endpoint} endpoint for '{from_game} ~> {to_game}': {mm_detail}"
                        );
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_REDUCTION_ENDPOINT_MISMATCH",
                                OvenVerdict::Burnt,
                                span,
                                st.detail.clone(),
                            )
                            .with_cause(BurnCause::BoundFalsified)
                            .with_repair(format!(
                                "Fix `reduction {rname}` so inlining {target_assump}.Real matches '{from_game}' and inlining {target_assump}.Ideal matches '{to_game}'."
                            )),
                        );
                    }
                    ReductionCheckResult::UnsupportedAssumption { assumption } => {
                        if self.ir.level == Level::L3 || self.cfg.strict_l3 {
                            st.status = HopStatus::Failed;
                            *has_failure = true;
                            st.detail = format!(
                                "reduction '{rname}' targets assumption '{assumption}' which has no built-in or user-defined `game Real` / `game Ideal` definitions"
                            );
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_REDUCTION_ENDPOINT_MISMATCH",
                                    OvenVerdict::Burnt,
                                    span,
                                    st.detail.clone(),
                                )
                                .with_cause(BurnCause::BoundFalsified)
                                .with_repair(format!(
                                    "Define `assumption {assumption}:\n  game Real:\n    ...\n  game Ideal:\n    ...`"
                                )),
                            );
                        } else {
                            diags.push(DiagnosticEnvelope::warning(
                                "W_PROVER_OPAQUE_REDUCTION",
                                span,
                                format!(
                                    "assumption '{assumption}' has no game definitions; skipping reduction endpoint check at L2"
                                ),
                            ));
                        }
                    }
                }
                }
            }
        }
    }
}
