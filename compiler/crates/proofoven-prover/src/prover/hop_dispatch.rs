use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{Expr, HopStrategy, Level, Span, TheoremHeaders};

use crate::bound_algebra::{
    canonical_assump_name,
    format_expr_compact,
    parse_bound_ast_with_consts,
    BoundExpr,
};
use crate::game_lower::ResolvedGame;
use crate::types::{HopStatus, HopVerification, SchemeNotionClaimInfo};

use super::context::ProofContext;
use super::hop_ctx::{HopEnv, HopState};
use super::helpers_builtins::expr_string_or_compact;

impl<'a> ProofContext<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn eval_strategy(
        &self,
        case_name: &str,
        is_corrupt_case: bool,
        in_declared_sim_case: bool,
        corrupted_parties: &BTreeSet<String>,
        current_scope: &str,
        scoped_consts: &BTreeMap<String, Expr>,
        headers: &TheoremHeaders,
        from_game: &str,
        to_game: &str,
        is_standalone_by: bool,
        strategy: &HopStrategy,
        explicit_loss: Option<BoundExpr>,
        span: Span,
        assuming_only: &[String],
        assumption_cone: &[String],
        claim_anchors: &BTreeSet<String>,
        scheme_notion_ctx: Option<(&str, &str, bool)>,
        claimed_bound_str: &str,
        proof_has_reduce: bool,
        saw_bad_event_hop: &mut bool,
        scheme_notion_claim: &mut Option<SchemeNotionClaimInfo>,
        defined_games: &BTreeSet<String>,
        local_games: &BTreeMap<String, ResolvedGame>,
        admit_count: &mut usize,
        has_failure: &mut bool,
        has_underbaked: &mut bool,
        has_weak: &mut bool,
        forked_assumptions: &mut BTreeSet<String>,
        lemma_proved: &BTreeMap<String, bool>,
        lemma_verdicts: &BTreeMap<String, OvenVerdict>,
        checked_simulators: &mut BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) -> (HopVerification, BoundExpr) {
        let kind = strategy.kind.as_str();
        // PRF-23: one canonical tactic name each; keep legacy aliases working with a deprecation warning.
        if kind == "rewrite" {
            diags.push(
                DiagnosticEnvelope::warning(
                    "W_DEPRECATED_ATTR",
                    span,
                    "proof tactic alias `rewrite` is deprecated; use canonical `egg`",
                )
                .with_repair("Replace `by rewrite` with `by egg`."),
            );
        }
        if matches!(kind, "agm_extract" | "ggm_extract") {
            let canonical = if kind == "agm_extract" { "agm" } else { "ggm" };
            diags.push(
                DiagnosticEnvelope::warning(
                    "W_DEPRECATED_ATTR",
                    span,
                    format!("proof tactic alias `{kind}` is deprecated; use canonical `{canonical}`"),
                )
                .with_repair(format!("Replace `by {kind}` with `by {canonical}`.")),
            );
        }
        if kind == "sim_synth" {
            diags.push(
                DiagnosticEnvelope::warning(
                    "W_DEPRECATED_ATTR",
                    span,
                    "proof tactic `sim_synth` is deprecated; use the `oven bake --synthesize-sim` CLI flag instead",
                )
                .with_repair("Remove `by sim_synth` and pass `--synthesize-sim` when invoking `oven bake`."),
            );
        }
        for arg in &strategy.args {
            let raw_arg = expr_string_or_compact(&arg.node);
            if matches!(raw_arg.as_str(), "auto" | "game_equiv" | "game_lower") {
                diags.push(
                    DiagnosticEnvelope::warning(
                        "W_DEPRECATED_ATTR",
                        arg.span,
                        format!(
                            "proof tactic argument alias `{raw_arg}` is deprecated; use canonical `canonicalize` instead"
                        ),
                    )
                    .with_repair("Use `by canonicalize` instead of passing the legacy alias argument."),
                );
            }
        }
        let mut status = HopStatus::Verified;
        let proof_trace = None;
        let detail = String::new();
        let hop_loss = explicit_loss.clone().unwrap_or_else(BoundExpr::zero);

        // PRF-22: Check if any strategy argument or detail cites a declared `lemma` that was not proved.
        let mut cited_lemmas_checked: BTreeSet<String> = BTreeSet::new();
        for arg in &strategy.args {
            let txt = expr_string_or_compact(&arg.node);
            let base = txt.split('(').next().unwrap_or(&txt).trim().to_string();
            if let Some(lkey) = self.resolve_lemma_key(current_scope, &base)
                && cited_lemmas_checked.insert(lkey)
            {
                self.check_cited_lemma_proved(
                    current_scope,
                    &base,
                    arg.span,
                    lemma_proved,
                    lemma_verdicts,
                    &mut status,
                    admit_count,
                    has_underbaked,
                    diags,
                );
            }
        }
        let detail_base = canonical_assump_name(&strategy.detail);
        if !detail_base.is_empty()
            && let Some(lkey) = self.resolve_lemma_key(current_scope, &detail_base)
            && cited_lemmas_checked.insert(lkey)
        {
            self.check_cited_lemma_proved(
                current_scope,
                &detail_base,
                span,
                lemma_proved,
                lemma_verdicts,
                &mut status,
                admit_count,
                has_underbaked,
                diags,
            );
        }

        let env = HopEnv {
            case_name,
            is_corrupt_case,
            in_declared_sim_case,
            corrupted_parties,
            current_scope,
            scoped_consts,
            headers,
            from_game,
            to_game,
            is_standalone_by,
            strategy,
            kind,
            explicit_loss: &explicit_loss,
            span,
            assuming_only,
            assumption_cone,
            claim_anchors,
            scheme_notion_ctx,
            claimed_bound_str,
            proof_has_reduce,
            defined_games,
            local_games,
            lemma_proved,
            lemma_verdicts,
        };
        let mut st = HopState {
            status,
            mechanically_verified: false,
            proof_trace,
            reduction_real_trace: None,
            reduction_ideal_trace: None,
            detail,
            hop_loss,
            saw_bad_event_hop,
            scheme_notion_claim,
            admit_count,
            has_failure,
            has_underbaked,
            has_weak,
            forked_assumptions,
            checked_simulators,
            diags,
        };
        match kind {
            "egg" | "rewrite" | "canonicalize" => {
                if self.eval_hop_equiv(&env, &mut st) {
                    return st.into_result(&env);
                }
            }
            "reduce" => self.eval_hop_reduction(&env, &mut st),
            "hybrid" => self.eval_hop_hybrid(&env, &mut st),
            "bad_event" => self.eval_hop_bad_event(&env, &mut st),
            "stat_tvd" | "renyi" => self.eval_hop_stat_tvd(&env, &mut st),
            "forking" => self.eval_hop_forking(&env, &mut st),
            "sim_synth" => self.eval_hop_sim_synth(&env, &mut st),
            "h_coeff" => self.eval_hop_h_coeff(&env, &mut st),
            "indiff" => self.eval_hop_indiff(&env, &mut st),
            "agm" | "agm_extract" | "ggm" | "ggm_extract" => self.eval_hop_agm(&env, &mut st),
            "admit" => {
                *st.admit_count += 1;
                st.status = HopStatus::Admitted;
                if explicit_loss.is_none() {
                    for a in &strategy.args {
                        if let Expr::Binary {
                            op: proofoven_syntax::BinOp::Eq,
                            lhs,
                            rhs,
                        } = &a.node
                        {
                            if format_expr_compact(&lhs.node) == "bound" {
                                st.hop_loss = parse_bound_ast_with_consts(&rhs.node, scoped_consts);
                            }
                        }
                    }
                }
                if self.cfg.strict_l3 || self.ir.level == Level::L3 {
                    *st.has_underbaked = true;
                    st.diags.push(DiagnosticEnvelope::error(
                        "E_L3_ADMIT_FORBIDDEN",
                        OvenVerdict::Underbaked,
                        span,
                        format!(
                            "admit hop '{from_game} ~> {to_game}' is forbidden under L3 verification"
                        ),
                    ));
                    st.detail = "admitted hop rejected under L3".to_string();
                } else {
                    // PRF-24: typecheck already emits W_ADMIT_HOP at L2; avoid a duplicate warning here.
                    if self.ir.level != Level::L2 {
                        st.diags.push(DiagnosticEnvelope::warning(
                            "W_ADMIT_HOP",
                            span,
                            format!(
                                "open admitted hop '{from_game} ~> {to_game}' (PAR-BAKED until discharged)"
                            ),
                        ));
                    }
                    st.detail = "open admitted hop (L2 par-baked)".to_string();
                }
            }
            other => {
                st.status = HopStatus::Failed;
                *st.has_failure = true;
                st.detail = format!("unknown proof strategy '{other}'");
                st.diags.push(DiagnosticEnvelope::error(
                    "E_PROVER_UNKNOWN_STRATEGY",
                    OvenVerdict::Burnt,
                    span,
                    format!("hop '{from_game} ~> {to_game}' uses unknown strategy '{other}'"),
                ));
            }
        }

        // RT3-7-1: Universal soundness guard — reject ANY hop (explicit or inferred,
        // including `by hybrid`) whose `hop_loss` contains a negative term, and sanitize
        // the returned loss so a failed negative hop can NEVER cancel another hop's bound!
        if st.hop_loss.has_negative_term() {
            if st.status != HopStatus::Failed {
                st.status = HopStatus::Failed;
                *st.has_failure = true;
                st.detail = format!(
                    "hop '{from_game} ~> {to_game}' has negative loss '{}'",
                    st.hop_loss.format_canonical()
                );
                st.diags.push(
                    DiagnosticEnvelope::error(
                        "E_LEAN_COST_MISMATCH",
                        OvenVerdict::Burnt,
                        span,
                        st.detail.clone(),
                    )
                    .with_cause(BurnCause::BoundFalsified),
                );
            }
            st.hop_loss = BoundExpr::zero();
        }

        // Spec 15 F3 (PRF-11a..j): Any tactic whose precondition was NOT mechanically verified
        // against concrete game IR endpoints (and which did not already trigger a harder error
        // or explicit `admit`) fails closed as an `admit`-equivalent gap!
        if st.status == HopStatus::Verified && !st.mechanically_verified {
            st.status = HopStatus::Admitted;
            let tactic_label = if strategy.args.is_empty() && strategy.detail.trim().is_empty() {
                format!("by {kind} ({from_game} ~> {to_game})")
            } else if !strategy.detail.trim().is_empty() {
                format!("by {kind} ({}) on {from_game} ~> {to_game}", strategy.detail.trim())
            } else {
                let args_s = strategy
                    .args
                    .iter()
                    .map(|a| format_expr_compact(&a.node))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("by {kind} ({args_s}) on {from_game} ~> {to_game}")
            };
            self.record_unchecked_tactic_gap(
                &tactic_label,
                span,
                st.admit_count,
                st.has_underbaked,
                st.diags,
            );
        }

        st.into_result(&env)
    }
}
