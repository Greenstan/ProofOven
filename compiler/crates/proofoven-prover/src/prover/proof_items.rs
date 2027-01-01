use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{Expr, Level, ProofItem, Span, Spanned, TheoremHeaders};

use crate::bound_algebra::{format_expr_compact, parse_bound_ast_with_consts, BoundExpr};
use crate::game_lower::{resolve_local_game, ResolvedGame};
use crate::types::{HopStatus, HopVerification, SchemeNotionClaimInfo};

use super::context::ProofContext;
use super::helpers_ast::find_prob_card_weight;
use super::helpers_decls::endpoint_model_name;

impl<'a> ProofContext<'a> {
    pub(super) fn record_unchecked_rewrite_gap(
        &self,
        detail: &str,
        span: Span,
        admit_count: &mut usize,
        has_underbaked: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        // Opus:RT-4-3 & Opus:RT-3-4: Unchecked rewrites (budget exhaustion, parameterized games,
        // unknown widths, or saturated-without-counterexample e-graphs) are NOT explicit user
        // `admit`s; they fail closed as `Underbaked` (`rc=3`) at every level including L2.
        *admit_count += 1;
        *has_underbaked = true;
        let repair = "Annotate explicit sample widths/moduli (e.g. `k <-$ Bits(128)` or `Z_26`), split the hop into smaller steps, or replace the unchecked rewrite with verified `by egg` / `by reduce ... using <DeclaredReduction>` steps.";
        diags.push(
            DiagnosticEnvelope::error(
                "E_PROVER_UNCHECKED_TACTIC",
                OvenVerdict::Underbaked,
                span,
                format!("unchecked rewrite (fail-closed): {detail}"),
            )
            .with_cause(BurnCause::CapabilityGap)
            .with_repair(repair),
        );
    }

    pub(super) fn record_unchecked_tactic_gap(
        &self,
        tactic_desc: &str,
        span: Span,
        admit_count: &mut usize,
        has_underbaked: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        *admit_count += 1;
        if self.ir.level == Level::L3 || self.cfg.strict_l3 {
            *has_underbaked = true;
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNCHECKED_TACTIC",
                    OvenVerdict::Underbaked,
                    span,
                    format!(
                        "unchecked tactic/claim '{tactic_desc}' is not mechanically verified against Core game IR at L3 (fail-closed as admit-equivalent gap until Core soundness porting lands)"
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair("Replace with mechanically verified `by egg` (no unverified hints) or `by reduce <Assump> using <DeclaredReduction>`, or bake at L2 (PAR-BAKED) until Core soundness porting lands."),
            );
        } else {
            diags.push(
                DiagnosticEnvelope::warning(
                    "W_PROVER_UNCHECKED_TACTIC",
                    span,
                    format!(
                        "unchecked tactic/claim '{tactic_desc}' is not mechanically verified against Core game IR (L2 PAR-BAKED gap until Core soundness porting lands)"
                    ),
                )
                .with_repair("Keep at L2 as an explicit gap or replace with a mechanically checked `by egg` / `by reduce ... using <DeclaredReduction>` step."),
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_cited_lemma_proved(
        &self,
        current_scope: &str,
        lem_name: &str,
        span: Span,
        lemma_proved: &BTreeMap<String, bool>,
        lemma_verdicts: &BTreeMap<String, OvenVerdict>,
        status: &mut HopStatus,
        admit_count: &mut usize,
        has_underbaked: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        let Some(lkey) = self.resolve_lemma_key(current_scope, lem_name) else {
            return;
        };
        if lemma_proved.get(&lkey).copied().unwrap_or(false) {
            return;
        }
        let lv = lemma_verdicts
            .get(&lkey)
            .copied()
            .unwrap_or(OvenVerdict::Underbaked);
        if *status == HopStatus::Verified {
            *status = HopStatus::Admitted;
        }
        *admit_count += 1;
        if self.ir.level == Level::L3 || self.cfg.strict_l3 {
            *has_underbaked = true;
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNPROVED_LEMMA",
                    OvenVerdict::Underbaked,
                    span,
                    format!(
                        "hop references unproved lemma '{lem_name}' (lemma verdict: {lv:?})"
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(format!("Complete the proof of `lemma {lem_name}` before citing it at L3.")),
            );
        } else {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNPROVED_LEMMA",
                    OvenVerdict::ParBaked,
                    span,
                    format!(
                        "hop references unproved lemma '{lem_name}' (lemma verdict: {lv:?})"
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(format!("Complete the proof of `lemma {lem_name}`.")),
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn eval_proof_items(
        &self,
        case_name: &str,
        is_corrupt_case: bool,
        in_declared_sim_case: bool,
        corrupted_parties: &BTreeSet<String>,
        current_scope: &str,
        scoped_consts: &BTreeMap<String, Expr>,
        headers: &TheoremHeaders,
        items: &'a [Spanned<ProofItem>],
        assuming_only: &[String],
        assumption_cone: &[String],
        claim_anchors: &BTreeSet<String>,
        scheme_notion_ctx: Option<(&str, &str, bool)>,
        claimed_bound_str: &str,
        proof_has_reduce: bool,
        saw_bad_event_hop: &mut bool,
        scheme_notion_claim: &mut Option<SchemeNotionClaimInfo>,
        defined_games: &mut BTreeSet<String>,
        local_games: &mut BTreeMap<String, ResolvedGame>,
        local_bound: &mut BTreeSet<String>,
        accum_bound: &mut BoundExpr,
        hops: &mut Vec<HopVerification>,
        hop_is_synthetic: &mut Vec<bool>,
        pending_check_bounds: &mut Vec<(Span, &'a Spanned<Expr>, &'a Spanned<Expr>)>,
        covered_corrupt_parties: &mut BTreeSet<String>,
        has_corrupt_case_branch: &mut bool,
        admit_count: &mut usize,
        has_failure: &mut bool,
        has_underbaked: &mut bool,
        has_weak: &mut bool,
        forked_assumptions: &mut BTreeSet<String>,
        lemma_proved: &BTreeMap<String, bool>,
        lemma_verdicts: &BTreeMap<String, OvenVerdict>,
        checked_simulators: &mut BTreeSet<String>,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        let claim_target_func = headers.claim.as_ref().and_then(|c| match &c.node {
            Expr::Realizes { func, .. } => Some(endpoint_model_name(&func.node)),
            _ => None,
        });
        for item in items {
            match &item.node {
                ProofItem::Game {
                    name,
                    base,
                    patches,
                    body,
                } => {
                    // DS:EXT-GW5-155: Reject proof-local game shadowing an already-declared claim endpoint.
                    if local_games.contains_key(name) && claim_anchors.contains(name) {
                        *has_failure = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_ENDPOINT_MISMATCH",
                                OvenVerdict::Burnt,
                                item.span,
                                format!(
                                    "proof-local game '{name}' shadows enclosing claim endpoint '{name}'"
                                ),
                            )
                            .with_cause(BurnCause::BoundFalsified)
                            .with_repair(format!(
                                "Rename the proof-local intermediate game (do not shadow claim endpoint '{name}')."
                            )),
                        );
                    } else {
                        defined_games.insert(name.clone());
                        // PRF-13: Apply `game H2 = H1 with:` patches for proof-local games too!
                        let resolved = resolve_local_game(base.as_ref(), patches, body, local_games);
                        local_games.insert(name.clone(), resolved);
                    }
                    if is_corrupt_case {
                        for patch in patches {
                            self.check_game_patch_secret_escape(
                                patch,
                                case_name,
                                corrupted_parties,
                                claim_target_func.as_deref(),
                                local_bound,
                                has_failure,
                                diags,
                            );
                        }
                        let mut body_bound = local_bound.clone();
                        self.check_stmts_secret_escape(
                            body,
                            case_name,
                            corrupted_parties,
                            claim_target_func.as_deref(),
                            &mut body_bound,
                            has_failure,
                            diags,
                        );
                    }
                }
                ProofItem::HopChain { start, hops: chain } => {
                    let mut cur_game = format_expr_compact(&start.node);
                    for step in chain {
                        let next_game = format_expr_compact(&step.target.node);
                        let loss_expr = step.loss.as_ref().or(step.strategy.loss.as_deref());
                        if let Some(loss_expr) = loss_expr
                            && let Some((what, sp)) =
                                find_prob_card_weight(&loss_expr.node, loss_expr.span)
                        {
                            *has_failure = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_TYPE_MISMATCH",
                                    OvenVerdict::Burnt,
                                    sp,
                                    format!(
                                        "probability/cardinality expression `{what}` is specification/LaTeX notation only and cannot carry proof weight in `| loss:`"
                                    ),
                                )
                                .with_cause(BurnCause::BoundFalsified)
                                .with_repair(
                                    "Replace the `Pr[...]`/`|...|` proof-weight term with an explicit numeric, asymptotic, or statistical loss bound.",
                                ),
                            );
                        }
                        let explicit_loss =
                            loss_expr.map(|l| parse_bound_ast_with_consts(&l.node, scoped_consts));
                        let (hop, loss) = self.eval_strategy(
                            case_name,
                            is_corrupt_case,
                            in_declared_sim_case,
                            corrupted_parties,
                            current_scope,
                            scoped_consts,
                            headers,
                            &cur_game,
                            &next_game,
                            false,
                            &step.strategy,
                            explicit_loss,
                            step.target.span,
                            assuming_only,
                            assumption_cone,
                            claim_anchors,
                            scheme_notion_ctx,
                            claimed_bound_str,
                            proof_has_reduce,
                            saw_bad_event_hop,
                            scheme_notion_claim,
                            defined_games,
                            local_games,
                            admit_count,
                            has_failure,
                            has_underbaked,
                            has_weak,
                            forked_assumptions,
                            lemma_proved,
                            lemma_verdicts,
                            checked_simulators,
                            diags,
                        );
                        accum_bound.add_assign(&loss);
                        hops.push(hop);
                        hop_is_synthetic.push(false);
                        cur_game = next_game;
                    }
                }
                ProofItem::ByStrategy(strat) => {
                    if let Some(loss_expr) = strat.loss.as_deref()
                        && let Some((what, sp)) =
                            find_prob_card_weight(&loss_expr.node, loss_expr.span)
                    {
                        *has_failure = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Burnt,
                                sp,
                                format!(
                                    "probability/cardinality expression `{what}` is specification/LaTeX notation only and cannot carry proof weight in `| loss:`"
                                ),
                            )
                            .with_cause(BurnCause::BoundFalsified)
                            .with_repair(
                                "Replace the `Pr[...]`/`|...|` proof-weight term with an explicit numeric, asymptotic, or statistical loss bound.",
                            ),
                        );
                    }
                    let explicit_loss = strat
                        .loss
                        .as_deref()
                        .map(|l| parse_bound_ast_with_consts(&l.node, scoped_consts));
                    let (hop, loss) = self.eval_strategy(
                        case_name,
                        is_corrupt_case,
                        in_declared_sim_case,
                        corrupted_parties,
                        current_scope,
                        scoped_consts,
                        headers,
                        "Start",
                        "Goal",
                        true,
                        strat,
                        explicit_loss,
                        item.span,
                        assuming_only,
                        assumption_cone,
                        claim_anchors,
                        scheme_notion_ctx,
                        claimed_bound_str,
                        proof_has_reduce,
                        saw_bad_event_hop,
                        scheme_notion_claim,
                        defined_games,
                        local_games,
                        admit_count,
                        has_failure,
                        has_underbaked,
                        has_weak,
                        forked_assumptions,
                        lemma_proved,
                        lemma_verdicts,
                        checked_simulators,
                        diags,
                    );
                    accum_bound.add_assign(&loss);
                    hops.push(hop);
                    hop_is_synthetic.push(true);
                }
                ProofItem::CheckBound { lhs, rhs } => {
                    // PRF-27: check_bound expressions are proof-weight positions.
                    for (side, e) in [("lhs", lhs), ("rhs", rhs)] {
                        if let Some((what, sp)) = find_prob_card_weight(&e.node, e.span) {
                            *has_failure = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_TYPE_MISMATCH",
                                    OvenVerdict::Burnt,
                                    sp,
                                    format!(
                                        "probability/cardinality expression `{what}` is specification/LaTeX notation only and cannot carry proof weight in `check_bound` {side}"
                                    ),
                                )
                                .with_cause(BurnCause::BoundFalsified)
                                .with_repair(
                                    "Replace the `Pr[...]`/`|...|` proof-weight term with an explicit numeric, asymptotic, or statistical bound expression.",
                                ),
                            );
                        }
                    }
                    // Defer evaluation until all cases & summed/claimed bounds are computed (PRF-04).
                    pending_check_bounds.push((item.span, lhs, rhs));
                }
                ProofItem::Stmt(stmt) => {
                    // Spec 14 PRF-05: Validate proof statements for constant division/modulo by
                    // zero (`E_TYPE_MISMATCH`) and calls to undefined functions (`E_NAME_UNDEFINED`).
                    self.validate_proof_stmt(stmt, item.span, local_bound, diags);
                    if is_corrupt_case {
                        self.check_stmt_secret_escape(
                            stmt,
                            item.span,
                            case_name,
                            corrupted_parties,
                            claim_target_func.as_deref(),
                            local_bound,
                            has_failure,
                            diags,
                        );
                    } else {
                        // Even outside `case corrupt`, reject direct references to unguarded secret
                        // variables inside proof statements when locally unbound.
                        self.check_stmt_secret_escape(
                            stmt,
                            item.span,
                            case_name,
                            corrupted_parties,
                            claim_target_func.as_deref(),
                            local_bound,
                            has_failure,
                            diags,
                        );
                    }
                }
                ProofItem::Case {
                    kind,
                    parties,
                    using,
                    body,
                } => {
                    let nested_corrupt = kind.eq_ignore_ascii_case("corrupt")
                        || kind.eq_ignore_ascii_case("malicious")
                        || kind.eq_ignore_ascii_case("sim");
                    if nested_corrupt {
                        *has_corrupt_case_branch = true;
                        for p in parties {
                            covered_corrupt_parties.insert(p.trim().to_string());
                        }
                    }
                    if let Some(sim_expr) = using {
                        let sim_txt = format_expr_compact(&sim_expr.node);
                        let sim_base = sim_txt.split('(').next().unwrap_or(&sim_txt).trim();
                        if !self.defined_simulators.contains(sim_base) {
                            let nested_label = format!("{}({})", kind, parties.join(", "));
                            *has_underbaked = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_NAME_UNDEFINED",
                                    OvenVerdict::Underbaked,
                                    sim_expr.span,
                                    format!(
                                        "case '{nested_label}' uses undeclared simulator '{sim_base}'"
                                    ),
                                )
                                .with_cause(BurnCause::CapabilityGap)
                                .with_repair(format!(
                                    "Declare `simulator {sim_base} for ... realizing ...:` in scope, or use a declared simulator."
                                )),
                            );
                        }
                    }
                    let nested_in_declared_sim = in_declared_sim_case
                        && (!nested_corrupt
                            || using.as_ref().is_some_and(|u| {
                                let st = format_expr_compact(&u.node);
                                let sb = st.split('(').next().unwrap_or(&st).trim();
                                self.defined_simulators.contains(sb)
                            }));
                    self.eval_proof_items(
                        case_name,
                        is_corrupt_case || nested_corrupt,
                        nested_in_declared_sim,
                        corrupted_parties,
                        current_scope,
                        scoped_consts,
                        headers,
                        body,
                        assuming_only,
                        assumption_cone,
                        claim_anchors,
                        scheme_notion_ctx,
                        claimed_bound_str,
                        proof_has_reduce,
                        saw_bad_event_hop,
                        scheme_notion_claim,
                        defined_games,
                        local_games,
                        local_bound,
                        accum_bound,
                        hops,
                        hop_is_synthetic,
                        pending_check_bounds,
                        covered_corrupt_parties,
                        has_corrupt_case_branch,
                        admit_count,
                        has_failure,
                        has_underbaked,
                        has_weak,
                        forked_assumptions,
                        lemma_proved,
                        lemma_verdicts,
                        checked_simulators,
                        diags,
                    );
                }
            }
        }
    }

}
