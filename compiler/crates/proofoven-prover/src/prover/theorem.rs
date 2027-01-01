use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{Expr, ProofItem, Span, Spanned, Stmt, TheoremHeaders, TopDecl};

use crate::bound_algebra::{format_expr_compact, BoundExpr};
use crate::game_lower::{collect_resolved_games, ResolvedGame};
use crate::types::{HopVerification, TheoremProofReport};

use super::context::ProofContext;
use super::helpers_decls::{collect_consts_from_decls, endpoint_model_name};
use super::helpers_params::{scoped_decls_for_theorem, normalize_case_key};

pub(super) struct TheoremAccum {
    pub(super) diags: Vec<DiagnosticEnvelope>,
    pub(super) hops: Vec<HopVerification>,
    pub(super) hop_is_synthetic: Vec<bool>,
    pub(super) admit_count: usize,
    pub(super) has_failure: bool,
    pub(super) has_underbaked: bool,
    pub(super) has_weak_hop: bool,
    pub(super) forked_assumptions: BTreeSet<String>,
}

impl<'a> ProofContext<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn verify_decl(
        &self,
        name: &str,
        is_lemma: bool,
        current_scope: &str,
        headers: &TheoremHeaders,
        proof: &'a [Spanned<ProofItem>],
        inline_refine: &[Spanned<Stmt>],
        span: Span,
        lemma_proved: &BTreeMap<String, bool>,
        lemma_verdicts: &BTreeMap<String, OvenVerdict>,
        checked_simulators: &mut BTreeSet<String>,
    ) -> TheoremProofReport {
        let (scoped_decl_refs, _) = scoped_decls_for_theorem(&self.ir.ast.items, span);
        let scoped_consts = collect_consts_from_decls(&scoped_decl_refs);
        let mut acc = TheoremAccum {
            diags: Vec::new(),
            hops: Vec::new(),
            hop_is_synthetic: Vec::new(),
            admit_count: 0,
            has_failure: false,
            has_underbaked: false,
            has_weak_hop: false,
            forked_assumptions: BTreeSet::new(),
        };
        let mut hdr = self.check_theorem_headers(
            name,
            is_lemma,
            headers,
            proof,
            inline_refine,
            &scoped_consts,
            span,
            checked_simulators,
            &mut acc,
        );
        let scheme_notion_ctx_ref: Option<(&str, &str, bool)> = hdr
            .scheme_notion_ctx
            .as_ref()
            .map(|(s, n, ok)| (s.as_str(), n.as_str(), *ok));
        let mut saw_bad_event_hop = false;
        let mut case_bounds: Vec<BoundExpr> = Vec::new();
        let mut case_bound_map: BTreeMap<String, BoundExpr> = BTreeMap::new();
        let mut pending_check_bounds: Vec<(Span, &'a Spanned<Expr>, &'a Spanned<Expr>)> = Vec::new();
        let mut covered_corrupt_parties: BTreeSet<String> = BTreeSet::new();
        let mut has_corrupt_case_branch = false;
        let mut top_bound = BoundExpr::zero();
        let mut saw_case = false;
        let mut all_case_labels: Vec<String> = Vec::new();
        let mut defined_games: BTreeSet<String> = BTreeSet::new();
        for d in &scoped_decl_refs {
            if let TopDecl::Game { name: gname, .. } = &d.node {
                defined_games.insert(gname.clone());
            }
        }
        for qname in self.qualified_games.keys() {
            defined_games.insert(qname.clone());
        }
        let mut local_games: BTreeMap<String, ResolvedGame> =
            collect_resolved_games(&scoped_decl_refs);
        for (qname, g) in &self.qualified_games {
            local_games
                .entry(qname.clone())
                .or_insert_with(|| g.clone());
        }
        let mut top_local_bound: BTreeSet<String> = BTreeSet::new();
        let empty_corrupted = BTreeSet::new();

        for item in proof {
            match &item.node {
                ProofItem::Case {
                    kind,
                    parties,
                    using,
                    body,
                } => {
                    saw_case = true;
                    let case_label = format!("{}({})", kind, parties.join(", "));
                    all_case_labels.push(case_label.clone());
                    let is_corrupt_case = kind.eq_ignore_ascii_case("corrupt")
                        || kind.eq_ignore_ascii_case("malicious")
                        || kind.eq_ignore_ascii_case("sim");
                    let corrupted_parties: BTreeSet<String> = if is_corrupt_case {
                        has_corrupt_case_branch = true;
                        for p in parties {
                            covered_corrupt_parties.insert(p.trim().to_string());
                        }
                        parties.iter().cloned().collect()
                    } else {
                        BTreeSet::new()
                    };

                    if let Some(sim_expr) = using {
                        let sim_txt = format_expr_compact(&sim_expr.node);
                        let claim_target_func = headers.claim.as_ref().and_then(|c| match &c.node {
                            Expr::Realizes { func, .. } => Some(endpoint_model_name(&func.node)),
                            _ => None,
                        });
                        // Check inline simulator expression for direct secret escapes.
                        let mut local_bound = BTreeSet::new();
                        self.check_expr_secret_escape(
                            &sim_expr.node,
                            sim_expr.span,
                            &case_label,
                            &corrupted_parties,
                            claim_target_func.as_deref(),
                            &mut local_bound,
                            &mut acc.has_failure,
                            &mut acc.diags,
                        );
                        // `using Sim` must refer to a declared simulator (PRF-08).
                        let sim_base = sim_txt.split('(').next().unwrap_or(&sim_txt).trim();
                        if let Some((_, sim_body)) = self.simulators.get(sim_base) {
                            checked_simulators.insert(sim_base.to_string());
                            let mut sim_bound = BTreeSet::new();
                            self.check_stmts_secret_escape(
                                sim_body,
                                &format!("{case_label} / simulator {sim_base}"),
                                &corrupted_parties,
                                claim_target_func.as_deref(),
                                &mut sim_bound,
                                &mut acc.has_failure,
                                &mut acc.diags,
                            );
                            // DS:EXT-GW5-139: Validate `simulator Sim for Proto realizing Func`
                            // matches `claim: P realizes F`.
                            if let Some(claim) = &headers.claim {
                                if let Expr::Realizes { proto, func } = &claim.node {
                                    let claim_p = endpoint_model_name(&proto.node);
                                    let claim_f = endpoint_model_name(&func.node);
                                    if let Some((sim_p, sim_f)) = self.simulator_targets.get(sim_base)
                                    {
                                        if sim_p != &claim_p || sim_f != &claim_f {
                                            acc.has_failure = true;
                                            acc.diags.push(
                                                DiagnosticEnvelope::error(
                                                    "E_PROVER_ENDPOINT_MISMATCH",
                                                    OvenVerdict::Burnt,
                                                    sim_expr.span,
                                                    format!(
                                                        "simulator '{sim_base}' is declared `for {sim_p} realizing {sim_f}`, which does not match theorem claim '{claim_p} realizes {claim_f}'"
                                                    ),
                                                )
                                                .with_cause(BurnCause::BoundFalsified)
                                                .with_repair(format!(
                                                    "Declare `simulator {sim_base} for {claim_p} realizing {claim_f}:` or use a simulator targeting '{claim_p} realizes {claim_f}'."
                                                )),
                                            );
                                        }
                                    }
                                }
                            }
                        } else {
                            acc.has_underbaked = true;
                            acc.diags.push(
                                DiagnosticEnvelope::error(
                                    "E_NAME_UNDEFINED",
                                    OvenVerdict::Underbaked,
                                    sim_expr.span,
                                    format!(
                                        "case '{case_label}' uses undeclared simulator '{sim_base}'"
                                    ),
                                )
                                .with_cause(BurnCause::CapabilityGap)
                                .with_repair(format!(
                                    "Declare `simulator {sim_base} for ... realizing ...:` in scope, or use a declared simulator."
                                )),
                            );
                        }
                    }

                    let mut case_sum = BoundExpr::zero();
                    let mut case_local_bound = top_local_bound.clone();
                    let case_in_declared_sim = hdr.is_declared_sim_candidate
                        && (kind.eq_ignore_ascii_case("honest")
                            || (is_corrupt_case
                                && using.as_ref().is_some_and(|u| {
                                    let st = format_expr_compact(&u.node);
                                    let sb = st.split('(').next().unwrap_or(&st).trim();
                                    self.defined_simulators.contains(sb)
                                })));
                    self.eval_proof_items(
                        &case_label,
                        is_corrupt_case,
                        case_in_declared_sim,
                        &corrupted_parties,
                        current_scope,
                        &scoped_consts,
                        headers,
                        body,
                        &hdr.assuming_only,
                        &hdr.assumption_cone,
                        &hdr.claim_anchors,
                        scheme_notion_ctx_ref,
                        &hdr.claimed_bound_str,
                        hdr.proof_has_reduce,
                        &mut saw_bad_event_hop,
                        &mut hdr.scheme_notion_claim,
                        &mut defined_games,
                        &mut local_games,
                        &mut case_local_bound,
                        &mut case_sum,
                        &mut acc.hops,
                        &mut acc.hop_is_synthetic,
                        &mut pending_check_bounds,
                        &mut covered_corrupt_parties,
                        &mut has_corrupt_case_branch,
                        &mut acc.admit_count,
                        &mut acc.has_failure,
                        &mut acc.has_underbaked,
                        &mut acc.has_weak_hop,
                        &mut acc.forked_assumptions,
                        lemma_proved,
                        lemma_verdicts,
                        checked_simulators,
                        &mut acc.diags,
                    );
                    let case_key = normalize_case_key(kind.as_str(), parties);
                    // R3-PRV-08: Reject duplicate case branches instead of silently overwriting `case_bound_map`.
                    if case_bound_map.contains_key(&case_key) {
                        acc.has_failure = true;
                        acc.diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_DUPLICATE_CASE",
                                OvenVerdict::Burnt,
                                item.span,
                                format!(
                                    "duplicate case branch '{case_label}' in theorem/lemma '{name}'"
                                ),
                            )
                            .with_cause(BurnCause::BoundFalsified)
                            .with_repair("Merge duplicate case branches into a single case block."),
                        );
                        let merged = BoundExpr::max_all(&[
                            case_bound_map.get(&case_key).cloned().unwrap_or_default(),
                            case_sum.clone(),
                        ]);
                        case_bound_map.insert(case_key, merged);
                    } else {
                        case_bound_map.insert(case_key, case_sum.clone());
                    }
                    case_bounds.push(case_sum);
                }
                _ => {
                    self.eval_proof_items(
                        "main",
                        false,
                        false,
                        &empty_corrupted,
                        current_scope,
                        &scoped_consts,
                        headers,
                        std::slice::from_ref(item),
                        &hdr.assuming_only,
                        &hdr.assumption_cone,
                        &hdr.claim_anchors,
                        scheme_notion_ctx_ref,
                        &hdr.claimed_bound_str,
                        hdr.proof_has_reduce,
                        &mut saw_bad_event_hop,
                        &mut hdr.scheme_notion_claim,
                        &mut defined_games,
                        &mut local_games,
                        &mut top_local_bound,
                        &mut top_bound,
                        &mut acc.hops,
                        &mut acc.hop_is_synthetic,
                        &mut pending_check_bounds,
                        &mut covered_corrupt_parties,
                        &mut has_corrupt_case_branch,
                        &mut acc.admit_count,
                        &mut acc.has_failure,
                        &mut acc.has_underbaked,
                        &mut acc.has_weak_hop,
                        &mut acc.forked_assumptions,
                        lemma_proved,
                        lemma_verdicts,
                        checked_simulators,
                        &mut acc.diags,
                    );
                }
            }
        }

        if saw_bad_event_hop {
            if let Some(ref mut info) = hdr.scheme_notion_claim {
                info.has_bad_event_hop = true;
            }
        }
        let summed_bound = self.check_theorem_endpoints(
            name,
            is_lemma,
            headers,
            span,
            hdr.is_l3,
            saw_case,
            top_bound,
            &case_bounds,
            &covered_corrupt_parties,
            has_corrupt_case_branch,
            &all_case_labels,
            &mut acc,
        );
        let qualify_sim_claim = self.check_theorem_sim_claims(
            name,
            headers,
            proof,
            span,
            &hdr,
            &defined_games,
            &summed_bound,
            &mut acc,
        );
        let (mut bound_algebra_valid, effective_bound, regime) = self.check_theorem_bounds(
            name,
            headers,
            span,
            &scoped_consts,
            &hdr,
            &summed_bound,
            &case_bound_map,
            pending_check_bounds,
            &mut acc,
        );
        let (complexity, est_has_hard_issue) = self.estimate_theorem_complexity(
            name,
            is_lemma,
            headers,
            inline_refine,
            span,
            &hdr,
            scheme_notion_ctx_ref,
            &summed_bound,
            &effective_bound,
            &mut bound_algebra_valid,
            &mut acc,
        );
        self.finalize_theorem_report(
            name,
            headers,
            span,
            hdr,
            summed_bound,
            qualify_sim_claim,
            bound_algebra_valid,
            regime,
            complexity,
            est_has_hard_issue,
            acc,
        )
    }
}
