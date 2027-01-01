use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{
    BinOp,
    Expr,
    IdealizedModel,
    Level,
    ProofItem,
    Span,
    Spanned,
    Stmt,
    TheoremHeaders,
};

use crate::bound_algebra::{
    canonical_assump_name,
    format_expr_compact,
    parse_bound_ast_lower_with_consts,
    parse_bound_ast_with_consts,
    BoundExpr,
};
use crate::estimator::RefineProfile;
use crate::types::{SchemeNotionClaimInfo, SimClaimInfo};

use super::context::ProofContext;
use super::theorem::TheoremAccum;
use super::helpers_ast::{find_prob_card_weight, collect_expr_idents, collect_claim_anchors};
use super::helpers_builtins::{split_assump_base_and_params, proof_has_reduce_hop};
use super::helpers_params::{
    is_unchopped_merkle_damgard,
    is_ideal_ro_target,
    flatten_assumption_disjunction,
    has_any_pq_hybrid_disjunction,
};

pub(super) struct HeaderCheckOutput {
    pub(super) assuming_only: Vec<String>,
    pub(super) assumption_cone: Vec<String>,
    pub(super) flattened_assuming_exprs: Vec<Spanned<Expr>>,
    pub(super) is_quantum_context: bool,
    pub(super) is_l3: bool,
    pub(super) claim_anchors: BTreeSet<String>,
    pub(super) scheme_notion_ctx: Option<(String, String, bool)>,
    pub(super) scheme_notion_claim: Option<SchemeNotionClaimInfo>,
    pub(super) claimed_expr: Option<BoundExpr>,
    pub(super) claimed_bound_str: String,
    pub(super) proof_has_reduce: bool,
    pub(super) sim_claim_candidate: Option<SimClaimInfo>,
    pub(super) is_declared_sim_candidate: bool,
    pub(super) linkage_note: Option<String>,
}

impl<'a> ProofContext<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_theorem_headers(
        &self,
        name: &str,
        is_lemma: bool,
        headers: &TheoremHeaders,
        proof: &'a [Spanned<ProofItem>],
        inline_refine: &[Spanned<Stmt>],
        scoped_consts: &BTreeMap<String, Expr>,
        span: Span,
        checked_simulators: &mut BTreeSet<String>,
        acc: &mut TheoremAccum,
    ) -> HeaderCheckOutput {
        let has_failure = &mut acc.has_failure;
        let has_underbaked = &mut acc.has_underbaked;
        let diags = &mut acc.diags;
        // Validate structured `threat` clause on theorems/lemmas (Spec 15 F6 / PRO-01).
        if let Some(threat_str) = headers.threat.as_deref() {
            if let Err(err) = proofoven_ir::threat::parse_structured_threat(threat_str) {
                *has_underbaked = true;
                let mut d = DiagnosticEnvelope::error(
                    "E_THREAT_INVALID",
                    OvenVerdict::Underbaked,
                    span,
                    format!(
                        "{} '{name}' has invalid threat specification '{threat_str}': {}",
                        if is_lemma { "lemma" } else { "theorem" },
                        err.message
                    ),
                )
                .with_cause(BurnCause::SyntaxOrTypeError);
                if let Some(sug) = err.suggestion {
                    d = d.with_repair(format!("Did you mean `{sug}`?"));
                }
                diags.push(d);
            }
        }

        // Collect declared assumptions (`assuming`) and required capabilities (`requires`) separately
        // as well as combined `assumption_cone`. Flatten `|` disjunctions so hybrid assumptions like
        // `X25519 | MLWE` validate each branch individually (`AUD-QUANT-01`).
        let mut assuming_only: Vec<String> = Vec::new();
        let mut assumption_cone: Vec<String> = Vec::new();
        let mut flattened_assuming_exprs: Vec<Spanned<Expr>> = Vec::new();
        for a in &headers.assuming {
            let mut branches = Vec::new();
            flatten_assumption_disjunction(&a.node, &mut branches);
            for branch in branches {
                flattened_assuming_exprs.push(Spanned {
                    node: branch.clone(),
                    span: a.span,
                });
                let cname = canonical_assump_name(&format_expr_compact(branch));
                assuming_only.push(cname.clone());
                assumption_cone.push(cname.clone());
                // Spec 14 PRF-06: Resolve assumption name ONLY against declared `assumption`s,
                // `import std.assump.*`, and standard cryptographic assumptions (NEVER `refine estimators:`).
                // Fail closed at both L2 and L3 (`OvenVerdict::Underbaked`).
                if !cname.is_empty() && !self.is_resolved_assumption(&cname) {
                    *has_underbaked = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNKNOWN_ASSUMPTION",
                            OvenVerdict::Underbaked,
                            a.span,
                            format!(
                                "{} '{name}' assumes unknown assumption '{cname}' (not declared in scope or registered in std.assump)",
                                if is_lemma { "lemma" } else { "theorem" }
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Declare `assumption {}:` in scope or import a standard assumption from `std.assump.*`.",
                            split_assump_base_and_params(&cname).0
                        )),
                    );
                }
            }
        }
        for r in &headers.requires {
            let mut branches = Vec::new();
            flatten_assumption_disjunction(&r.node, &mut branches);
            for branch in branches {
                if proofoven_ir::assumptions::is_precondition_expr(branch) {
                    continue;
                }
                let cname = canonical_assump_name(&format_expr_compact(branch));
                if cname.is_empty() {
                    continue;
                }
                assumption_cone.push(cname.clone());
                if !self.is_resolved_assumption(&cname) {
                    *has_underbaked = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNKNOWN_ASSUMPTION",
                            OvenVerdict::Underbaked,
                            r.span,
                            format!(
                                "{} '{name}' requires unknown capability or assumption '{cname}' (not declared in scope or registered in std.assump)",
                                if is_lemma { "lemma" } else { "theorem" }
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Declare `assumption {}:` in scope, use a standard assumption from `std.assump.*`, or use a declared capability `<Scheme>.<Capability>`.",
                            split_assump_base_and_params(&cname).0
                        )),
                    );
                }
            }
        }

        // Pillar 6.5 — Enforce quantum adequacy for `in AGM(G)` / `in GGM(G)`:
        // AGM/GGM relies on classical discrete-log group hardness broken by Shor's algorithm,
        // so combining AGM(G)/GGM(G) with `--quantum` or `QPT` without a PQ hybrid MUST fail
        // with `E_ADEQ_QUANTUM_BROKEN_ASSUMP`!
        let threat_models = self.collect_theorem_models(headers);
        let has_agm_or_ggm = threat_models
            .iter()
            .any(|m| matches!(m, IdealizedModel::Agm(_) | IdealizedModel::Ggm(_)));
        let refine_is_quantum = (!inline_refine.is_empty()
            && RefineProfile::from_refine_stmts(inline_refine, &self.ir.ast.source).quantum_target)
            || self
                .refine_map
                .get(name)
                .is_some_and(|p| p.quantum_target);
        let is_quantum_context = self.cfg.quantum
            || self.has_quantum_threat_in_scope(headers)
            || refine_is_quantum;
        if has_agm_or_ggm && is_quantum_context && !has_any_pq_hybrid_disjunction(headers) {
            *has_failure = true;
            let model_label = threat_models
                .iter()
                .find_map(|m| match m {
                    IdealizedModel::Agm(g) => Some(format!("AGM({g})")),
                    IdealizedModel::Ggm(g) => Some(format!("GGM({g})")),
                    _ => None,
                })
                .unwrap_or_else(|| "AGM(G)".to_string());
            diags.push(
                DiagnosticEnvelope::error(
                    "E_ADEQ_QUANTUM_BROKEN_ASSUMP",
                    OvenVerdict::Burnt,
                    span,
                    format!(
                        "theorem '{name}' uses classical group model `{model_label}` under a quantum / QPT threat model (broken by Shor's algorithm; AGM/GGM provides no post-quantum protection)"
                    ),
                )
                .with_cause(BurnCause::AdequacyCollapse)
                .with_repair("Replace classical AGM/GGM group assumptions with a post-quantum lattice/hash scheme (e.g. ML-KEM / ML-DSA / FRI) or add an explicit PQ hybrid fallback."),
            );
        }

        // Pillar 6.5 — Validate `Expr::Indiff { construction, ideal, simulator }` claims:
        // verify simulator presence & isolation, reject un-chopped Merkle-Damgard length-extension,
        // and reject zero/negative indifferentiability bounds.
        if let Some(claim) = &headers.claim {
            if let Expr::Indiff {
                construction,
                ideal,
                simulator,
            } = &claim.node
            {
                let constr_txt = format_expr_compact(&construction.node);
                let ideal_txt = format_expr_compact(&ideal.node);
                if is_unchopped_merkle_damgard(&constr_txt) && is_ideal_ro_target(&ideal_txt) {
                    *has_failure = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_INDIFF_LENGTH_EXTENSION",
                            OvenVerdict::Burnt,
                            claim.span,
                            format!(
                                "plain un-chopped Merkle-Damgard construction '{constr_txt}' is NOT indifferentiable from '{ideal_txt}' due to length-extension attacks"
                            ),
                        )
                        .with_cause(BurnCause::BoundFalsified)
                        .with_repair("Use chop-Merkle-Damgard (`ChopMD`), prefix-free padding, wide-pipe, or a Sponge/Keccak construction."),
                    );
                }

                match simulator {
                    None => {
                        *has_failure = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_INDIFF_MISSING_SIMULATOR",
                                OvenVerdict::Burnt,
                                claim.span,
                                format!(
                                    "indifferentiability claim '{constr_txt} indiff {ideal_txt}' is missing an explicit simulator (`using Sim`)"
                                ),
                            )
                            .with_cause(BurnCause::CapabilityGap)
                            .with_repair("Attach an isolated simulator via `claim: Construction indiff IdealRO using Sim`."),
                        );
                    }
                    Some(sim_expr) => {
                        let empty_corr = BTreeSet::new();
                        let mut lb = BTreeSet::new();
                        self.check_expr_secret_escape(
                            &sim_expr.node,
                            sim_expr.span,
                            &format!("indiff claim {name}"),
                            &empty_corr,
                            None,
                            &mut lb,
                            has_failure,
                            diags,
                        );
                        let sim_txt = format_expr_compact(&sim_expr.node);
                        let sim_base = sim_txt.split('(').next().unwrap_or(&sim_txt).trim();
                        if let Some((_, sim_body)) = self.simulators.get(sim_base) {
                            checked_simulators.insert(sim_base.to_string());
                            let mut sim_lb = BTreeSet::new();
                            self.check_stmts_secret_escape(
                                sim_body,
                                &format!("indiff simulator {sim_base}"),
                                &empty_corr,
                                None,
                                &mut sim_lb,
                                has_failure,
                                diags,
                            );
                        }
                    }
                }

                if let Some(b) = &headers.bound {
                    let parsed_b = parse_bound_ast_with_consts(&b.node, scoped_consts);
                    if parsed_b.is_zero() || parsed_b.has_negative_term() {
                        *has_failure = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_INDIFF_INVALID_LOSS",
                                OvenVerdict::Burnt,
                                b.span,
                                format!(
                                    "indifferentiability claim '{name}' cannot have zero or negative loss '{}'",
                                    parsed_b.format_canonical()
                                ),
                            )
                            .with_cause(BurnCause::BoundFalsified),
                        );
                    }
                }
            }
        }

        // Extract claim endpoint anchors (e.g. `Real_OTP`, `Ideal_Uniform`, `Feistel4`, `Forger_Schnorr`).
        let mut claim_anchors = BTreeSet::new();
        if let Some(claim) = &headers.claim {
            collect_claim_anchors(&claim.node, &mut claim_anchors);
        }

        // PRF-27: `Pr[...]` / `|...|` are specification/LaTeX notation only and must not
        // carry proof weight in numeric bound terms. The documented lemma form
        // `bound: Pr[event] <= RHS` keeps the LHS purely as notation; validate the RHS.
        if let Some(bound) = &headers.bound {
            let (weight_expr, weight_span) = match &bound.node {
                Expr::Binary {
                    op: BinOp::Le,
                    rhs,
                    ..
                } => (&rhs.node, rhs.span),
                other => (other, bound.span),
            };
            if let Some((what, sp)) = find_prob_card_weight(weight_expr, weight_span) {
                *has_failure = true;
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Burnt,
                        sp,
                        format!(
                            "probability/cardinality expression `{what}` is specification/LaTeX notation only and cannot carry proof weight in `bound:`"
                        ),
                    )
                    .with_cause(BurnCause::BoundFalsified)
                    .with_repair(
                        "Replace the `Pr[...]`/`|...|` proof-weight term with an explicit numeric, asymptotic, or statistical bound expression.",
                    ),
                );
            }
        }

        // Spec 15 Slice 1: Recognize `claim: <Scheme> is <Notion>` (`BinOp::IsNotion`)
        // and verify linkage to a declared `TopDecl::Scheme` in scope.
        let is_l3 = self.ir.level == Level::L3 || self.cfg.strict_l3;
        let scheme_notion_ctx: Option<(String, String, bool)> = headers.claim.as_ref().and_then(|claim| {
            if let Expr::Binary {
                op: BinOp::IsNotion,
                lhs,
                rhs,
            } = &claim.node
            {
                let lhs_compact = format_expr_compact(&lhs.node);
                let scheme_name = lhs_compact
                    .split('(')
                    .next()
                    .unwrap_or(&lhs_compact)
                    .trim()
                    .to_string();
                let notion_name = format_expr_compact(&rhs.node).trim().to_string();
                let scheme_declared = self.defined_schemes.contains(&scheme_name);
                if !scheme_declared {
                    if is_l3 {
                        *has_underbaked = true;
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_UNBOUND_GAME",
                                OvenVerdict::Underbaked,
                                lhs.span,
                                format!(
                                    "claim scheme '{scheme_name}' in '{name}' (`{scheme_name} is {notion_name}`) does not resolve to any declared `scheme` in scope"
                                ),
                            )
                            .with_cause(BurnCause::CapabilityGap)
                            .with_repair(format!(
                                "Declare `scheme {scheme_name} is <Kind>:` in scope before stating `claim: {scheme_name} is {notion_name}`."
                            )),
                        );
                    } else {
                        diags.push(
                            DiagnosticEnvelope::warning(
                                "W_PROVER_UNBOUND_GAME",
                                lhs.span,
                                format!(
                                    "claim scheme '{scheme_name}' in '{name}' (`{scheme_name} is {notion_name}`) is not bound to a declared `scheme` in scope"
                                ),
                            )
                            .with_repair(format!(
                                "Declare `scheme {scheme_name} is <Kind>:` so notion security can be linked mechanically."
                            )),
                        );
                    }
                }
                Some((scheme_name, notion_name, scheme_declared))
            } else {
                None
            }
        });
        let scheme_notion_claim: Option<SchemeNotionClaimInfo> = None;
        let claimed_expr = headers
            .bound
            .as_ref()
            .map(|b| parse_bound_ast_lower_with_consts(&b.node, scoped_consts));
        let claimed_bound_str = claimed_expr
            .as_ref()
            .map(BoundExpr::format_canonical)
            .unwrap_or_else(|| "0".to_string());
        let proof_has_reduce = proof_has_reduce_hop(proof);
        let sim_claim_candidate = self.analyze_sim_claim_candidate(headers, proof);
        let is_declared_sim_candidate = sim_claim_candidate.is_some();

        // Spec 15 F4: Linkage label for theorems over free-standing games only.
        // (`claim: S is N` linked to a declared scheme does NOT emit W_PROVER_UNLINKED_GAMES.)
        let mut linkage_note: Option<String> = None;
        if !is_lemma {
            if let Some(claim) = &headers.claim {
                if let Expr::Binary {
                    op: BinOp::Indist | BinOp::IndistComp | BinOp::IndistStat | BinOp::IndistPerf,
                    lhs,
                    rhs,
                } = &claim.node
                {
                    let mut ep_idents = BTreeSet::new();
                    collect_expr_idents(&lhs.node, &mut ep_idents);
                    collect_expr_idents(&rhs.node, &mut ep_idents);
                    let linked_to_artifact = ep_idents.iter().any(|id| {
                        self.defined_schemes.contains(id)
                            || self.defined_protocols.contains(id)
                            || self.defined_functionalities.contains(id)
                    });
                    if !linked_to_artifact {
                        let lhs_s = format_expr_compact(&lhs.node);
                        let rhs_s = format_expr_compact(&rhs.node);
                        let note = format!(
                            "about free-standing games ({lhs_s}, {rhs_s}) only; not linked to any scheme or protocol"
                        );
                        linkage_note = Some(note.clone());
                        diags.push(
                            DiagnosticEnvelope::warning(
                                "W_PROVER_UNLINKED_GAMES",
                                claim.span,
                                format!("theorem '{name}' is {note}"),
                            )
                            .with_repair("Link the theorem to a declared scheme or protocol (`claim: P realizes F` or `claim: S is <Notion>`)."),
                        );
                    }
                }
            }
        }
        HeaderCheckOutput {
            assuming_only,
            assumption_cone,
            flattened_assuming_exprs,
            is_quantum_context,
            is_l3,
            claim_anchors,
            scheme_notion_ctx,
            scheme_notion_claim,
            claimed_expr,
            claimed_bound_str,
            proof_has_reduce,
            sim_claim_candidate,
            is_declared_sim_candidate,
            linkage_note,
        }
    }
}
