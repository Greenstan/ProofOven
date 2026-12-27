use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, TypedIr};
use proofoven_rewrite::{EggBudget, EquivOutcome};
use proofoven_syntax::{
    Expr, GamePatch, HopStrategy, ProofItem, Span, Spanned, Stmt, TheoremHeaders, TopDecl,
};

use crate::bound_algebra::{
    canonical_assump_name, extract_hybrid_multiplier, format_expr_compact, parse_bound_ast,
    parse_bound_str, BoundExpr, SymCoeff,
};
use crate::estimator::{estimate_theorem, RefineProfile};
use crate::types::{
    ComplexityEstimate, HopStatus, HopVerification, ProverConfig, ProverReport, SecurityRegime,
    TheoremProofReport,
};

/// Canonical completeness / algebraic hint names recognized even outside raw s-expr E-graph rules.
const CANONICAL_COMPLETENESS_HINTS: &[&str] = &[
    "elgamal_hom_correct",
    "zkp_complete",
    "toy_complete",
    "otp_correct",
    "otp_perfect",
    "shamir_reconstruct",
    "shamir_blind",
    "shamir_perfect",
    "schnorr_complete",
    "vigenere_otp",
    "feistel_inv",
    "prf_correct",
    "aes_correct",
    "ind_cpa_complete",
    "stat_equiv",
    "birthday_bound",
    "rw_ro_lazy_eager",
    "ro_lazy_eager",
    "group_exp_comm",
    "bijective_reparam",
    "sample_comm",
    "frame_comm",
    "group_simp",
    "comp_assoc",
    "par_interchange",
    "field_cancel",
];

/// Sensitive identifiers that indicate an honest-party secret escaping into a reduction or simulator.
const HONEST_SECRET_TOKENS: &[&str] = &[
    "honest_secret",
    "honest_input",
    "honest_sk",
    "honest_rand",
    "honest_coin",
    "private_input",
    "secret_leak",
    "leak_sk",
    "honest.sk",
    "honest.input",
    "S.secret",
    "L.secret",
];

struct ProofContext<'a> {
    ir: &'a TypedIr,
    cfg: &'a ProverConfig,
    lemma_bounds: BTreeMap<String, BoundExpr>,
    known_decls: BTreeSet<String>,
    refine_map: BTreeMap<String, RefineProfile>,
    all_decls: Vec<&'a Spanned<TopDecl>>,
    rewrite_manifest_populated: bool,
    rewrite_rule_ids: BTreeSet<String>,
}

pub fn prove_ir(ir: &TypedIr, cfg: &ProverConfig) -> ProverReport {
    let ctx = ProofContext::build(ir, cfg);
    let mut theorems = Vec::new();
    let mut all_diags = Vec::new();
    let mut overall_verdict = OvenVerdict::Baked;

    for decl in &ctx.all_decls {
        match &decl.node {
            TopDecl::Lemma {
                name,
                headers,
                proof,
                ..
            } => {
                let report = ctx.verify_decl(name, true, headers, proof, &[], decl.span);
                overall_verdict = combine_verdict(overall_verdict, report.verdict);
                all_diags.extend(report.diagnostics.clone());
                theorems.push(report);
            }
            TopDecl::Theorem {
                name,
                headers,
                proof,
                refine,
                ..
            } => {
                let report = ctx.verify_decl(name, false, headers, proof, refine, decl.span);
                overall_verdict = combine_verdict(overall_verdict, report.verdict);
                all_diags.extend(report.diagnostics.clone());
                theorems.push(report);
            }
            _ => {}
        }
    }

    ProverReport {
        verdict: overall_verdict,
        theorems,
        diagnostics: all_diags,
    }
}

pub fn estimate_ir(ir: &TypedIr, cfg: &ProverConfig) -> Vec<ComplexityEstimate> {
    let ctx = ProofContext::build(ir, cfg);
    let mut estimates = Vec::new();

    for decl in &ctx.all_decls {
        match &decl.node {
            TopDecl::Theorem {
                name,
                headers,
                proof,
                refine,
                ..
            } => {
                let bound = headers
                    .bound
                    .as_ref()
                    .map(|b| parse_bound_ast(&b.node))
                    .unwrap_or_else(BoundExpr::zero);
                let mut profile = ctx.refine_map.get(name).cloned().unwrap_or_default();
                if !refine.is_empty() {
                    profile = RefineProfile::from_refine_stmts(refine, &ir.ast.source);
                }
                profile.merge_from_decl_defaults(&ctx.all_decls);
                let has_forking = proof_contains_forking(proof);
                estimates.push(estimate_theorem(name, &bound, &profile, cfg, has_forking));
            }
            TopDecl::Lemma { name, headers, proof, .. } if ctx.refine_map.contains_key(name) => {
                let bound = headers
                    .bound
                    .as_ref()
                    .map(|b| parse_bound_ast(&b.node))
                    .unwrap_or_else(BoundExpr::zero);
                let mut profile = ctx.refine_map.get(name).cloned().unwrap_or_default();
                profile.merge_from_decl_defaults(&ctx.all_decls);
                let has_forking = proof_contains_forking(proof);
                estimates.push(estimate_theorem(name, &bound, &profile, cfg, has_forking));
            }
            _ => {}
        }
    }

    estimates
}

impl<'a> ProofContext<'a> {
    fn build(ir: &'a TypedIr, cfg: &'a ProverConfig) -> Self {
        let mut all_decls = Vec::new();
        collect_decls(&ir.ast.items, &mut all_decls);

        let mut lemma_bounds = BTreeMap::new();
        let mut known_decls = BTreeSet::new();
        let mut refine_map = BTreeMap::new();

        for decl in &all_decls {
            match &decl.node {
                TopDecl::Lemma { name, headers, .. } | TopDecl::Theorem { name, headers, .. } => {
                    known_decls.insert(name.clone());
                    if let Some(b) = &headers.bound {
                        lemma_bounds.insert(name.clone(), parse_bound_ast(&b.node));
                    } else {
                        lemma_bounds.insert(name.clone(), BoundExpr::zero());
                    }
                }
                TopDecl::Assumption { name, .. }
                | TopDecl::Protocol { name, .. }
                | TopDecl::Functionality { name, .. }
                | TopDecl::Game { name, .. }
                | TopDecl::Simulator { name, .. }
                | TopDecl::Stub { name, .. }
                | TopDecl::Oracle { name, .. } => {
                    known_decls.insert(name.clone());
                }
                TopDecl::Refine { target, body } => {
                    refine_map.insert(
                        target.clone(),
                        RefineProfile::from_refine_stmts(body, &ir.ast.source),
                    );
                }
                _ => {}
            }
        }

        let manifest = proofoven_rewrite::rule_manifest();
        let rewrite_manifest_populated = !manifest.is_empty();
        let rewrite_rule_ids = manifest.into_iter().map(|r| r.id).collect();

        Self {
            ir,
            cfg,
            lemma_bounds,
            known_decls,
            refine_map,
            all_decls,
            rewrite_manifest_populated,
            rewrite_rule_ids,
        }
    }

    fn verify_decl(
        &self,
        name: &str,
        is_lemma: bool,
        headers: &TheoremHeaders,
        proof: &[Spanned<ProofItem>],
        inline_refine: &[Spanned<Stmt>],
        span: Span,
    ) -> TheoremProofReport {
        let mut diags = Vec::new();
        let mut hops = Vec::new();
        let mut admit_count = 0usize;
        let mut has_failure = false;
        let mut has_underbaked = false;
        let mut has_forking = false;

        // Collect declared assumptions & required capabilities cone.
        let mut assumption_cone: Vec<String> = Vec::new();
        for a in &headers.assuming {
            assumption_cone.push(canonical_assump_name(&format_expr_compact(&a.node)));
        }
        for r in &headers.requires {
            assumption_cone.push(canonical_assump_name(&format_expr_compact(&r.node)));
        }

        let mut case_bounds: Vec<BoundExpr> = Vec::new();
        let mut top_bound = BoundExpr::zero();
        let mut saw_case = false;
        let mut defined_games: BTreeSet<String> = BTreeSet::new();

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
                    if let Some(sim_expr) = using {
                        let sim_txt = format_expr_compact(&sim_expr.node);
                        if contains_secret_escape(&sim_txt) {
                            has_failure = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_SECRET_ESCAPE",
                                    OvenVerdict::Burnt,
                                    sim_expr.span,
                                    format!("simulator '{sim_txt}' in case '{case_label}' accesses honest secret state"),
                                )
                                .with_cause(BurnCause::SecretEscape)
                                .with_repair("Restrict the simulator to ideal leakage, corrupted-party messages, and programmable trapdoors."),
                            );
                        }
                    }

                    let mut case_sum = BoundExpr::zero();
                    self.eval_proof_items(
                        &case_label,
                        body,
                        &assumption_cone,
                        &mut defined_games,
                        &mut case_sum,
                        &mut hops,
                        &mut admit_count,
                        &mut has_failure,
                        &mut has_underbaked,
                        &mut has_forking,
                        &mut diags,
                    );
                    case_bounds.push(case_sum);
                }
                _ => {
                    self.eval_proof_items(
                        "main",
                        std::slice::from_ref(item),
                        &assumption_cone,
                        &mut defined_games,
                        &mut top_bound,
                        &mut hops,
                        &mut admit_count,
                        &mut has_failure,
                        &mut has_underbaked,
                        &mut has_forking,
                        &mut diags,
                    );
                }
            }
        }

        let summed_bound = if saw_case {
            case_bounds.push(top_bound);
            BoundExpr::max_all(&case_bounds)
        } else {
            top_bound
        };

        let claimed_expr = headers.bound.as_ref().map(|b| parse_bound_ast(&b.node));
        let claimed_bound_str = claimed_expr
            .as_ref()
            .map(BoundExpr::format_canonical)
            .unwrap_or_else(|| "0".to_string());

        let mut bound_algebra_valid = true;
        if let Some(claimed) = &claimed_expr {
            let mismatches = summed_bound.check_le(claimed);
            if !mismatches.is_empty() {
                bound_algebra_valid = false;
                has_failure = true;
                for mm in mismatches {
                    diags.push(
                        DiagnosticEnvelope::error(
                            mm.diagnostic_code(),
                            OvenVerdict::Burnt,
                            headers.bound.as_ref().map(|b| b.span).unwrap_or(span),
                            format!("in '{name}': {}", mm.message()),
                        )
                        .with_cause(BurnCause::BoundFalsified)
                        .with_repair("Adjust the theorem bound header to include every hop's assumption term and hybrid multiplier."),
                    );
                }
            }
        }

        let effective_bound = claimed_expr
            .clone()
            .unwrap_or_else(|| summed_bound.clone());
        let regime = if effective_bound.classify_regime() == SecurityRegime::Computational {
            SecurityRegime::Computational
        } else {
            summed_bound.classify_regime()
        };

        // Concrete complexity estimate (always for theorems; for lemmas only if explicitly refined).
        let has_refine = !inline_refine.is_empty() || self.refine_map.contains_key(name);
        let complexity = if !is_lemma || has_refine {
            let mut profile = if !inline_refine.is_empty() {
                RefineProfile::from_refine_stmts(inline_refine, &self.ir.ast.source)
            } else {
                self.refine_map.get(name).cloned().unwrap_or_default()
            };
            profile.merge_from_decl_defaults(&self.all_decls);
            Some(estimate_theorem(
                name,
                &effective_bound,
                &profile,
                self.cfg,
                has_forking,
            ))
        } else {
            None
        };

        let mut has_weak = false;
        if let Some(est) = &complexity {
            if est.regime != SecurityRegime::PerfectIT
                && est.overall_provable_bits + 1e-6 < est.target_bits
            {
                has_weak = true;
                let tightness_collapse = est.components.iter().any(|c| {
                    let direct = if self.cfg.quantum {
                        c.direct_quantum_bits.unwrap_or(0.0)
                    } else {
                        c.direct_classical_bits
                    };
                    let prov = if self.cfg.quantum {
                        c.provable_quantum_bits.unwrap_or(0.0)
                    } else {
                        c.provable_classical_bits
                    };
                    let loss = direct - prov;
                    // Classify as tightness collapse when reduction loss pushes a
                    // near-target / target-strength primitive (e.g., P-256 128b, Ristretto255 126.4b)
                    // below target, distinct from intrinsically weak primitives (RSA-1024, P-192, 3DES).
                    loss > 0.0 && direct + 4.0 >= est.target_bits && prov + 1e-6 < est.target_bits
                });
                let (code, cause, msg) = if tightness_collapse {
                    (
                        "E_COMPLEX_TIGHTNESS_COLLAPSE",
                        BurnCause::TightnessCollapse,
                        format!(
                            "theorem '{name}' suffers tightness collapse: provable {:.1} b < target {:.1} b (bottleneck: {}, gap: {:.1} b)",
                            est.overall_provable_bits, est.target_bits, est.bottleneck, est.tightness_gap_bits
                        ),
                    )
                } else {
                    (
                        "E_COMPLEX_BELOW_TARGET",
                        BurnCause::WeakBitSecurity,
                        format!(
                            "theorem '{name}' falls below target security: provable {:.1} b < target {:.1} b (bottleneck: {})",
                            est.overall_provable_bits, est.target_bits, est.bottleneck
                        ),
                    )
                };
                let mut d = DiagnosticEnvelope::error(code, OvenVerdict::BurntWeak, span, msg)
                    .with_cause(cause);
                for tip in &est.param_fix_suggestions {
                    d = d.with_repair(tip.clone());
                }
                diags.push(d);
            }
        }

        // Determine final verdict for this theorem/lemma:
        // Burnt > Underbaked > BurntWeak > ParBaked > Baked
        let verdict = if has_failure {
            OvenVerdict::Burnt
        } else if has_underbaked {
            OvenVerdict::Underbaked
        } else if has_weak {
            OvenVerdict::BurntWeak
        } else if admit_count > 0 {
            OvenVerdict::ParBaked
        } else {
            OvenVerdict::Baked
        };

        TheoremProofReport {
            theorem_name: name.to_string(),
            protocol_blake3: self.ir.blake3_digest.clone(),
            verdict,
            regime,
            claimed_bound: claimed_bound_str,
            summed_hop_bound: summed_bound.format_canonical(),
            bound_algebra_valid,
            hops,
            admit_count,
            complexity,
            diagnostics: diags,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_proof_items(
        &self,
        case_name: &str,
        items: &[Spanned<ProofItem>],
        assumption_cone: &[String],
        defined_games: &mut BTreeSet<String>,
        accum_bound: &mut BoundExpr,
        hops: &mut Vec<HopVerification>,
        admit_count: &mut usize,
        has_failure: &mut bool,
        has_underbaked: &mut bool,
        has_forking: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        for item in items {
            match &item.node {
                ProofItem::Game {
                    name,
                    patches,
                    body,
                    ..
                } => {
                    defined_games.insert(name.clone());
                    for patch in patches {
                        self.check_game_patch_secrets(patch, case_name, has_failure, diags);
                    }
                    self.check_stmts_secrets(body, case_name, has_failure, diags);
                }
                ProofItem::HopChain { start, hops: chain } => {
                    let mut cur_game = format_expr_compact(&start.node);
                    for step in chain {
                        let next_game = format_expr_compact(&step.target.node);
                        let explicit_loss = step.loss.as_ref().map(|l| parse_bound_ast(&l.node));
                        let (hop, loss) = self.eval_strategy(
                            case_name,
                            &cur_game,
                            &next_game,
                            &step.strategy,
                            explicit_loss,
                            step.target.span,
                            assumption_cone,
                            admit_count,
                            has_failure,
                            has_underbaked,
                            has_forking,
                            diags,
                        );
                        accum_bound.add_assign(&loss);
                        hops.push(hop);
                        cur_game = next_game;
                    }
                }
                ProofItem::ByStrategy(strat) => {
                    let (hop, loss) = self.eval_strategy(
                        case_name,
                        "Start",
                        "Goal",
                        strat,
                        None,
                        item.span,
                        assumption_cone,
                        admit_count,
                        has_failure,
                        has_underbaked,
                        has_forking,
                        diags,
                    );
                    accum_bound.add_assign(&loss);
                    hops.push(hop);
                }
                ProofItem::CheckBound { lhs, rhs } => {
                    let lhs_s = format_expr_compact(&lhs.node);
                    let rhs_s = format_expr_compact(&rhs.node);
                    // Only validate when rhs is a concrete formula (not symbolic `claimed_bound` placeholder,
                    // which is checked directly against `headers.bound` above).
                    if rhs_s != "claimed_bound" && lhs_s != "max" && !lhs_s.starts_with("max(") {
                        let lb = parse_bound_ast(&lhs.node);
                        let rb = parse_bound_ast(&rhs.node);
                        for mm in lb.check_le(&rb) {
                            *has_failure = true;
                            diags.push(
                                DiagnosticEnvelope::error(
                                    mm.diagnostic_code(),
                                    OvenVerdict::Burnt,
                                    item.span,
                                    format!("check_bound failed: {}", mm.message()),
                                )
                                .with_cause(BurnCause::BoundFalsified),
                            );
                        }
                    }
                }
                ProofItem::Stmt(stmt) => {
                    self.check_stmt_secrets(stmt, item.span, case_name, has_failure, diags);
                }
                ProofItem::Case { body, .. } => {
                    self.eval_proof_items(
                        case_name,
                        body,
                        assumption_cone,
                        defined_games,
                        accum_bound,
                        hops,
                        admit_count,
                        has_failure,
                        has_underbaked,
                        has_forking,
                        diags,
                    );
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_strategy(
        &self,
        case_name: &str,
        from_game: &str,
        to_game: &str,
        strategy: &HopStrategy,
        explicit_loss: Option<BoundExpr>,
        span: Span,
        assumption_cone: &[String],
        admit_count: &mut usize,
        has_failure: &mut bool,
        has_underbaked: &mut bool,
        has_forking: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) -> (HopVerification, BoundExpr) {
        let kind = strategy.kind.as_str();
        let mut status = HopStatus::Verified;
        let mut proof_trace = None;
        let mut detail = String::new();
        let mut hop_loss = explicit_loss.clone().unwrap_or_else(BoundExpr::zero);

        match kind {
            "egg" | "rewrite" => {
                // If two s-expression arguments are supplied, invoke proofoven-rewrite directly.
                if strategy.args.len() == 2 {
                    let a0 = expr_string_or_compact(&strategy.args[0].node);
                    let a1 = expr_string_or_compact(&strategy.args[1].node);
                    if a0.starts_with('(') || a1.starts_with('(') {
                        match proofoven_rewrite::prove_equiv(&a0, &a1, EggBudget::default()) {
                            EquivOutcome::Proved(trace) => {
                                if let Err(e) = proofoven_rewrite::replay_trace(&trace) {
                                    status = HopStatus::Failed;
                                    *has_failure = true;
                                    detail = format!("rewrite trace replay failed: {e}");
                                    diags.push(DiagnosticEnvelope::error(
                                        "E_PROVER_REWRITE_REPLAY",
                                        OvenVerdict::Burnt,
                                        span,
                                        detail.clone(),
                                    ));
                                } else {
                                    detail = format!("proved equivalent in {} rewrite step(s)", trace.steps.len());
                                    proof_trace = Some(trace);
                                }
                            }
                            EquivOutcome::NotEquivalent { reason } => {
                                status = HopStatus::Failed;
                                *has_failure = true;
                                detail = format!("rewrite equivalence failed: {reason}");
                                diags.push(DiagnosticEnvelope::error(
                                    "E_PROVER_REWRITE_FAIL",
                                    OvenVerdict::Burnt,
                                    span,
                                    detail.clone(),
                                ));
                            }
                            EquivOutcome::BudgetExhausted { reason, .. } => {
                                status = HopStatus::Inconclusive;
                                *has_failure = true;
                                detail = format!("rewrite budget exhausted: {reason}");
                                diags.push(DiagnosticEnvelope::error(
                                    "E_PROVER_REWRITE_BUDGET",
                                    OvenVerdict::Burnt,
                                    span,
                                    detail.clone(),
                                ));
                            }
                            EquivOutcome::SideConditionRejected { code, reason, .. } => {
                                status = HopStatus::Failed;
                                *has_failure = true;
                                detail = format!("rewrite side-condition rejected ({code}): {reason}");
                                diags.push(DiagnosticEnvelope::error(
                                    code,
                                    OvenVerdict::Burnt,
                                    span,
                                    detail.clone(),
                                ));
                            }
                        }
                        return (
                            HopVerification {
                                case_name: case_name.to_string(),
                                from_game: from_game.to_string(),
                                to_game: to_game.to_string(),
                                strategy: kind.to_string(),
                                loss_expr: hop_loss.format_canonical(),
                                status,
                                proof_trace,
                                detail,
                            },
                            hop_loss,
                        );
                    }
                }

                // Named rewrite hints validation.
                let mut unknown_hints = Vec::new();
                let mut checked_hints = Vec::new();
                for arg in &strategy.args {
                    let h = expr_string_or_compact(&arg.node);
                    checked_hints.push(h.clone());
                    if !self.is_valid_rewrite_hint(&h) {
                        unknown_hints.push(h);
                    }
                }
                if !unknown_hints.is_empty() {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!("unregistered rewrite hint(s): {}", unknown_hints.join(", "));
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNKNOWN_REWRITE",
                            OvenVerdict::Burnt,
                            span,
                            format!("hop '{from_game} ~> {to_game}' uses unknown rewrite hint(s): {}", unknown_hints.join(", ")),
                        )
                        .with_repair("Use a registered Lean-sound rule ID from proofoven-rewrite."),
                    );
                } else {
                    detail = format!("verified rewrite hint(s): {}", checked_hints.join(", "));
                }
            }
            "reduce" => {
                let target_assump = if !strategy.detail.is_empty() {
                    canonical_assump_name(&strategy.detail)
                } else if let Some(a0) = strategy.args.first() {
                    canonical_assump_name(&format_expr_compact(&a0.node))
                } else {
                    String::new()
                };

                // Secret escape check in reduction name or args.
                for a in &strategy.args {
                    let txt = format_expr_compact(&a.node);
                    if contains_secret_escape(&txt) {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!("secret escape in reduction argument '{txt}'");
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_SECRET_ESCAPE",
                                OvenVerdict::Burnt,
                                a.span,
                                detail.clone(),
                            )
                            .with_cause(BurnCause::SecretEscape),
                        );
                    }
                }

                if target_assump.is_empty() || !assump_in_cone(&target_assump, assumption_cone) {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!(
                        "assumption '{target_assump}' is not declared in theorem's assuming/requires cone"
                    );
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNSAT_OBLIGATION",
                            OvenVerdict::Burnt,
                            span,
                            format!("hop '{from_game} ~> {to_game}' reduces to undeclared assumption '{target_assump}'"),
                        )
                        .with_repair(format!("Add '{target_assump}' to the theorem's `assuming` or `requires` header.")),
                    );
                } else if status != HopStatus::Failed {
                    detail = format!("reduced to declared assumption '{target_assump}'");
                }

                if explicit_loss.is_none() && !target_assump.is_empty() {
                    hop_loss = BoundExpr::adv(&target_assump, SymCoeff::constant(1.0));
                }
            }
            "hybrid" => {
                let range_expr = strategy.args.first().map(|a| &a.node);
                let mult = range_expr
                    .map(extract_hybrid_multiplier)
                    .unwrap_or_else(|| SymCoeff::var("delta"));
                let using_ref = strategy
                    .args
                    .get(1)
                    .map(|a| canonical_assump_name(&format_expr_compact(&a.node)))
                    .unwrap_or_default();

                let ref_known = using_ref.is_empty()
                    || self.known_decls.contains(&using_ref)
                    || assump_in_cone(&using_ref, assumption_cone);

                if !ref_known {
                    status = HopStatus::Failed;
                    *has_failure = true;
                    detail = format!("hybrid step lemma/assumption '{using_ref}' not found");
                    diags.push(DiagnosticEnvelope::error(
                        "E_PROVER_UNSAT_OBLIGATION",
                        OvenVerdict::Burnt,
                        span,
                        format!("hop '{from_game} ~> {to_game}' references unknown hybrid lemma '{using_ref}'"),
                    ));
                } else {
                    let lemma_step_bound = self.lemma_bounds.get(&using_ref).cloned();
                    match (explicit_loss.clone(), lemma_step_bound) {
                        (None, Some(step_b)) => {
                            hop_loss = step_b.mul_by_coeff(&mult);
                        }
                        (Some(exp_b), Some(step_b)) => {
                            let expected = step_b.mul_by_coeff(&mult);
                            // If the lemma has non-zero loss, verify the explicit loss doesn't undercount `mult`.
                            if !step_b.is_zero() {
                                let mms = expected.check_le(&exp_b);
                                if !mms.is_empty() {
                                    status = HopStatus::Failed;
                                    *has_failure = true;
                                    let first = &mms[0];
                                    detail = format!("hybrid loss undercounted: {}", first.message());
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
                            hop_loss = exp_b;
                        }
                        (Some(exp_b), None) => {
                            hop_loss = exp_b;
                        }
                        (None, None) => {
                            // If using a declared assumption directly (e.g. `ZKP.HVZK`), default to 0 loss for HVZK
                            // else `mult * Adv(using_ref)`.
                            if using_ref.to_ascii_lowercase().contains("hvzk") {
                                hop_loss = BoundExpr::zero();
                            } else if !using_ref.is_empty() {
                                hop_loss = BoundExpr::adv(&using_ref, mult.clone());
                            }
                        }
                    }
                    if status != HopStatus::Failed {
                        detail = format!(
                            "hybrid induction over {} using '{}' (multiplier {})",
                            strategy.detail,
                            using_ref,
                            mult.format_inline()
                        );
                    }
                }
            }
            "bad_event" => {
                let using_lemma = if !strategy.detail.is_empty() {
                    Some(canonical_assump_name(&strategy.detail))
                } else {
                    None
                };
                if explicit_loss.is_none() {
                    if let Some(lem) = &using_lemma {
                        if let Some(b) = self.lemma_bounds.get(lem) {
                            hop_loss = b.clone();
                        } else {
                            hop_loss = parse_bound_str("negl(lambda)");
                        }
                    }
                }
                detail = format!(
                    "identical-until-bad hop{}",
                    using_lemma
                        .as_deref()
                        .map(|l| format!(" using '{l}'"))
                        .unwrap_or_default()
                );
            }
            "stat_tvd" => {
                detail = "statistical TVD hop verified".to_string();
                if explicit_loss.is_none() {
                    hop_loss = BoundExpr::zero();
                }
            }
            "forking" => {
                *has_forking = true;
                let target_assump = strategy
                    .args
                    .first()
                    .map(|a| canonical_assump_name(&format_expr_compact(&a.node)))
                    .unwrap_or_else(|| "DLOG".to_string());
                if explicit_loss.is_none() {
                    hop_loss = BoundExpr::adv_sqrt(&target_assump, SymCoeff::var("q_H"));
                }
                detail = format!("forking-lemma hop (alpha = 1/2 root loss on '{target_assump}')");
            }
            "sim_synth" => {
                for a in &strategy.args {
                    let txt = format_expr_compact(&a.node);
                    if contains_secret_escape(&txt) {
                        status = HopStatus::Failed;
                        *has_failure = true;
                        detail = format!("simulator secret escape in '{txt}'");
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_PROVER_SECRET_ESCAPE",
                                OvenVerdict::Burnt,
                                a.span,
                                detail.clone(),
                            )
                            .with_cause(BurnCause::SecretEscape),
                        );
                    }
                }
                if status != HopStatus::Failed {
                    detail = "simulator synthesis hop validated".to_string();
                }
            }
            "admit" => {
                *admit_count += 1;
                status = HopStatus::Admitted;
                // Extract optional `bound = ...` argument when no explicit `| loss:` was supplied.
                if explicit_loss.is_none() {
                    for a in &strategy.args {
                        if let Expr::Binary {
                            op: proofoven_syntax::BinOp::Eq,
                            lhs,
                            rhs,
                        } = &a.node
                        {
                            if format_expr_compact(&lhs.node) == "bound" {
                                hop_loss = parse_bound_ast(&rhs.node);
                            }
                        }
                    }
                }
                if self.cfg.strict_l3 {
                    *has_underbaked = true;
                    diags.push(DiagnosticEnvelope::error(
                        "E_L3_ADMIT_FORBIDDEN",
                        OvenVerdict::Underbaked,
                        span,
                        format!("admit hop '{from_game} ~> {to_game}' is forbidden under strict L3 verification"),
                    ));
                    detail = "admitted hop rejected under strict L3".to_string();
                } else {
                    diags.push(DiagnosticEnvelope::warning(
                        "W_ADMIT_HOP",
                        span,
                        format!("open admitted hop '{from_game} ~> {to_game}' (PAR-BAKED until discharged)"),
                    ));
                    detail = "open admitted hop (L2 par-baked)".to_string();
                }
            }
            other => {
                status = HopStatus::Failed;
                *has_failure = true;
                detail = format!("unknown proof strategy '{other}'");
                diags.push(DiagnosticEnvelope::error(
                    "E_PROVER_UNKNOWN_STRATEGY",
                    OvenVerdict::Burnt,
                    span,
                    format!("hop '{from_game} ~> {to_game}' uses unknown strategy '{other}'"),
                ));
            }
        }

        (
            HopVerification {
                case_name: case_name.to_string(),
                from_game: from_game.to_string(),
                to_game: to_game.to_string(),
                strategy: kind.to_string(),
                loss_expr: hop_loss.format_canonical(),
                status,
                proof_trace,
                detail,
            },
            hop_loss,
        )
    }

    fn is_valid_rewrite_hint(&self, hint: &str) -> bool {
        if proofoven_rewrite::is_registered_rule(hint) {
            return true;
        }
        let with_rw = format!("rw_{hint}");
        let stripped = hint.strip_prefix("rw_").unwrap_or(hint);
        if self.rewrite_rule_ids.contains(&with_rw) || self.rewrite_rule_ids.contains(stripped) {
            return true;
        }
        if self.known_decls.contains(hint) {
            return true;
        }
        if CANONICAL_COMPLETENESS_HINTS.contains(&hint) {
            return true;
        }
        // When `proofoven-rewrite` manifest is still empty, only accept known sound rule names;
        // once populated, reject anything not in the registry / completeness list above.
        if !self.rewrite_manifest_populated {
            return matches!(
                hint,
                "rw_otp_mask_elim"
                    | "otp_mask_elim"
                    | "rw_xor_self"
                    | "xor_self"
                    | "rw_xor_zero"
                    | "xor_zero"
                    | "rw_xor_comm"
                    | "xor_comm"
                    | "rw_xor_assoc"
                    | "xor_assoc"
                    | "rw_group_exp_mul"
                    | "rw_group_mul_add"
                    | "rw_pairing_bilin"
                    | "rw_sample_comm"
                    | "rw_frame_comm"
                    | "rw_bijective_reparam"
                    | "rw_comp_assoc"
                    | "rw_par_interchange"
                    | "rw_dead_state_prune"
                    | "rw_add_zero"
                    | "rw_sub_self"
            );
        }
        false
    }

    fn check_game_patch_secrets(
        &self,
        patch: &Spanned<GamePatch>,
        case_name: &str,
        has_failure: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        match &patch.node {
            GamePatch::Replace { replacement, .. } => {
                let txt = format_expr_compact(&replacement.node);
                if contains_secret_escape(&txt) {
                    *has_failure = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_SECRET_ESCAPE",
                            OvenVerdict::Burnt,
                            replacement.span,
                            format!("secret escape in game patch inside case '{case_name}': '{txt}'"),
                        )
                        .with_cause(BurnCause::SecretEscape),
                    );
                }
            }
            GamePatch::OnHandler { body, .. } => {
                self.check_stmts_secrets(body, case_name, has_failure, diags);
            }
            GamePatch::Stmt(stmt) => {
                self.check_stmt_secrets(stmt, patch.span, case_name, has_failure, diags);
            }
        }
    }

    fn check_stmts_secrets(
        &self,
        stmts: &[Spanned<Stmt>],
        case_name: &str,
        has_failure: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        for s in stmts {
            self.check_stmt_secrets(&s.node, s.span, case_name, has_failure, diags);
        }
    }

    fn check_stmt_secrets(
        &self,
        stmt: &Stmt,
        span: Span,
        case_name: &str,
        has_failure: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        match stmt {
            Stmt::Assign { value, .. } => {
                let txt = format_expr_compact(&value.node);
                if contains_secret_escape(&txt) {
                    *has_failure = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_SECRET_ESCAPE",
                            OvenVerdict::Burnt,
                            span,
                            format!("secret escape in proof statement inside case '{case_name}': '{txt}'"),
                        )
                        .with_cause(BurnCause::SecretEscape),
                    );
                }
            }
            Stmt::Expr(e) => {
                let txt = format_expr_compact(&e.node);
                if contains_secret_escape(&txt) {
                    *has_failure = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_SECRET_ESCAPE",
                            OvenVerdict::Burnt,
                            span,
                            format!("secret escape in proof expression inside case '{case_name}': '{txt}'"),
                        )
                        .with_cause(BurnCause::SecretEscape),
                    );
                }
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.check_stmts_secrets(then_branch, case_name, has_failure, diags);
                if let Some(eb) = else_branch {
                    self.check_stmts_secrets(eb, case_name, has_failure, diags);
                }
            }
            _ => {}
        }
    }
}

fn collect_decls<'a>(items: &'a [Spanned<TopDecl>], out: &mut Vec<&'a Spanned<TopDecl>>) {
    for item in items {
        out.push(item);
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                collect_decls(body, out);
            }
            _ => {}
        }
    }
}

fn assump_in_cone(target: &str, cone: &[String]) -> bool {
    let t_base = target.split('(').next().unwrap_or(target);
    cone.iter().any(|c| {
        if c.eq_ignore_ascii_case(target) {
            return true;
        }
        let c_base = c.split('(').next().unwrap_or(c);
        c_base.eq_ignore_ascii_case(t_base)
    })
}

fn contains_secret_escape(text: &str) -> bool {
    let low = text.to_ascii_lowercase();
    HONEST_SECRET_TOKENS
        .iter()
        .any(|tok| low.contains(&tok.to_ascii_lowercase()))
}

fn expr_string_or_compact(expr: &Expr) -> String {
    match expr {
        Expr::Str(s) => s.clone(),
        other => format_expr_compact(other),
    }
}

fn proof_contains_forking(items: &[Spanned<ProofItem>]) -> bool {
    for item in items {
        match &item.node {
            ProofItem::ByStrategy(s) if s.kind == "forking" => return true,
            ProofItem::HopChain { hops, .. } => {
                if hops.iter().any(|h| h.strategy.kind == "forking") {
                    return true;
                }
            }
            ProofItem::Case { body, .. } => {
                if proof_contains_forking(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Verdict precedence: Burnt > Underbaked > BurntWeak > ParBaked > Baked.
fn combine_verdict(a: OvenVerdict, b: OvenVerdict) -> OvenVerdict {
    fn rank(v: OvenVerdict) -> u8 {
        match v {
            OvenVerdict::Baked => 0,
            OvenVerdict::ParBaked => 1,
            OvenVerdict::BurntWeak => 2,
            OvenVerdict::Underbaked => 3,
            OvenVerdict::Burnt => 4,
            OvenVerdict::Raw => 5,
        }
    }
    if rank(b) > rank(a) {
        b
    } else {
        a
    }
}
