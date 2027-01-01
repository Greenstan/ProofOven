use proofoven_ir::{BurnCause, OvenVerdict, TypedIr};
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use super::game_collect::{FiniteGameDef, collect_consts, collect_games};
use super::rat::{BigRat, falsify_finite_dist_named};
use super::status::{
    FiniteGameSkipReason, GameDistOutcome, ReductionFalsifyReport, SkippedFiniteGameCheck,
    eval_finite_game_dist_status,
};
use super::symbolic::SymEval;
use super::symbolic_eval::{SymEnv, eval_exact_rat_env, eval_sym_env};
use crate::proto_falsify::format_expr_compact;
use crate::witness::{AccessModel, AttackGoal, AttackWitness, make_witness_diagnostic};

// ---------------------------------------------------------------------------
// Top-level Reduction Scanner
// ---------------------------------------------------------------------------

/// Scan all `Theorem` and `Lemma` declarations in `TypedIr` for falsifiable reduction bounds.
pub fn falsify_reductions(ir: &TypedIr) -> Vec<AttackWitness> {
    falsify_reductions_with_status(ir).witnesses
}

/// Scan all `Theorem` and `Lemma` declarations in `TypedIr`, keeping verified counterexample
/// witnesses separate from explicitly skipped (unverified) finite-domain game checks.
pub fn falsify_reductions_with_status(ir: &TypedIr) -> ReductionFalsifyReport {
    let mut witnesses = Vec::new();
    let mut skipped_games = Vec::new();
    let mut games = BTreeMap::new();
    collect_games(&ir.ast.items, &[], &mut games);
    let mut consts = BTreeMap::new();
    collect_consts(&ir.ast.items, &[], &mut consts);

    let mut decls = Vec::new();
    collect_top_decls_scoped(&ir.ast.items, &[], &mut decls);

    for (prefix, decl) in decls {
        match &decl.node {
            TopDecl::Theorem {
                name,
                headers,
                proof,
                ..
            }
            | TopDecl::Lemma {
                name,
                headers,
                proof,
                ..
            } => {
                inspect_theorem(
                    name,
                    headers,
                    proof,
                    decl.span,
                    &prefix,
                    &games,
                    &consts,
                    &mut witnesses,
                    &mut skipped_games,
                );
            }
            _ => {}
        }
    }
    ReductionFalsifyReport {
        witnesses,
        skipped_games,
    }
}

fn collect_top_decls_scoped<'a>(
    decls: &'a [Spanned<TopDecl>],
    prefix: &[String],
    out: &mut Vec<(Vec<String>, &'a Spanned<TopDecl>)>,
) {
    for d in decls {
        out.push((prefix.to_vec(), d));
        match &d.node {
            TopDecl::Module { name, body, .. }
            | TopDecl::Algebra { name, body, .. }
            | TopDecl::Scheme { name, body, .. } => {
                let mut next = prefix.to_vec();
                next.push(name.clone());
                collect_top_decls_scoped(body, &next, out);
            }
            TopDecl::Impl { body, .. } => {
                collect_top_decls_scoped(body, prefix, out);
            }
            TopDecl::Assumption { games, .. } => {
                collect_top_decls_scoped(games, prefix, out);
            }
            _ => {}
        }
    }
}

fn lookup_game<'a>(
    games: &'a BTreeMap<String, FiniteGameDef<'a>>,
    prefix: &[String],
    name: &str,
) -> Option<&'a FiniteGameDef<'a>> {
    for depth in (1..=prefix.len()).rev() {
        let qual = format!("{}.{name}", prefix[..depth].join("."));
        if let Some(g) = games.get(&qual) {
            return Some(g);
        }
    }
    games.get(name)
}

#[allow(clippy::too_many_arguments)]
fn inspect_theorem(
    name: &str,
    headers: &TheoremHeaders,
    proof: &[Spanned<ProofItem>],
    span: Span,
    prefix: &[String],
    games: &BTreeMap<String, FiniteGameDef<'_>>,
    consts: &BTreeMap<String, &Expr>,
    witnesses: &mut Vec<AttackWitness>,
    skipped_games: &mut Vec<SkippedFiniteGameCheck>,
) {
    let sym_env = SymEnv { consts, prefix };
    let bound_expr = headers.bound.as_ref().map(|b| &b.node);
    let bound_rat = bound_expr.and_then(|e| eval_exact_rat_env(e, &sym_env));
    let bound_is_negl = bound_expr.is_some_and(is_negl_expr);
    let bound_is_zero = bound_rat.as_ref().is_some_and(BigRat::is_zero);

    let mut hop_chains: Vec<Vec<&HopStep>> = Vec::new();
    let mut check_bounds: Vec<(&Expr, &Expr, Span)> = Vec::new();
    collect_proof_details(proof, &mut hop_chains, &mut check_bounds);

    // 1. Explicit CheckBound concrete rational violations (e.g., `check_bound 1/4 <= 0`).
    for (lhs, rhs, cb_span) in check_bounds {
        if let Some(lhs_r) = eval_exact_rat_env(lhs, &sym_env) {
            let rhs_opt = eval_exact_rat_env(rhs, &sym_env).or_else(|| {
                if is_negl_expr(rhs) && lhs_r.is_pos() {
                    Some(BigRat::zero())
                } else {
                    None
                }
            });
            if let Some(rhs_r) = rhs_opt {
                if lhs_r.gt(&rhs_r) {
                    witnesses.push(witness_from_rat_violation(
                        name, cb_span, &lhs_r, &rhs_r, "check_bound",
                    ));
                    return;
                }
            }
        }
    }

    // 2. Real finite-domain game-equivalence falsification (`AUD-CA-1`).
    if let Some(claim_expr) = headers.claim.as_ref().map(|c| &c.node) {
        if let Expr::Binary {
            op: BinOp::Indist | BinOp::IndistComp | BinOp::IndistStat | BinOp::IndistPerf,
            lhs,
            rhs,
        } = claim_expr
        {
            if let (Some(l_name), Some(r_name)) =
                (game_endpoint_name(&lhs.node), game_endpoint_name(&rhs.node))
            {
                if let (Some(lg), Some(rg)) =
                    (lookup_game(games, prefix, l_name), lookup_game(games, prefix, r_name))
                {
                    match (eval_finite_game_dist_status(lg), eval_finite_game_dist_status(rg)) {
                        (
                            GameDistOutcome::Evaluated(dist_l),
                            GameDistOutcome::Evaluated(dist_r),
                        ) => {
                            let target_bound = bound_rat
                                .clone()
                                .or_else(|| if bound_is_negl { Some(BigRat::zero()) } else { None });
                            if let Some(ref tb) = target_bound {
                                if let Some(w) = falsify_finite_dist_named(
                                    "RED-FINITE-TVD",
                                    name,
                                    span,
                                    tb,
                                    &dist_l,
                                    &dist_r,
                                ) {
                                    witnesses.push(w);
                                    return;
                                }
                            }
                        }
                        (l_out, r_out) => {
                            let any_patched = matches!(l_out, GameDistOutcome::SkippedPatched)
                                || matches!(r_out, GameDistOutcome::SkippedPatched);
                            let left_params = match l_out {
                                GameDistOutcome::SkippedParameterized(ps) => ps,
                                _ => Vec::new(),
                            };
                            let right_params = match r_out {
                                GameDistOutcome::SkippedParameterized(ps) => ps,
                                _ => Vec::new(),
                            };
                            let reason = if !left_params.is_empty() || !right_params.is_empty() {
                                FiniteGameSkipReason::ParameterizedGame {
                                    left_game: l_name.to_string(),
                                    right_game: r_name.to_string(),
                                    left_params,
                                    right_params,
                                }
                            } else if any_patched {
                                FiniteGameSkipReason::PatchedOrDerivedGame {
                                    left_game: l_name.to_string(),
                                    right_game: r_name.to_string(),
                                }
                            } else {
                                FiniteGameSkipReason::UnmodeledDomain {
                                    left_game: l_name.to_string(),
                                    right_game: r_name.to_string(),
                                }
                            };
                            skipped_games.push(SkippedFiniteGameCheck {
                                theorem_name: name.to_string(),
                                span,
                                reason,
                            });
                        }
                    }
                }
            }
        }
    }

    // 3. Header bound vs individual hop losses and sequential hop-chain sums.
    for chain in &hop_chains {
        let mut chain_sum = BigRat::zero();
        let mut first_loss_span = span;
        let mut saw_positive_rat = false;
        for hop in chain {
            let Some(loss_expr) = &hop.loss else {
                continue;
            };
            if let Some(lr) = eval_exact_rat_env(&loss_expr.node, &sym_env) {
                if lr.is_pos() {
                    if !saw_positive_rat {
                        first_loss_span = loss_expr.span.merge(span);
                        saw_positive_rat = true;
                    }
                    chain_sum = chain_sum.add(&lr);
                    if let Some(ref br) = bound_rat {
                        if lr.gt(br) {
                            witnesses.push(witness_from_rat_violation(
                                name,
                                loss_expr.span.merge(span),
                                &lr,
                                br,
                                "hop loss",
                            ));
                            return;
                        }
                    } else if bound_is_negl {
                        witnesses.push(witness_from_rat_violation(
                            name,
                            loss_expr.span.merge(span),
                            &lr,
                            &BigRat::zero(),
                            "hop loss vs negl",
                        ));
                        return;
                    }
                }
            } else if bound_is_zero {
                // Non-zero symbolic loss (e.g., Adv(DDH(G)), q_H / (q_H + 1)) contradicts claimed
                // `bound: 0`. Identically-zero rational differences (e.g., `q_H - q_H`,
                // `(2*q_H)/(2*q_H+2) - q_H/(q_H+1)`, `q^(a+b) - q^a * q^b`) cancel above.
                // Division by zero, `0^sym`, non-constant `if`, or unmodeled expressions fail
                // closed without fabricating a verified falsification.
                let mut visiting = BTreeSet::new();
                let SymEval::Val(sr) = eval_sym_env(&loss_expr.node, &sym_env, &mut visiting, 0)
                else {
                    continue;
                };
                if sr.num.is_empty() {
                    continue;
                }
                let loss_text = format_expr_compact(&loss_expr.node);
                if !loss_text.trim().is_empty() && loss_text.trim() != "0" {
                    let summary = format!(
                        "Reduction bound falsified in `{name}`: header claims `bound: 0`, yet hop to `{}` incurs non-zero loss `{loss_text}`.",
                        format_expr_compact(&hop.target.node)
                    );
                    let repairs = vec![
                        format!("Add the dropped loss term `{loss_text}` to `{name}`'s declared `bound:` header."),
                        "Verify whether the hop genuinely collapses to 0 via perfect indistinguishability.".to_string(),
                    ];
                    let diag = make_witness_diagnostic(
                        "E_REDUCTION_FALSIFIED",
                        OvenVerdict::Burnt,
                        loss_expr.span,
                        summary.clone(),
                        BurnCause::BoundFalsified,
                        "RED-FINITE-TVD",
                        &repairs,
                    );
                    witnesses.push(AttackWitness {
                        attack_id: "RED-FINITE-TVD".to_string(),
                        attack_class: "ReductionCounterexample".to_string(),
                        target_name: name.to_string(),
                        summary,
                        reexecuted_verified: true,
                        trace_steps: vec![
                            format!("Header claims exact bound 0 in `{name}`"),
                            format!(
                                "Hop `{}` carries non-zero symbolic loss `{loss_text}`",
                                format_expr_compact(&hop.target.node)
                            ),
                            "Non-zero loss contradicts exact bound 0 -> VERIFIED!".to_string(),
                        ],
                        recovered_secret: None,
                        observed_advantage: None,
                        claimed_bound: Some(0.0),
                        goal: Some(AttackGoal::SoundnessBreak),
                        access_model: Some(AccessModel::StaticAudit),
                        queries: None,
                        data_bytes: None,
                        repair_recipe: repairs,
                        diagnostic: diag,
                    });
                    return;
                }
            }
        }
        // Check cumulative sum of concrete positive hop losses along a single sequential chain.
        if saw_positive_rat {
            if let Some(ref br) = bound_rat {
                if chain_sum.gt(br) {
                    witnesses.push(witness_from_rat_violation(
                        name,
                        first_loss_span,
                        &chain_sum,
                        br,
                        "summed hop losses",
                    ));
                    return;
                }
            } else if bound_is_negl {
                witnesses.push(witness_from_rat_violation(
                    name,
                    first_loss_span,
                    &chain_sum,
                    &BigRat::zero(),
                    "summed hop losses vs negl",
                ));
                return;
            }
        }
    }
}

fn game_endpoint_name(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Ident(s) => Some(s.as_str()),
        _ => None,
    }
}

fn witness_from_rat_violation(
    target_name: &str,
    span: Span,
    loss: &BigRat,
    claimed: &BigRat,
    source_kind: &str,
) -> AttackWitness {
    let attack_id = if loss.is_quarter() {
        "RED-PSI-QUARTER"
    } else {
        "RED-FINITE-TVD"
    };
    let exceeds_prob = loss.gt(&BigRat::one());
    let summary = if exceeds_prob {
        format!(
            "Reduction bound falsified on `{target_name}`: exact {source_kind} = {} ({:.4}) exceeds claimed bound {} ({:.4}) and exceeds valid probability range [0, 1].",
            loss.fmt_exact(),
            loss.as_f64(),
            claimed.fmt_exact(),
            claimed.as_f64()
        )
    } else {
        format!(
            "Reduction bound falsified on `{target_name}`: exact {source_kind} = {} ({:.4}) strictly exceeds claimed bound {} ({:.4}).",
            loss.fmt_exact(),
            loss.as_f64(),
            claimed.fmt_exact(),
            claimed.as_f64()
        )
    };
    let repairs = vec![
        format!(
            "Correct the claimed reduction bound to account for the exact loss >= {} (or condition the hybrid transition on the missing freshness/non-collision event).",
            loss.fmt_exact()
        ),
        "Re-check probability arithmetic in the game-hop chain before attempting Lean 4 certification.".to_string(),
    ];
    let diag = make_witness_diagnostic(
        "E_REDUCTION_FALSIFIED",
        OvenVerdict::Burnt,
        span,
        summary.clone(),
        BurnCause::BoundFalsified,
        attack_id,
        &repairs,
    );
    AttackWitness {
        attack_id: attack_id.to_string(),
        attack_class: "ReductionCounterexample".to_string(),
        target_name: target_name.to_string(),
        summary,
        reexecuted_verified: true,
        trace_steps: vec![
            format!("Exact rational evaluation of {source_kind}: {}", loss.fmt_exact()),
            format!("Exact rational evaluation of claimed bound: {}", claimed.fmt_exact()),
            format!(
                "Exact check {} > {} -> COUNTEREXAMPLE VERIFIED!",
                loss.fmt_exact(),
                claimed.fmt_exact()
            ),
        ],
        recovered_secret: None,
        observed_advantage: Some(loss.as_f64()),
        claimed_bound: Some(claimed.as_f64()),
        goal: Some(AttackGoal::SoundnessBreak),
        access_model: Some(AccessModel::StaticAudit),
        queries: None,
        data_bytes: None,
        repair_recipe: repairs,
        diagnostic: diag,
    }
}

fn collect_proof_details<'a>(
    proof: &'a [Spanned<ProofItem>],
    hop_chains: &mut Vec<Vec<&'a HopStep>>,
    check_bounds: &mut Vec<(&'a Expr, &'a Expr, Span)>,
) {
    let mut seq_hops: Vec<&'a HopStep> = Vec::new();
    for item in proof {
        match &item.node {
            ProofItem::Case { body, .. } => {
                collect_proof_details(body, hop_chains, check_bounds);
            }
            ProofItem::HopChain { hops: chain, .. } => {
                seq_hops.extend(chain.iter());
            }
            ProofItem::CheckBound { lhs, rhs } => {
                check_bounds.push((&lhs.node, &rhs.node, item.span));
            }
            _ => {}
        }
    }
    if !seq_hops.is_empty() {
        hop_chains.push(seq_hops);
    }
}

fn is_negl_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(s) => s == "negl",
        Expr::Call { callee, .. } => {
            matches!(&callee.node, Expr::Ident(s) if s == "negl")
        }
        _ => false,
    }
}

