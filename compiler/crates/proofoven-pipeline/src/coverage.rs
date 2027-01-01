//! Coverage checks and strict blocking security warning classification.

use crate::claim_gate::scope_matches_ident;
use crate::claim_types::ClaimSet;
use crate::claim_validate::collect_proof_item_games_and_refs;
use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, TypedIr};
use proofoven_prover::{HopStatus, ProverReport, TheoremProofReport};
use proofoven_syntax::{Expr, ProofItem, SourceFile, Spanned, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

/// Extract optional `[target_name]` prefix from a `W_ATTACK_INCONCLUSIVE` diagnostic
/// and test whether it falls inside at least one declared claim's scope.
pub fn attack_inconclusive_in_scope(claims: &ClaimSet, d: &DiagnosticEnvelope) -> bool {
    if d.code != "W_ATTACK_INCONCLUSIVE" {
        return false;
    }
    if claims.claims.is_empty() {
        return true;
    }
    let target = d
        .message
        .strip_prefix('[')
        .and_then(|rest| rest.split_once(']'))
        .map(|(t, _)| t.trim())
        .filter(|t| !t.is_empty());
    let Some(target) = target else {
        return true;
    };
    claims.claims.iter().any(|c| {
        c.scoped_targets
            .as_ref()
            .is_none_or(|targets| scope_matches_ident(targets, target))
    })
}

/// High-severity security warnings that MUST prevent `✓ BAKED` / `◌ PROOFED`
/// and exit non-zero under `--strict`.
pub fn is_strict_blocking_security_warning(d: &DiagnosticEnvelope) -> bool {
    matches!(
        d.code.as_str(),
        "W_BROKEN_PRIMITIVE"
            | "W_SMALL_KEYSPACE"
            | "E_INFOFLOW_SECRET_LEAK"
            | "W_SCHEME_ROUNDTRIP_UNTESTABLE"
            | "W_ATTACK_INCONCLUSIVE"
    )
}

pub fn has_untyped_scheme_param(items: &[Spanned<TopDecl>]) -> bool {
    items.iter().any(|item| match &item.node {
        TopDecl::Scheme { body, .. } => body.iter().any(|member| match &member.node {
            TopDecl::Fn { params, .. } => params.iter().any(|p| p.ty.is_none()),
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => has_untyped_scheme_param(body),
            _ => false,
        }),
        TopDecl::Module { body, .. }
        | TopDecl::Algebra { body, .. }
        | TopDecl::Impl { body, .. } => has_untyped_scheme_param(body),
        _ => false,
    })
}

pub fn theorem_passes_for_coverage(thm: &TheoremProofReport, is_v3_certified: bool) -> bool {
    let passes = matches!(thm.verdict, OvenVerdict::Baked | OvenVerdict::Proofed)
        || (is_v3_certified && thm.verdict == OvenVerdict::Underbaked);
    let has_blocking_inconc =
        !is_v3_certified && thm.hops.iter().any(|h| h.status == HopStatus::Inconclusive);
    passes && thm.admit_count == 0 && !has_blocking_inconc
}

fn expr_qualified_path(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(id) => Some(id.clone()),
        Expr::Field { base, field } => {
            Some(format!("{}.{field}", expr_qualified_path(&base.node)?))
        }
        _ => None,
    }
}

fn claim_expr_mentions_ident(expr: &Expr, target: &str) -> bool {
    match expr {
        Expr::Ident(id) => id == target,
        Expr::Realizes { proto, .. } => claim_expr_mentions_ident(&proto.node, target),
        Expr::Binary { lhs, rhs, .. } => {
            claim_expr_mentions_ident(&lhs.node, target)
                || claim_expr_mentions_ident(&rhs.node, target)
        }
        Expr::Call { callee, args, .. } => {
            claim_expr_mentions_ident(&callee.node, target)
                || args
                    .iter()
                    .any(|a| claim_expr_mentions_ident(&a.value.node, target))
        }
        Expr::Field { base, field } => {
            if target.contains('.')
                && let Some(prefix) = expr_qualified_path(&base.node)
                && format!("{prefix}.{field}") == target
            {
                true
            } else {
                claim_expr_mentions_ident(&base.node, target)
            }
        }
        _ => false,
    }
}

fn collect_ast_theorems_for_coverage<'a>(
    items: &'a [Spanned<TopDecl>],
    out: &mut Vec<(&'a str, Option<&'a Spanned<Expr>>, &'a [Spanned<ProofItem>])>,
) {
    for it in items {
        match &it.node {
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
                out.push((name.as_str(), headers.claim.as_ref(), proof.as_slice()));
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_ast_theorems_for_coverage(body, out),
            _ => {}
        }
    }
}

fn target_covered_by_proved_theorem(
    ast: &SourceFile,
    prover_report: &ProverReport,
    v3_certified_indices: &BTreeSet<usize>,
    target_name: &str,
) -> bool {
    let mut ast_thms = Vec::new();
    collect_ast_theorems_for_coverage(&ast.items, &mut ast_thms);
    let mut used_report = vec![false; prover_report.theorems.len()];
    for (ast_name, claim_opt, proof) in ast_thms {
        let Some(report_idx) = prover_report
            .theorems
            .iter()
            .enumerate()
            .position(|(ri, rt)| !used_report[ri] && rt.theorem_name == ast_name)
        else {
            continue;
        };
        used_report[report_idx] = true;
        let thm_report = &prover_report.theorems[report_idx];
        if !theorem_passes_for_coverage(thm_report, v3_certified_indices.contains(&report_idx)) {
            continue;
        }
        let in_claim = claim_opt.is_some_and(|c| claim_expr_mentions_ident(&c.node, target_name));
        let mut endpoints = BTreeSet::new();
        let mut local_games = BTreeMap::new();
        collect_proof_item_games_and_refs(proof, &mut local_games, &mut endpoints);
        let in_endpoints = endpoints.iter().any(|e| e == target_name);
        if in_claim || in_endpoints {
            return true;
        }
    }
    false
}

pub fn collect_uncovered_security_target_diags(
    ast: &SourceFile,
    ir: &TypedIr,
    prover_report: &ProverReport,
    v3_certified_indices: &BTreeSet<usize>,
    symbolic_proved_protos: &BTreeSet<&str>,
    symbolic_unknown_protos: &BTreeSet<&str>,
) -> (Vec<DiagnosticEnvelope>, bool) {
    let mut diags = Vec::new();
    let mut any_underbaked = false;
    for proto in &ir.proto_items {
        let has_security_header = proto.threat.is_some()
            || proto.realizes.is_some()
            || !proto.assuming.is_empty()
            || !proto.requires.is_empty();
        if !has_security_header {
            continue;
        }
        if target_covered_by_proved_theorem(ast, prover_report, v3_certified_indices, &proto.name) {
            continue;
        }
        if symbolic_proved_protos.contains(proto.name.as_str()) {
            continue;
        }
        if symbolic_unknown_protos.contains(proto.name.as_str()) {
            any_underbaked = true;
            continue;
        }
        diags.push(
            DiagnosticEnvelope::error(
                "E_PROVER_EMPTY_PROOF",
                OvenVerdict::Underbaked,
                proto.span,
                format!(
                    "Protocol `{}` declares security headers (`threat`/`assuming`/`realizes`/`requires`) but has no covering proved theorem; cannot award PROOFED.",
                    proto.name
                ),
            )
            .with_cause(BurnCause::CapabilityGap)
            .with_repair(format!(
                "Add a `theorem` proving the security property of protocol `{}`.",
                proto.name
            )),
        );
        any_underbaked = true;
    }
    for z in &ir.zktx_items {
        if target_covered_by_proved_theorem(ast, prover_report, v3_certified_indices, &z.name) {
            continue;
        }
        diags.push(
            DiagnosticEnvelope::error(
                "E_PROVER_EMPTY_PROOF",
                OvenVerdict::Underbaked,
                z.span,
                format!(
                    "ZK contract `zk_tx {}` has no covering proved soundness theorem; cannot award PROOFED.",
                    z.name
                ),
            )
            .with_cause(BurnCause::CapabilityGap)
            .with_repair(format!(
                "Add a soundness `theorem` for `zk_tx {}` or run `oven attack --pillar zk`.",
                z.name
            )),
        );
        any_underbaked = true;
    }
    (diags, any_underbaked)
}
