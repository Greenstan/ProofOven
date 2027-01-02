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
            | "W_MISSING_ZKP_VFY"
            | "W_HEURISTIC_FINDING"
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
    mod_prefix: &str,
    out: &mut Vec<(String, &'a str, Option<&'a Spanned<Expr>>, &'a [Spanned<ProofItem>])>,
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
                out.push((
                    mod_prefix.to_string(),
                    name.as_str(),
                    headers.claim.as_ref(),
                    proof.as_slice(),
                ));
            }
            TopDecl::Module { name, body, .. } => {
                let next_prefix = if mod_prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{mod_prefix}.{name}")
                };
                collect_ast_theorems_for_coverage(body, &next_prefix, out);
            }
            TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                collect_ast_theorems_for_coverage(body, mod_prefix, out);
            }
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
    let (target_mod, target_short) = match target_name.rsplit_once('.') {
        Some((m, s)) => (m, s),
        None => ("", target_name),
    };
    let mut ast_thms = Vec::new();
    collect_ast_theorems_for_coverage(&ast.items, "", &mut ast_thms);
    let mut short_name_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for (_, ast_name, _, _) in &ast_thms {
        *short_name_counts.entry(*ast_name).or_insert(0) += 1;
    }
    let mut used_report = vec![false; prover_report.theorems.len()];
    for (thm_mod, ast_name, claim_opt, proof) in ast_thms {
        let ast_qualified_name = if thm_mod.is_empty() {
            ast_name.to_string()
        } else {
            format!("{thm_mod}.{ast_name}")
        };
        let unique_short = short_name_counts.get(ast_name).copied().unwrap_or(0) == 1;
        let report_idx = prover_report
            .theorems
            .iter()
            .enumerate()
            .position(|(ri, rt)| !used_report[ri] && rt.theorem_name == ast_qualified_name)
            .or_else(|| {
                if unique_short {
                    prover_report
                        .theorems
                        .iter()
                        .enumerate()
                        .position(|(ri, rt)| !used_report[ri] && rt.theorem_name == ast_name)
                } else {
                    None
                }
            });
        let Some(report_idx) = report_idx else {
            continue;
        };
        used_report[report_idx] = true;
        let thm_report = &prover_report.theorems[report_idx];
        if !theorem_passes_for_coverage(thm_report, v3_certified_indices.contains(&report_idx)) {
            continue;
        }
        let same_scope_short = thm_mod == target_mod;
        let in_claim = claim_opt.is_some_and(|c| {
            claim_expr_mentions_ident(&c.node, target_name)
                || (same_scope_short && claim_expr_mentions_ident(&c.node, target_short))
        });
        let mut endpoints = BTreeSet::new();
        let mut local_games = BTreeMap::new();
        collect_proof_item_games_and_refs(proof, &mut local_games, &mut endpoints);
        let in_endpoints = endpoints
            .iter()
            .any(|e| e == target_name || (same_scope_short && e == target_short));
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
        let proto_short = proto.name.rsplit('.').next().unwrap_or(&proto.name);
        if target_covered_by_proved_theorem(ast, prover_report, v3_certified_indices, &proto.name) {
            continue;
        }
        if symbolic_proved_protos.contains(proto.name.as_str())
            || (symbolic_proved_protos.contains(proto_short)
                && !ir
                    .proto_items
                    .iter()
                    .any(|p| p.name != proto.name && p.name.rsplit('.').next().unwrap_or(&p.name) == proto_short))
        {
            continue;
        }
        if symbolic_unknown_protos.contains(proto.name.as_str())
            || (symbolic_unknown_protos.contains(proto_short)
                && !ir
                    .proto_items
                    .iter()
                    .any(|p| p.name != proto.name && p.name.rsplit('.').next().unwrap_or(&p.name) == proto_short))
        {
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

#[cfg(test)]
mod tests {
    use super::*;
    use proofoven_syntax::parse;

    fn mock_thm(name: &str, verdict: OvenVerdict) -> TheoremProofReport {
        TheoremProofReport {
            theorem_name: name.to_string(),
            protocol_blake3: String::new(),
            verdict,
            regime: proofoven_prover::SecurityRegime::Computational,
            claimed_bound: String::new(),
            summed_hop_bound: "0".to_string(),
            bound_algebra_valid: true,
            hops: Vec::new(),
            admit_count: 0,
            complexity: None,
            linkage_note: None,
            scheme_notion_claim: None,
            sim_claim: None,
            diagnostics: Vec::new(),
        }
    }

    #[test]
    fn coverage_matches_qualified_theorems_and_blocks_homonymous_cross_match() {
        let src = r#"
level L2
module M1:
  protocol P():
    parties: [Alice, Bob]
    round 1:
      Alice -> Bob: 1
  theorem t
    claim: P === P
  proof:
    P ~> P by egg | loss: 0
module M2:
  protocol P():
    parties: [Alice, Bob]
    round 1:
      Alice -> Bob: 1
  theorem t
    claim: P === P
  proof:
    P ~> P by egg | loss: 0
"#;
        let ast = parse(src).expect("parse");
        let empty = BTreeSet::new();

        // Reordered qualified reports: M2.t proved, M1.t burnt.
        let reordered = ProverReport {
            verdict: OvenVerdict::Burnt,
            theorems: vec![
                mock_thm("M2.t", OvenVerdict::Baked),
                mock_thm("M1.t", OvenVerdict::Burnt),
            ],
            diagnostics: Vec::new(),
        };
        assert!(!target_covered_by_proved_theorem(
            &ast,
            &reordered,
            &empty,
            "M1.P"
        ));
        assert!(target_covered_by_proved_theorem(
            &ast,
            &reordered,
            &empty,
            "M2.P"
        ));

        // Ambiguous unqualified reports MUST NOT cross-match homonymous M1.t / M2.t.
        let unqualified_ambig = ProverReport {
            verdict: OvenVerdict::Baked,
            theorems: vec![mock_thm("t", OvenVerdict::Baked)],
            diagnostics: Vec::new(),
        };
        assert!(!target_covered_by_proved_theorem(
            &ast,
            &unqualified_ambig,
            &empty,
            "M1.P"
        ));
        assert!(!target_covered_by_proved_theorem(
            &ast,
            &unqualified_ambig,
            &empty,
            "M2.P"
        ));

        // Unique unqualified short name still falls back cleanly.
        let unique_src = r#"
level L2
module M1:
  protocol P():
    parties: [Alice, Bob]
    round 1:
      Alice -> Bob: 1
  theorem unique_t
    claim: P === P
  proof:
    P ~> P by egg | loss: 0
"#;
        let unique_ast = parse(unique_src).expect("parse unique");
        let unique_rep = ProverReport {
            verdict: OvenVerdict::Baked,
            theorems: vec![mock_thm("unique_t", OvenVerdict::Baked)],
            diagnostics: Vec::new(),
        };
        assert!(target_covered_by_proved_theorem(
            &unique_ast,
            &unique_rep,
            &empty,
            "M1.P"
        ));
    }
}
