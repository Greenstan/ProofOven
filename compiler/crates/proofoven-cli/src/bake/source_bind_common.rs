use proofoven_ir::TypedIr;
use proofoven_lean_bridge::certcheck_bridge::parse_rat_bound;
use proofoven_prover::{HopStatus, ProverReport};
use proofoven_syntax::{BinOp, Expr, Spanned, TopDecl};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// Diagnostic code emitted when `oven verify-cert --source <file.oven>` detects a
/// pre-checker header binding mismatch between a `ProofCertificateV1` and the `.oven` source.
pub const E_CERT_SOURCE_MISMATCH: &str = "E_CERT_SOURCE_MISMATCH";

pub(super) fn flatten_source_decls<'a>(
    items: &'a [Spanned<TopDecl>],
    out: &mut Vec<&'a Spanned<TopDecl>>,
) {
    for item in items {
        out.push(item);
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => flatten_source_decls(body, out),
            _ => {}
        }
    }
}

/// Collect `(theorem_name, optional_claim_endpoints)` in exact DFS declaration order from the AST,
/// preserving distinct ordinal entries when multiple modules declare theorems with the same name (`Opus R2-8`).
pub(super) fn source_theorem_ast_decls(ir: &TypedIr) -> Vec<(String, Option<(String, String, bool)>)> {
    let mut all = Vec::new();
    flatten_source_decls(&ir.ast.items, &mut all);
    let mut out = Vec::new();
    for d in all {
        match &d.node {
            TopDecl::Theorem { name, headers, .. } | TopDecl::Lemma { name, headers, .. } => {
                let endpoints = headers.claim.as_ref().and_then(|claim| {
                    if let Expr::Binary {
                        op:
                            BinOp::Indist
                            | BinOp::IndistComp
                            | BinOp::IndistStat
                            | BinOp::IndistPerf,
                        lhs,
                        rhs,
                    } = &claim.node
                    {
                        Some((
                            proofoven_prover::bound_algebra::format_expr_compact(&lhs.node),
                            proofoven_prover::bound_algebra::format_expr_compact(&rhs.node),
                            proofoven_prover::game_lower::expr_eq_ignore_span(&lhs.node, &rhs.node),
                        ))
                    } else {
                        None
                    }
                });
                out.push((name.clone(), endpoints));
            }
            _ => {}
        }
    }
    out
}

#[derive(Debug, Clone)]
pub(super) struct ExpectedCertSlot {
    pub(super) thm_idx: usize,
    pub(super) report_thm_idx: Option<usize>,
    pub(super) ast_thm_idx: Option<usize>,
    pub(super) base_theorem_name: String,
    pub(super) cert_name: String,
    pub(super) case_suffix: Option<String>,
}

pub(super) fn unqualified_decl_name(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// Build the exact ordinal `(thm_idx, case)` certificate slots for `--source` (`Opus R2-7` & `R2-8`),
/// pairing each `ir.theorem_items[thm_idx]` 1-to-1 with its own `prover_report.theorems[report_thm_idx]`
/// and `ast_theorems[ast_thm_idx]` by occurrence order rather than first-match `.find(|t| t.name == ...)`.
/// Supports module-qualified `TheoremItem.name` (e.g. `Mod.thm`) matching unqualified AST/certificate names.
pub(super) fn expected_per_case_cert_slots(
    ir: &TypedIr,
    prover_report: &ProverReport,
    ast_theorems: &[(String, Option<(String, String, bool)>)],
) -> Vec<ExpectedCertSlot> {
    let mut used_report = vec![false; prover_report.theorems.len()];
    let mut used_ast = vec![false; ast_theorems.len()];
    let mut slots = Vec::new();

    for (thm_idx, thm_item) in ir.theorem_items.iter().enumerate() {
        let short_name = unqualified_decl_name(&thm_item.name);
        let report_thm_idx = prover_report
            .theorems
            .iter()
            .enumerate()
            .find(|(ri, rt)| !used_report[*ri] && rt.theorem_name == thm_item.name)
            .or_else(|| {
                prover_report
                    .theorems
                    .iter()
                    .enumerate()
                    .find(|(ri, rt)| !used_report[*ri] && rt.theorem_name == short_name)
            })
            .map(|(ri, _)| {
                used_report[ri] = true;
                ri
            });
        let ast_thm_idx = ast_theorems
            .iter()
            .enumerate()
            .find(|(ai, (aname, _))| !used_ast[*ai] && *aname == thm_item.name)
            .or_else(|| {
                ast_theorems
                    .iter()
                    .enumerate()
                    .find(|(ai, (aname, _))| !used_ast[*ai] && *aname == short_name)
            })
            .map(|(ai, _)| {
                used_ast[ai] = true;
                ai
            });
        let cert_base = report_thm_idx
            .map(|ri| prover_report.theorems[ri].theorem_name.as_str())
            .or_else(|| ast_thm_idx.map(|ai| ast_theorems[ai].0.as_str()))
            .unwrap_or(short_name);

        let mut case_names: Vec<&str> = Vec::new();
        if let Some(ri) = report_thm_idx {
            for h in &prover_report.theorems[ri].hops {
                if !case_names.contains(&h.case_name.as_str()) {
                    case_names.push(h.case_name.as_str());
                }
            }
        }
        if case_names.len() > 1 {
            for case_name in case_names {
                let sanitized = proofoven_lean_bridge::emit::sanitize_ident(case_name);
                slots.push(ExpectedCertSlot {
                    thm_idx,
                    report_thm_idx,
                    ast_thm_idx,
                    base_theorem_name: cert_base.to_string(),
                    cert_name: format!("{cert_base}__{sanitized}"),
                    case_suffix: Some(sanitized),
                });
            }
        } else {
            slots.push(ExpectedCertSlot {
                thm_idx,
                report_thm_idx,
                ast_thm_idx,
                base_theorem_name: cert_base.to_string(),
                cert_name: cert_base.to_string(),
                case_suffix: None,
            });
        }
    }
    slots
}

/// Match a bundle certificate to an unmatched `ExpectedCertSlot`, preferring an exact
/// `(cert_name, claim_start, claim_end)` match so reordered bundles, `T`+`case` vs `T__case`
/// collisions (`Opus R2-7`), and same-named theorems across modules (`Opus R2-8`) each bind
/// to their exact slot without hijacking another theorem.
pub(super) fn match_expected_cert_slot(
    cert_theorem_name: &str,
    cert_claim_start: &str,
    cert_claim_end: &str,
    expected_slots: &[ExpectedCertSlot],
    matched_slots: &[bool],
    ast_theorems: &[(String, Option<(String, String, bool)>)],
) -> Option<usize> {
    // 1. Prefer exact `(cert_name, claim_start, claim_end)` match among unmatched slots.
    if let Some((slot_idx, _)) = expected_slots.iter().enumerate().find(|(si, slot)| {
        !matched_slots[*si]
            && slot.cert_name == cert_theorem_name
            && slot
                .ast_thm_idx
                .and_then(|ai| ast_theorems.get(ai))
                .and_then(|(_, ep)| ep.as_ref())
                .is_some_and(|(lhs, rhs, _)| lhs == cert_claim_start && rhs == cert_claim_end)
    }) {
        return Some(slot_idx);
    }
    // 2. Fallback to exact `cert_name` among unmatched slots (so tampered endpoints are checked
    //    against that slot's own source theorem and rejected with an explicit mismatch).
    expected_slots
        .iter()
        .enumerate()
        .find(|(si, slot)| !matched_slots[*si] && slot.cert_name == cert_theorem_name)
        .map(|(si, _)| si)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct SourceHopBinding {
    pub(super) from: String,
    pub(super) to: String,
    pub(super) loss: proofoven_certcheck::RatBound,
}

pub(super) fn canonical_bound(mut b: proofoven_certcheck::RatBound) -> proofoven_certcheck::RatBound {
    b.canonicalize();
    b
}

/// Extract the mechanically verified source proof hop chain for a specific ordinal
/// `ExpectedCertSlot` from a fresh prover run over `--source` (`Opus R2-7` & `R2-8`).
pub(super) fn source_theorem_hops_for_slot(
    report: &ProverReport,
    slot: &ExpectedCertSlot,
) -> Result<Vec<SourceHopBinding>, String> {
    let thm = slot
        .report_thm_idx
        .and_then(|ri| report.theorems.get(ri))
        .ok_or_else(|| {
            format!(
                "theorem `{}` (slot #{}) not found in prover report",
                slot.base_theorem_name, slot.thm_idx
            )
        })?;
    let selected: Vec<&proofoven_prover::HopVerification> = match &slot.case_suffix {
        None => thm.hops.iter().collect(),
        Some(suffix) => thm
            .hops
            .iter()
            .filter(|h| proofoven_lean_bridge::emit::sanitize_ident(&h.case_name) == *suffix)
            .collect(),
    };
    if slot.case_suffix.is_some() && selected.is_empty() && !thm.hops.is_empty() {
        return Err(format!(
            "source proof case `{}` not found for theorem `{}`",
            slot.cert_name, slot.base_theorem_name
        ));
    }
    let mut out = Vec::with_capacity(selected.len());
    for (i, h) in selected.iter().enumerate() {
        if h.status != HopStatus::Verified {
            return Err(format!(
                "source theorem `{}` hop[{i}] ({} ~> {}) is not mechanically verified (status {:?})",
                slot.base_theorem_name, h.from_game, h.to_game, h.status
            ));
        }
        out.push(SourceHopBinding {
            from: h.from_game.clone(),
            to: h.to_game.clone(),
            loss: canonical_bound(parse_rat_bound(&h.loss_expr)),
        });
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn bind_claim_endpoints_and_hops(
    cert_idx: usize,
    cert_theorem_name: &str,
    slot: &ExpectedCertSlot,
    source_path: &Path,
    ast_theorems: &[(String, Option<(String, String, bool)>)],
    prover_report: &ProverReport,
    cert_claim_start: &str,
    cert_claim_end: &str,
    cert_hops: &[SourceHopBinding],
    source_games: &BTreeMap<String, proofoven_certcheck::GameIr>,
) -> Vec<String> {
    let mut mismatches = Vec::new();
    let src_claim = slot
        .ast_thm_idx
        .and_then(|ai| ast_theorems.get(ai))
        .and_then(|(_, ep)| ep.clone());
    let src_hops = match source_theorem_hops_for_slot(prover_report, slot) {
        Ok(h) => h,
        Err(e) => {
            mismatches.push(format!(
                "cert[{cert_idx}] (`{cert_theorem_name}`): source `{}` proof binding failed: {e}",
                source_path.display()
            ));
            return mismatches;
        }
    };

    // 1) Claim endpoints must equal the source theorem's claimed endpoints (or, for
    //    non-indistinguishability claims, the endpoints of its source proof chain).
    if let Some((lhs, rhs, identical)) = &src_claim {
        if cert_claim_start != lhs || cert_claim_end != rhs {
            mismatches.push(format!(
                "cert[{cert_idx}] (`{cert_theorem_name}`): claim endpoints mismatch (cert={} ~> {}, source={} ~> {})",
                cert_claim_start, cert_claim_end, lhs, rhs
            ));
        }
        if src_hops.is_empty() && !identical && cert_hops.is_empty() {
            mismatches.push(format!(
                "cert[{cert_idx}] (`{cert_theorem_name}`): empty hop chain cannot discharge non-identical source endpoints {} ~> {}",
                lhs, rhs
            ));
        }
    } else if !src_hops.is_empty() {
        let first_from = &src_hops[0].from;
        let last_to = &src_hops[src_hops.len() - 1].to;
        if cert_claim_start != first_from || cert_claim_end != last_to {
            mismatches.push(format!(
                "cert[{cert_idx}] (`{cert_theorem_name}`): claim endpoints mismatch (cert={} ~> {}, source proof={} ~> {})",
                cert_claim_start, cert_claim_end, first_from, last_to
            ));
        }
    } else {
        mismatches.push(format!(
            "cert[{cert_idx}] (`{cert_theorem_name}`): source theorem has no resolvable claim endpoints or proof hops in `{}`",
            source_path.display()
        ));
    }

    // 2) Certificate hop chain must match the source proof's hop chain exactly
    //    (length, endpoint games, and canonical losses).
    if cert_hops.len() != src_hops.len() {
        mismatches.push(format!(
            "cert[{cert_idx}] (`{cert_theorem_name}`): hop chain length mismatch (cert={}, source={})",
            cert_hops.len(),
            src_hops.len()
        ));
    } else {
        for (i, (ch, sh)) in cert_hops.iter().zip(src_hops.iter()).enumerate() {
            if ch.from != sh.from || ch.to != sh.to {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{cert_theorem_name}`): hop[{i}] endpoints mismatch (cert={} ~> {}, source={} ~> {})",
                    ch.from, ch.to, sh.from, sh.to
                ));
            }
            if ch.loss != sh.loss {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{cert_theorem_name}`): hop[{i}] loss mismatch (cert={:?}, source={:?})",
                    ch.loss, sh.loss
                ));
            }
        }
    }

    // 3) Claim endpoints and every hop endpoint must name concrete source games.
    let source_game_names: BTreeSet<&str> =
        source_games.keys().map(String::as_str).collect();
    let mut endpoint_names: Vec<&str> = vec![cert_claim_start, cert_claim_end];
    for h in cert_hops {
        endpoint_names.push(&h.from);
        endpoint_names.push(&h.to);
    }
    let mut seen = BTreeSet::new();
    for name in endpoint_names {
        if !seen.insert(name) {
            continue;
        }
        if !source_game_names.contains(name) {
            mismatches.push(format!(
                "cert[{cert_idx}] (`{cert_theorem_name}`): endpoint game `{name}` is not a concrete game defined in source `{}`",
                source_path.display()
            ));
        }
    }
    mismatches
}
