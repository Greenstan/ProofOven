use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::*;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{callee_base_name, collect_expr_idents, format_expr, is_quantum_text};
use crate::types::ProtoItem;

use super::expr_head_name;

// ---------------------------------------------------------------------------
// Gate 3: E_ADEQ_WEAK_PRIMITIVE, E_ADEQ_QUANTUM_RO_MISMATCH, E_ADEQ_DOMAIN_SEP_COLLISION
// ---------------------------------------------------------------------------

pub(super) fn gate3_primitives_and_oracles(
    decls: &[&Spanned<TopDecl>],
    proto_map: &BTreeMap<&str, &ProtoItem>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // 3a. Domain separation collisions across ROM("...") / QROM("...") declarations
    let mut dom_tags: BTreeMap<String, (String, Span)> = BTreeMap::new();
    for decl in decls {
        match &decl.node {
            TopDecl::Protocol { oracles, .. } => {
                for (oname, oexpr) in oracles {
                    record_rom_tag(oname, &oexpr.node, oexpr.span, &mut dom_tags, diags);
                }
            }
            TopDecl::Oracle { name, body, .. } => {
                for s in body {
                    if let Stmt::Expr(e) | Stmt::Assign { value: e, .. } = &s.node {
                        record_rom_tag(name, &e.node, e.span, &mut dom_tags, diags);
                    }
                }
            }
            TopDecl::Stub { name, as_ideal: Some(ideal), .. } => {
                if let Some(tag) = ideal.node.random_oracle_tag() {
                    record_rom_tag_value(name, tag, ideal.span, &mut dom_tags, diags);
                }
            }
            _ => {}
        }
    }

    // Map simulator name -> target protocol name.
    let mut sim_to_proto: BTreeMap<String, String> = BTreeMap::new();
    for decl in decls {
        if let TopDecl::Simulator { name, for_proto, .. } = &decl.node {
            if let Some(p) = expr_head_name(&for_proto.node) {
                sim_to_proto.insert(name.clone(), p.to_string());
            }
        }
    }

    // 3b. E_ADEQ_WEAK_PRIMITIVE: extract/ZKP.extract called with Soundness instead of KnowledgeSoundness
    for decl in decls {
        match &decl.node {
            TopDecl::Simulator { name, for_proto, body, .. } => {
                let p_name = expr_head_name(&for_proto.node).unwrap_or("");
                if let Some(proto) = proto_map.get(p_name) {
                    if has_only_plain_soundness(&proto.requires) {
                        if let Some(call_span) = find_extract_in_stmts(body) {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_ADEQ_WEAK_PRIMITIVE",
                                    OvenVerdict::Underbaked,
                                    call_span,
                                    format!(
                                        "simulator '{name}' invokes extract/ZKP.extract, but protocol '{p_name}' only requires Soundness (not KnowledgeSoundness)"
                                    ),
                                )
                                .with_cause(BurnCause::CapabilityGap)
                                .with_repair("Upgrade 'requires Soundness' to 'requires ZKP.KnowledgeSoundness' (or provide an explicit extractor)."),
                            );
                        }
                    }
                }
            }
            TopDecl::Theorem { name, headers, proof, .. }
            | TopDecl::Lemma { name, headers, proof, .. } => {
                let mut reqs: Vec<String> = headers
                    .requires
                    .iter()
                    .map(|e| format_expr(&e.node))
                    .collect();
                // Also pull requires from referenced protocol if theorem doesn't restate them.
                if reqs.is_empty() {
                    if let Some(claim) = &headers.claim {
                        if let Expr::Realizes { proto, .. } = &claim.node {
                            if let Some(p) = expr_head_name(&proto.node).and_then(|n| proto_map.get(n)) {
                                reqs.extend(p.requires.iter().cloned());
                            }
                        }
                    }
                }
                if has_only_plain_soundness(&reqs) {
                    if let Some(span) = find_extract_or_ks_in_proof(proof) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_ADEQ_WEAK_PRIMITIVE",
                                OvenVerdict::Underbaked,
                                span,
                                format!(
                                    "proof of '{name}' invokes extract/ZKP.extract (or KnowledgeSoundness), but requires only Soundness"
                                ),
                            )
                            .with_cause(BurnCause::CapabilityGap)
                            .with_repair("Change 'requires ZKP.Soundness' to 'requires ZKP.KnowledgeSoundness'.")
                            .with_repair("Verify the ZKP scheme supplies an extractability interface in Gate 3."),
                        );
                    }
                }
            }
            _ => {}
        }
    }

    // 3c. E_ADEQ_QUANTUM_RO_MISMATCH: classical ROM under quantum / QPT threat
    for decl in decls {
        match &decl.node {
            TopDecl::Protocol { name, threat, oracles, .. } => {
                let q_threat = threat.as_deref().is_some_and(is_quantum_text);
                if q_threat {
                    for (oname, oexpr) in oracles {
                        if is_classical_rom_expr(&oexpr.node) {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_ADEQ_QUANTUM_RO_MISMATCH",
                                    OvenVerdict::Underbaked,
                                    oexpr.span,
                                    format!(
                                        "protocol '{name}' declares classical ROM oracle '{oname}' under a quantum/QPT threat model"
                                    ),
                                )
                                .with_cause(BurnCause::CapabilityGap)
                                .with_repair(format!(
                                    "Replace '{oname}: ROM(...)' with '{oname}: QROM(...)' and lift reductions using qrom_o2h."
                                )),
                            );
                        }
                    }
                }
            }
            TopDecl::Theorem { name, headers, .. } | TopDecl::Lemma { name, headers, .. } => {
                let q_threat = headers.threat.as_deref().is_some_and(is_quantum_text);
                if !q_threat {
                    continue;
                }
                let mut flagged = false;
                if let Some(t) = &headers.threat {
                    if has_classical_rom_text(t) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_ADEQ_QUANTUM_RO_MISMATCH",
                                OvenVerdict::Underbaked,
                                decl.span,
                                format!(
                                    "theorem '{name}' uses classical ROM under a quantum/QPT threat model"
                                ),
                            )
                            .with_cause(BurnCause::CapabilityGap)
                            .with_repair("Replace classical 'ROM' with 'QROM' in the theorem threat model and proof."),
                        );
                        flagged = true;
                    }
                }
                if !flagged {
                    for a in &headers.assuming {
                        if is_classical_rom_expr(&a.node) {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_ADEQ_QUANTUM_RO_MISMATCH",
                                    OvenVerdict::Underbaked,
                                    a.span,
                                    format!(
                                        "theorem '{name}' assumes classical ROM under a quantum/QPT threat model"
                                    ),
                                )
                                .with_cause(BurnCause::CapabilityGap)
                                .with_repair("Replace classical 'ROM' with 'QROM'."),
                            );
                            flagged = true;
                            break;
                        }
                    }
                }
                // Check referenced protocols for classical ROM oracles.
                if !flagged {
                    if let Some(claim) = &headers.claim {
                        let mut idents = BTreeSet::new();
                        collect_expr_idents(&claim.node, &mut idents);
                        for d2 in decls {
                            if let TopDecl::Protocol { name: pname, oracles, .. } = &d2.node {
                                if idents.contains(pname) {
                                    for (oname, oexpr) in oracles {
                                        if is_classical_rom_expr(&oexpr.node) {
                                            diags.push(
                                                DiagnosticEnvelope::error(
                                                    "E_ADEQ_QUANTUM_RO_MISMATCH",
                                                    OvenVerdict::Underbaked,
                                                    oexpr.span,
                                                    format!(
                                                        "theorem '{name}' claims quantum/QPT security for protocol '{pname}', which uses classical ROM oracle '{oname}'"
                                                    ),
                                                )
                                                .with_cause(BurnCause::CapabilityGap)
                                                .with_repair(format!(
                                                    "Upgrade oracle '{oname}' in protocol '{pname}' from ROM to QROM."
                                                )),
                                            );
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let _ = sim_to_proto;
}

fn record_rom_tag(
    oracle_name: &str,
    expr: &Expr,
    span: Span,
    seen: &mut BTreeMap<String, (String, Span)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if let Expr::Call { callee, args, .. } = expr {
        if matches!(callee_base_name(&callee.node), Some("ROM" | "QROM" | "RandomOracle")) {
            if let Some(arg) = args.first() {
                if let Expr::Str(tag) = &arg.value.node {
                    record_rom_tag_value(oracle_name, tag, span, seen, diags);
                }
            }
        }
    }
}

fn record_rom_tag_value(
    oracle_name: &str,
    tag: &str,
    span: Span,
    seen: &mut BTreeMap<String, (String, Span)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if let Some((prev_name, prev_span)) = seen.get(tag) {
        let mut d = DiagnosticEnvelope::error(
            "E_ADEQ_DOMAIN_SEP_COLLISION",
            OvenVerdict::Underbaked,
            span,
            format!(
                "oracle '{oracle_name}' reuses domain-separation tag \"{tag}\" already used by '{prev_name}'"
            ),
        )
        .with_cause(BurnCause::AdequacyCollapse)
        .with_repair(format!(
            "Assign a distinct domain tag to '{oracle_name}' (e.g., \"{tag}/{oracle_name}\" )."
        ));
        d.secondary_spans
            .push((*prev_span, format!("previous oracle '{prev_name}' with same tag")));
        diags.push(d);
    } else {
        seen.insert(tag.to_string(), (oracle_name.to_string(), span));
    }
}

fn is_classical_rom_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, .. } => matches!(callee_base_name(&callee.node), Some("ROM" | "RandomOracle")),
        Expr::Ident(s) => s == "ROM",
        _ => false,
    }
}

fn has_classical_rom_text(text: &str) -> bool {
    let bytes = text.as_bytes();
    let needle = b"ROM";
    if bytes.len() < 3 {
        return false;
    }
    for i in 0..=(bytes.len() - 3) {
        if &bytes[i..i + 3] == needle {
            let left_is_q = i > 0 && (bytes[i - 1] == b'Q' || bytes[i - 1] == b'q');
            let left_ok = i == 0 || (!bytes[i - 1].is_ascii_alphanumeric() && !left_is_q);
            let right_ok = i + 3 == bytes.len() || !bytes[i + 3].is_ascii_alphanumeric();
            if left_ok && right_ok {
                return true;
            }
        }
    }
    false
}

fn has_only_plain_soundness(reqs: &[String]) -> bool {
    let has_soundness = reqs
        .iter()
        .any(|r| r == "Soundness" || r.ends_with(".Soundness"));
    let has_ks = reqs.iter().any(|r| {
        let low = r.to_lowercase();
        low.contains("knowledgesoundness")
            || low.contains("extract")
            || low.ends_with(".pok")
            || low == "pok"
    });
    has_soundness && !has_ks
}

fn find_extract_in_stmts(stmts: &[Spanned<Stmt>]) -> Option<Span> {
    for s in stmts {
        if let Some(sp) = find_extract_in_stmt(&s.node, s.span) {
            return Some(sp);
        }
    }
    None
}

fn find_extract_in_stmt(stmt: &Stmt, span: Span) -> Option<Span> {
    match stmt {
        Stmt::Assign { value, .. } => find_extract_in_expr(&value.node, value.span),
        Stmt::Sample { dist, .. } => find_extract_in_expr(&dist.node, dist.span),
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => find_extract_in_expr(&e.node, e.span),
        Stmt::Return(Some(e)) => find_extract_in_expr(&e.node, e.span),
        Stmt::If { cond, then_branch, else_branch } => find_extract_in_expr(&cond.node, cond.span)
            .or_else(|| find_extract_in_stmts(then_branch))
            .or_else(|| else_branch.as_deref().and_then(find_extract_in_stmts)),
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            find_extract_in_stmts(body)
        }
        Stmt::Match { arms, .. } => arms.iter().find_map(|(_, b)| find_extract_in_stmts(b)),
        _ => {
            let _ = span;
            None
        }
    }
}

fn find_extract_in_expr(expr: &Expr, span: Span) -> Option<Span> {
    match expr {
        Expr::Call { callee, args, .. } => {
            if matches!(callee_base_name(&callee.node), Some("extract")) {
                return Some(span);
            }
            for a in args {
                if let Some(sp) = find_extract_in_expr(&a.value.node, a.value.span) {
                    return Some(sp);
                }
            }
            None
        }
        Expr::Unary { expr, .. } => find_extract_in_expr(&expr.node, expr.span),
        Expr::Binary { lhs, rhs, .. } => find_extract_in_expr(&lhs.node, lhs.span)
            .or_else(|| find_extract_in_expr(&rhs.node, rhs.span)),
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => find_extract_in_expr(&e.node, e.span),
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => find_extract_in_stmts(stmts),
        _ => None,
    }
}

fn find_extract_or_ks_in_proof(proof: &[Spanned<ProofItem>]) -> Option<Span> {
    for item in proof {
        match &item.node {
            ProofItem::Case { body, .. } => {
                if let Some(sp) = find_extract_or_ks_in_proof(body) {
                    return Some(sp);
                }
            }
            ProofItem::Game { patches, body, .. } => {
                for p in patches {
                    match &p.node {
                        GamePatch::OnHandler { body, .. } => {
                            if let Some(sp) = find_extract_in_stmts(body) {
                                return Some(sp);
                            }
                        }
                        GamePatch::Stmt(s) => {
                            if let Some(sp) = find_extract_in_stmt(s, p.span) {
                                return Some(sp);
                            }
                        }
                        GamePatch::Replace { replacement, .. } => {
                            if let Some(sp) = find_extract_in_expr(&replacement.node, replacement.span) {
                                return Some(sp);
                            }
                        }
                    }
                }
                if let Some(sp) = find_extract_in_stmts(body) {
                    return Some(sp);
                }
            }
            ProofItem::HopChain { hops, .. } => {
                for h in hops {
                    if h.strategy.kind == "reduce"
                        && h.strategy.detail.to_lowercase().contains("knowledgesoundness")
                    {
                        return Some(item.span);
                    }
                }
            }
            ProofItem::ByStrategy(strat) => {
                if strat.kind == "reduce" && strat.detail.to_lowercase().contains("knowledgesoundness") {
                    return Some(item.span);
                }
            }
            ProofItem::Stmt(s) => {
                if let Some(sp) = find_extract_in_stmt(s, item.span) {
                    return Some(sp);
                }
            }
            ProofItem::CheckBound { .. } => {}
        }
    }
    None
}
