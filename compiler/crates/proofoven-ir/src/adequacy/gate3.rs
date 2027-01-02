use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::*;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{callee_base_name, collect_expr_idents, format_expr};
use crate::threat::{parse_structured_threat, AdversaryClass, IdealizedModel, ThreatMode};
use crate::types::ProtoItem;

use super::expr_head_name;
use super::gate3_quantum::{
    check_quantum_broken_assumptions, find_qrom_query_list_in_proof,
    find_qrom_query_list_in_stmts,
};
use super::gate3_scan::{
    find_extract_in_stmts_transitive, find_extract_or_ks_in_proof, ExtractCtx,
};
use super::qualify_name;

// ---------------------------------------------------------------------------
// Gate 3: E_ADEQ_WEAK_PRIMITIVE, E_ADEQ_QUANTUM_RO_MISMATCH,
//         E_ADEQ_QROM_CLASSICAL_INSPECT, E_ADEQ_DOMAIN_SEP_COLLISION,
//         E_ADEQ_QUANTUM_BROKEN_ASSUMP
// ---------------------------------------------------------------------------

pub(super) fn gate3_primitives_and_oracles(
    scoped_decls: &[(Vec<String>, &Spanned<TopDecl>)],
    proto_map: &BTreeMap<&str, &ProtoItem>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // 3a. Domain separation collisions across ROM("...") / QROM("...") declarations
    let mut dom_tags: BTreeMap<String, (String, Span)> = BTreeMap::new();
    for (_scope, decl) in scoped_decls {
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

    // Map simulator name -> target protocol name, plus module-qualified helper functions and reductions.
    let mut sim_to_proto: BTreeMap<String, String> = BTreeMap::new();
    let mut fns: BTreeMap<String, (&[String], &[Spanned<Stmt>])> = BTreeMap::new();
    let mut reductions: BTreeMap<String, (&[String], &[Spanned<Stmt>])> = BTreeMap::new();
    for (scope, decl) in scoped_decls {
        match &decl.node {
            TopDecl::Simulator { name, for_proto, .. } => {
                if let Some(p) = expr_head_name(&for_proto.node) {
                    sim_to_proto.insert(name.clone(), p.to_string());
                }
            }
            TopDecl::Fn { name, body, .. } => {
                fns.insert(qualify_name(scope, name), (scope.as_slice(), body.as_slice()));
            }
            TopDecl::Reduction { name, body, .. } => {
                reductions.insert(qualify_name(scope, name), (scope.as_slice(), body.as_slice()));
            }
            _ => {}
        }
    }
    let ext_ctx = ExtractCtx {
        fns: &fns,
        reductions: &reductions,
    };

    // 3b. E_ADEQ_WEAK_PRIMITIVE: extract/ZKP.extract called with Soundness instead of KnowledgeSoundness
    for (scope, decl) in scoped_decls {
        match &decl.node {
            TopDecl::Simulator { name, for_proto, body, .. } => {
                let p_name = expr_head_name(&for_proto.node).unwrap_or("");
                if let Some(proto) = proto_map.get(p_name) {
                    if has_only_plain_soundness(&proto.requires) {
                        let mut visited = BTreeSet::new();
                        if let Some(call_span) =
                            find_extract_in_stmts_transitive(body, scope, &ext_ctx, &mut visited)
                        {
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
                    if let Some(span) = find_extract_or_ks_in_proof(proof, scope, &ext_ctx) {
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

    // 3c. E_ADEQ_QUANTUM_RO_MISMATCH & E_ADEQ_QUANTUM_BROKEN_ASSUMP under quantum / QPT threat
    //     (using structured threat parsing so `label "..."` never triggers false positives).
    for (_scope, decl) in scoped_decls {
        match &decl.node {
            TopDecl::Protocol {
                name,
                threat,
                oracles,
                assuming,
                ..
            } => {
                let q_threat = threat.as_deref().is_some_and(is_quantum_threat_structured);
                if q_threat {
                    check_quantum_broken_assumptions("protocol", name, assuming, diags);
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
            TopDecl::Theorem { name, headers, proof, .. }
            | TopDecl::Lemma { name, headers, proof, .. } => {
                let q_threat = headers
                    .threat
                    .as_deref()
                    .is_some_and(is_quantum_threat_structured);
                if !q_threat {
                    continue;
                }
                let kind = if matches!(decl.node, TopDecl::Lemma { .. }) {
                    "lemma"
                } else {
                    "theorem"
                };
                check_quantum_broken_assumptions(kind, name, &headers.assuming, diags);
                let mut flagged = false;
                if let Some(t) = &headers.threat {
                    if has_classical_rom_structured(t) {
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
                        for (_, d2) in scoped_decls {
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

                // 3d. E_ADEQ_QROM_CLASSICAL_INSPECT: classical `RO.query_list` inside QROM.
                let qrom_oracles = headers
                    .threat
                    .as_deref()
                    .map(extract_qrom_oracle_names)
                    .unwrap_or_default();
                if !qrom_oracles.is_empty() {
                    if let Some((access, sp)) = find_qrom_query_list_in_proof(proof, &qrom_oracles)
                    {
                        emit_qrom_inspect(name, &access, sp, diags);
                    }
                }
            }
            _ => {}
        }
    }

    // Also flag `RO.query_list` inside simulators targeting protocols that declare QROM.
    for (_, decl) in scoped_decls {
        if let TopDecl::Simulator {
            name,
            for_proto,
            body,
            ..
        } = &decl.node
        {
            let p_name = expr_head_name(&for_proto.node).unwrap_or("");
            let qrom_oracles: BTreeSet<String> = scoped_decls
                .iter()
                .filter_map(|(_, d)| match &d.node {
                    TopDecl::Protocol {
                        name: pn,
                        threat,
                        oracles,
                        ..
                    } if pn == p_name => {
                        let mut set = threat
                            .as_deref()
                            .map(extract_qrom_oracle_names)
                            .unwrap_or_default();
                        for (oname, oexpr) in oracles {
                            if matches!(
                                &oexpr.node,
                                Expr::Call { callee, .. }
                                    if matches!(callee_base_name(&callee.node), Some("QROM"))
                            ) {
                                set.insert(oname.clone());
                            }
                        }
                        Some(set)
                    }
                    _ => None,
                })
                .flatten()
                .collect();
            if !qrom_oracles.is_empty() {
                if let Some((access, sp)) = find_qrom_query_list_in_stmts(body, &qrom_oracles) {
                    emit_qrom_inspect(name, &access, sp, diags);
                }
            }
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

fn strip_quoted_strings(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    let mut in_quote = false;
    while let Some(c) = chars.next() {
        if in_quote {
            if c == '\\' {
                let _ = chars.next();
            } else if c == '"' {
                in_quote = false;
                out.push(' ');
            }
        } else if c == '"' {
            in_quote = true;
            out.push(' ');
        } else {
            out.push(c);
        }
    }
    out
}

fn is_quantum_threat_structured(text: &str) -> bool {
    if let Ok(parsed) = parse_structured_threat(text) {
        return parsed.adversary_class == Some(AdversaryClass::Qpt)
            || parsed.corruption_modes.contains(&ThreatMode::Quantum)
            || parsed
                .models
                .iter()
                .any(|(m, _)| *m == IdealizedModel::Qrom);
    }
    let stripped = strip_quoted_strings(text).to_ascii_lowercase();
    stripped.contains("post-quantum")
        || stripped
            .split(|c: char| !c.is_ascii_alphanumeric())
            .any(|tok| matches!(tok, "quantum" | "qpt" | "qrom" | "pq"))
}

fn has_classical_rom_structured(text: &str) -> bool {
    if let Ok(parsed) = parse_structured_threat(text) {
        return parsed
            .models
            .iter()
            .any(|(m, _)| *m == IdealizedModel::Rom);
    }
    let stripped = strip_quoted_strings(text);
    let bytes = stripped.as_bytes();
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

fn extract_qrom_oracle_names(text: &str) -> BTreeSet<String> {
    let Ok(parsed) = parse_structured_threat(text) else {
        return BTreeSet::new();
    };
    parsed
        .models
        .into_iter()
        .filter_map(|(m, arg)| (m == IdealizedModel::Qrom).then_some(arg))
        .collect()
}

fn emit_qrom_inspect(
    owner: &str,
    access: &str,
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    diags.push(
        DiagnosticEnvelope::error(
            "E_ADEQ_QROM_CLASSICAL_INSPECT",
            OvenVerdict::Underbaked,
            span,
            format!(
                "'{owner}' performs classical query-list inspection '{access}' inside a QROM threat model"
            ),
        )
        .with_cause(BurnCause::CapabilityGap)
        .with_repair("Replace classical query-list inspection with compressed-oracle or O2H reprogramming."),
    );
}

fn has_only_plain_soundness(reqs: &[String]) -> bool {
    let has_soundness = reqs.iter().any(|r| {
        let low = r.trim().to_ascii_lowercase();
        low == "soundness" || low.ends_with(".soundness")
    });
    let has_ks = reqs.iter().any(|r| {
        let low = r.trim().to_ascii_lowercase();
        low.contains("knowledgesoundness")
            || low.contains("extract")
            || low.ends_with(".pok")
            || low == "pok"
    });
    has_soundness && !has_ks
}
