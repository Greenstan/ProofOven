use proofoven_syntax::*;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{
    callee_base_name, collect_all_top_decls, collect_expr_idents, collect_stmts_idents,
    collect_used_parties, extract_cohorts, format_expr, is_quantum_text, lower_protocol_irs,
    parse_corruption_threshold, root_ident,
};
use crate::threat::{parse_structured_threat, ThreatThreshold};
use crate::types::{CorruptionMode, ProtoItem, TypedIr};

/// Run Model Adequacy Gates 1–5 on `TypedIr`.
pub fn check_adequacy(ir: &TypedIr) -> Vec<DiagnosticEnvelope> {
    let mut diags = Vec::new();
    let all_decls = collect_all_top_decls(&ir.ast.items);

    let proto_map: BTreeMap<&str, &ProtoItem> = ir
        .proto_items
        .iter()
        .map(|p| (p.name.as_str(), p))
        .collect();

    // Collect protocol body digests for Gate 2.
    let mut proto_digests: BTreeMap<String, Vec<(Span, String, Option<String>)>> = BTreeMap::new();
    for decl in &all_decls {
        if let TopDecl::Protocol { name, realizes, body, .. } = &decl.node {
            let digest = canonical_proto_body_digest(body);
            let real_name = realizes.as_ref().and_then(|e| expr_head_name(&e.node).map(str::to_string));
            proto_digests
                .entry(name.clone())
                .or_default()
                .push((decl.span, digest, real_name));
        }
    }

    // Collect lemma/theorem/reduction assumption lists so `using <name>` marks assumptions consumed.
    let mut lemma_assumps: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for decl in &all_decls {
        match &decl.node {
            TopDecl::Lemma { name, headers, .. } | TopDecl::Theorem { name, headers, .. } => {
                let mut list = Vec::new();
                for a in &headers.assuming {
                    collect_assumption_atoms(&a.node, &mut list);
                }
                lemma_assumps.insert(name.clone(), list);
            }
            TopDecl::Reduction { name, assumption, .. } => {
                let mut list = Vec::new();
                if let Some(a) = assumption {
                    collect_assumption_atoms(&a.node, &mut list);
                }
                lemma_assumps.insert(name.clone(), list);
            }
            _ => {}
        }
    }

    // Collect imported symbol names (so external references aren't falsely flagged in Gate 2).
    let mut imported_names: BTreeSet<String> = BTreeSet::new();
    for decl in &all_decls {
        if let TopDecl::Import(items) = &decl.node {
            for it in items {
                if let Some(alias) = &it.alias {
                    imported_names.insert(alias.clone());
                } else if !it.group.is_empty() {
                    for g in &it.group {
                        imported_names.insert(g.clone());
                    }
                } else if let Some(last) = it.path.last() {
                    imported_names.insert(last.clone());
                }
            }
        }
    }

    // Gate 1: Stateful collapse check
    gate1_stateful_collapse(&all_decls, &proto_map, &mut diags);

    // Gate 2: Protocol identity mismatch check
    gate2_protocol_identity(&all_decls, &proto_digests, &imported_names, &mut diags);

    // Gate 3: Weak primitive, quantum/classical RO mismatch, domain-separation collision
    gate3_primitives_and_oracles(&all_decls, &proto_map, &mut diags);

    // Gate 4: Simulator isolation & assumption cone hygiene
    gate4_isolation_and_assumptions(&all_decls, &proto_map, &lemma_assumps, &mut diags);

    // Gate 5: Vacuous protocol check
    gate5_vacuous_protocols(&all_decls, &mut diags);

    // Gate 6: Mobile corruption & proactive on_heal refresh adequacy
    gate6_mobile_corruption(ir, &mut diags);

    // Gate 7: Explicit party declarations, inheritance & t-of-n threshold validation
    gate7_party_declarations(ir, &all_decls, &mut diags);

    // PRO-05: Protocol & theorem `realizes` targets must refer to a declared `functionality`
    check_realizes_targets(&all_decls, &imported_names, &mut diags);

    diags
}

// ---------------------------------------------------------------------------
// Gate 1: E_ADEQ_STATEFUL_COLLAPSE
// ---------------------------------------------------------------------------

fn gate1_stateful_collapse(
    decls: &[&Spanned<TopDecl>],
    proto_map: &BTreeMap<&str, &ProtoItem>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for decl in decls {
        let (name, headers, proof) = match &decl.node {
            TopDecl::Theorem { name, headers, proof, .. }
            | TopDecl::Lemma { name, headers, proof, .. } => (name, headers, proof),
            _ => continue,
        };

        let Some(claim) = &headers.claim else {
            continue;
        };

        // Reactive UC-style `realizes` / indifferentiability `indiff` claims are NOT a single-round stateless collapse.
        if matches!(claim.node, Expr::Realizes { .. } | Expr::Indiff { .. }) {
            continue;
        }
        let has_reactive_case = proof_has_reactive_simulator(proof);
        if has_reactive_case {
            continue;
        }

        let mut claim_idents = BTreeSet::new();
        collect_expr_idents(&claim.node, &mut claim_idents);

        for ident in claim_idents {
            if let Some(proto) = proto_map.get(ident.as_str()) {
                if proto.stateful {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ADEQ_STATEFUL_COLLAPSE",
                            OvenVerdict::Underbaked,
                            claim.span,
                            format!(
                                "theorem '{name}' claims a single-round stateless game on stateful multi-round protocol '{}' (rounds: {})",
                                proto.name, proto.rounds_expr
                            ),
                        )
                        .with_cause(BurnCause::AdequacyCollapse)
                        .with_repair(format!(
                            "Model '{}' as a reactive 'realizes <Functionality>' claim with a stateful simulator.",
                            proto.name
                        )),
                    );
                    break;
                }
            }
        }
    }
}

fn proof_has_reactive_simulator(proof: &[Spanned<ProofItem>]) -> bool {
    proof.iter().any(|item| match &item.node {
        ProofItem::Case { using: Some(_), .. } => true,
        ProofItem::Case { body, .. } => proof_has_reactive_simulator(body),
        ProofItem::ByStrategy(s) if s.kind == "sim_synth" => true,
        _ => false,
    })
}

// ---------------------------------------------------------------------------
// Gate 2: E_ADEQ_PROTOCOL_IDENTITY_MISMATCH
// ---------------------------------------------------------------------------

fn gate2_protocol_identity(
    decls: &[&Spanned<TopDecl>],
    proto_digests: &BTreeMap<String, Vec<(Span, String, Option<String>)>>,
    imported_names: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // 2a. Duplicate protocol definitions with mismatched body digests
    for (name, entries) in proto_digests {
        if entries.len() > 1 {
            let (first_span, first_digest, _) = &entries[0];
            for (span, digest, _) in &entries[1..] {
                if digest != first_digest {
                    let mut d = DiagnosticEnvelope::error(
                        "E_ADEQ_PROTOCOL_IDENTITY_MISMATCH",
                        OvenVerdict::Underbaked,
                        *span,
                        format!(
                            "protocol '{name}' has conflicting definitions (digest {} != {})",
                            &first_digest[..8.min(first_digest.len())],
                            &digest[..8.min(digest.len())]
                        ),
                    )
                    .with_cause(BurnCause::AdequacyCollapse)
                    .with_repair("Remove the duplicate/toy protocol copy so theorems and scenarios target the exact canonical definition.");
                    d.secondary_spans.push((*first_span, "first protocol definition".to_string()));
                    diags.push(d);
                }
            }
        }
    }

    // Also collect other known runnable targets (schemes, functionalities, fns) for scenarios.
    let mut known_targets: BTreeSet<&str> = proto_digests.keys().map(String::as_str).collect();
    for decl in decls {
        match &decl.node {
            TopDecl::Functionality { name, .. }
            | TopDecl::Scheme { name, .. }
            | TopDecl::Fn { name, .. } => {
                known_targets.insert(name.as_str());
            }
            _ => {}
        }
    }

    if proto_digests.is_empty() {
        return;
    }

    // Map functionality -> list of (proto_name, digest, span).
    let mut by_func: BTreeMap<String, Vec<(String, String, Span)>> = BTreeMap::new();
    for (name, entries) in proto_digests {
        if let Some((span, digest, Some(func))) = entries.first() {
            by_func
                .entry(func.clone())
                .or_default()
                .push((name.clone(), digest.clone(), *span));
        }
    }

    // 2b. Check theorem `claim: P realizes F` target identity
    for decl in decls {
        match &decl.node {
            TopDecl::Theorem { name, headers, .. } | TopDecl::Lemma { name, headers, .. } => {
                if let Some(claim) = &headers.claim {
                    if let Expr::Realizes { proto, func } = &claim.node {
                        let p_name = expr_head_name(&proto.node).unwrap_or("");
                        let f_name = expr_head_name(&func.node).unwrap_or("");
                        if !p_name.is_empty()
                            && !proto_digests.contains_key(p_name)
                            && !imported_names.contains(p_name)
                        {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_ADEQ_PROTOCOL_IDENTITY_MISMATCH",
                                    OvenVerdict::Underbaked,
                                    proto.span,
                                    format!(
                                        "theorem '{name}' targets protocol '{p_name}' which does not match any declared protocol definition"
                                    ),
                                )
                                .with_cause(BurnCause::AdequacyCollapse)
                                .with_repair("Point the theorem claim at the canonical protocol definition (avoid hand-copied toy variants)."),
                            );
                        } else if let Some(protos_for_f) = by_func.get(f_name) {
                            if protos_for_f.len() > 1 {
                                let (other_name, other_digest, other_span) = protos_for_f
                                    .iter()
                                    .find(|(n, _, _)| n != p_name)
                                    .unwrap_or(&protos_for_f[0]);
                                let cur_digest = proto_digests
                                    .get(p_name)
                                    .and_then(|v| v.first())
                                    .map(|(_, d, _)| d.as_str())
                                    .unwrap_or("");
                                if cur_digest != other_digest {
                                    let mut d = DiagnosticEnvelope::error(
                                        "E_ADEQ_PROTOCOL_IDENTITY_MISMATCH",
                                        OvenVerdict::Underbaked,
                                        proto.span,
                                        format!(
                                            "theorem '{name}' targets '{p_name}' (digest {}) while '{other_name}' also realizes '{f_name}' (digest {})",
                                            &cur_digest[..8.min(cur_digest.len())],
                                            &other_digest[..8.min(other_digest.len())]
                                        ),
                                    )
                                    .with_cause(BurnCause::AdequacyCollapse)
                                    .with_repair("Ensure theorems and scenarios reference the exact same canonical protocol digest.");
                                    d.secondary_spans.push((*other_span, format!("divergent protocol '{other_name}'")));
                                    diags.push(d);
                                }
                            }
                        }
                    }
                }
            }
            TopDecl::Scenario { name, target, .. } => {
                if let Some(t_name) = expr_head_name(&target.node) {
                    if !known_targets.contains(t_name) && !imported_names.contains(t_name) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_ADEQ_PROTOCOL_IDENTITY_MISMATCH",
                                OvenVerdict::Underbaked,
                                target.span,
                                format!(
                                    "scenario '{name}' targets '{t_name}', which does not match any declared protocol, functionality, scheme, or function"
                                ),
                            )
                            .with_cause(BurnCause::AdequacyCollapse)
                            .with_repair("Update the scenario target to reference the canonical protocol name."),
                        );
                    }
                }
            }
            TopDecl::Simulator { name, for_proto, .. } => {
                if let Some(p_name) = expr_head_name(&for_proto.node) {
                    if !proto_digests.contains_key(p_name) && !imported_names.contains(p_name) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_ADEQ_PROTOCOL_IDENTITY_MISMATCH",
                                OvenVerdict::Underbaked,
                                for_proto.span,
                                format!(
                                    "simulator '{name}' targets '{p_name}', which does not match any declared protocol definition"
                                ),
                            )
                            .with_cause(BurnCause::AdequacyCollapse)
                            .with_repair("Align the simulator's 'for' protocol name with the declared protocol."),
                        );
                    }
                }
            }
            _ => {}
        }
    }
}

fn canonical_proto_body_digest(body: &[Spanned<ProtoStmt>]) -> String {
    let mut val = serde_json::to_value(body).unwrap_or(Value::Null);
    strip_spans_json(&mut val);
    let bytes = serde_json::to_vec(&val).unwrap_or_default();
    blake3::hash(&bytes).to_hex().to_string()
}

fn strip_spans_json(val: &mut Value) {
    match val {
        Value::Object(map) => {
            map.remove("span");
            for v in map.values_mut() {
                strip_spans_json(v);
            }
        }
        Value::Array(arr) => {
            for v in arr.iter_mut() {
                strip_spans_json(v);
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// Gate 3: E_ADEQ_WEAK_PRIMITIVE, E_ADEQ_QUANTUM_RO_MISMATCH, E_ADEQ_DOMAIN_SEP_COLLISION
// ---------------------------------------------------------------------------

fn gate3_primitives_and_oracles(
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
                record_rom_tag(name, &ideal.node, ideal.span, &mut dom_tags, diags);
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
                            "Assign a distinct domain tag to '{oracle_name}' (e.g., \"{tag}/{oracle_name}\")."
                        ));
                        d.secondary_spans.push((*prev_span, format!("previous oracle '{prev_name}' with same tag")));
                        diags.push(d);
                    } else {
                        seen.insert(tag.clone(), (oracle_name.to_string(), span));
                    }
                }
            }
        }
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

// ---------------------------------------------------------------------------
// Gate 4: E_ADEQ_SIM_ISOLATION_VIOLATION, E_ADEQ_UNDECLARED_ASSUMPTION, W_UNUSED_ASSUMPTION
// ---------------------------------------------------------------------------

fn gate4_isolation_and_assumptions(
    decls: &[&Spanned<TopDecl>],
    _proto_map: &BTreeMap<&str, &ProtoItem>,
    lemma_assumps: &BTreeMap<String, Vec<String>>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // 4a. Simulator isolation violation
    for decl in decls {
        if let TopDecl::Simulator { name, body, .. } = &decl.node {
            check_sim_isolation_stmts(name, body, diags);
        }
    }

    // 4b. Undeclared & unused assumptions on theorems and lemmas
    for decl in decls {
        let (name, headers, proof) = match &decl.node {
            TopDecl::Theorem { name, headers, proof, .. }
            | TopDecl::Lemma { name, headers, proof, .. } => (name, headers, proof),
            _ => continue,
        };

        let mut declared_assumps: Vec<(String, Span)> = Vec::new();
        for a in &headers.assuming {
            let mut atoms = Vec::new();
            collect_assumption_atoms(&a.node, &mut atoms);
            for atom in atoms {
                declared_assumps.push((atom, a.span));
            }
        }

        let mut declared_reqs: Vec<String> = Vec::new();
        for r in &headers.requires {
            collect_assumption_atoms(&r.node, &mut declared_reqs);
        }

        let mut reduced: Vec<(String, Span)> = Vec::new();
        let mut consumed_texts: BTreeSet<String> = BTreeSet::new();
        collect_proof_assump_usage(proof, lemma_assumps, &mut reduced, &mut consumed_texts);

        for (used, span) in &reduced {
            let in_assump = declared_assumps.iter().any(|(d, _)| assump_matches(d, used));
            let in_req = declared_reqs.iter().any(|d| assump_matches(d, used));
            if !in_assump && !in_req {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ADEQ_UNDECLARED_ASSUMPTION",
                        OvenVerdict::Underbaked,
                        *span,
                        format!(
                            "proof of '{name}' reduces to assumption '{used}', which is not declared in its 'assuming' header"
                        ),
                    )
                    .with_cause(BurnCause::AdequacyCollapse)
                    .with_repair(format!("Add '{used}' to the 'assuming' header of '{name}'.")),
                );
            }
        }

        if !proof.is_empty() {
            for (decl_a, span) in &declared_assumps {
                let used = reduced.iter().any(|(u, _)| assump_matches(decl_a, u))
                    || consumed_texts.iter().any(|c| assump_matches(decl_a, c));
                if !used {
                    diags.push(
                        DiagnosticEnvelope::warning(
                            "W_UNUSED_ASSUMPTION",
                            *span,
                            format!(
                                "assumption '{decl_a}' declared on '{name}' is never consumed by any reduction hop or lemma"
                            ),
                        )
                        .with_repair(format!("Remove '{decl_a}' from 'assuming' or cite it in a reduction hop.")),
                    );
                }
            }
        }
    }
}

fn check_sim_isolation_stmts(
    sim_name: &str,
    stmts: &[Spanned<Stmt>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { value, .. } => check_sim_isolation_expr(sim_name, &value.node, value.span, diags),
            Stmt::Sample { dist, .. } => check_sim_isolation_expr(sim_name, &dist.node, dist.span, diags),
            Stmt::Recv { source, .. } => check_sim_isolation_expr(sim_name, &source.node, source.span, diags),
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                check_sim_isolation_expr(sim_name, &cond.node, cond.span, diags);
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                check_sim_isolation_expr(sim_name, &e.node, e.span, diags);
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                check_sim_isolation_expr(sim_name, &msg.node, msg.span, diags);
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                check_sim_isolation_expr(sim_name, &e.node, e.span, diags);
            }
            Stmt::For { iter, body, .. } => {
                check_sim_isolation_expr(sim_name, &iter.node, iter.span, diags);
                check_sim_isolation_stmts(sim_name, body, diags);
            }
            Stmt::While { cond, body, .. } => {
                check_sim_isolation_expr(sim_name, &cond.node, cond.span, diags);
                check_sim_isolation_stmts(sim_name, body, diags);
            }
            Stmt::Loop { body } => check_sim_isolation_stmts(sim_name, body, diags),
            Stmt::If { cond, then_branch, else_branch } => {
                check_sim_isolation_expr(sim_name, &cond.node, cond.span, diags);
                check_sim_isolation_stmts(sim_name, then_branch, diags);
                if let Some(eb) = else_branch {
                    check_sim_isolation_stmts(sim_name, eb, diags);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                check_sim_isolation_expr(sim_name, &scrutinee.node, scrutinee.span, diags);
                for (_, body) in arms {
                    check_sim_isolation_stmts(sim_name, body, diags);
                }
            }
            _ => {}
        }
    }
}

fn check_sim_isolation_expr(
    sim_name: &str,
    expr: &Expr,
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Field { base, field } => {
            if root_ident(&base.node) == Some("honest")
                && matches!(
                    field.as_str(),
                    "sk" | "input" | "inputs" | "secret" | "randomness" | "coins" | "witness" | "priv"
                )
            {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ADEQ_SIM_ISOLATION_VIOLATION",
                        OvenVerdict::Underbaked,
                        span,
                        format!(
                            "simulator '{sim_name}' directly accesses honest party private value 'honest.{field}'"
                        ),
                    )
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair("Restrict the simulator to public messages, ideal-functionality leakage, and extracted adversary inputs."),
                );
            } else {
                check_sim_isolation_expr(sim_name, &base.node, base.span, diags);
            }
        }
        Expr::Call { callee, args, .. } => {
            check_sim_isolation_expr(sim_name, &callee.node, callee.span, diags);
            for a in args {
                check_sim_isolation_expr(sim_name, &a.value.node, a.value.span, diags);
            }
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) | Expr::Prob(expr) => {
            check_sim_isolation_expr(sim_name, &expr.node, expr.span, diags);
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_sim_isolation_expr(sim_name, &lhs.node, lhs.span, diags);
            check_sim_isolation_expr(sim_name, &rhs.node, rhs.span, diags);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_sim_isolation_expr(sim_name, &x.node, x.span, diags);
            }
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
            check_sim_isolation_expr(sim_name, &e.node, e.span, diags);
        }
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => {
            check_sim_isolation_stmts(sim_name, stmts, diags);
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            check_sim_isolation_expr(sim_name, &cond.node, cond.span, diags);
            check_sim_isolation_expr(sim_name, &then_expr.node, then_expr.span, diags);
            check_sim_isolation_expr(sim_name, &else_expr.node, else_expr.span, diags);
        }
        _ => {}
    }
}

fn collect_assumption_atoms(expr: &Expr, out: &mut Vec<String>) {
    match expr {
        Expr::Binary { op: BinOp::BitOr, lhs, rhs } => {
            collect_assumption_atoms(&lhs.node, out);
            collect_assumption_atoms(&rhs.node, out);
        }
        _ => out.push(format_expr(expr)),
    }
}

fn assump_matches(declared: &str, used: &str) -> bool {
    if declared == used {
        return true;
    }
    let d_head = assump_head(declared);
    let u_head = assump_head(used);
    if d_head == u_head {
        return true;
    }
    let d_tail = d_head.rsplit('.').next().unwrap_or(d_head);
    let u_tail = u_head.rsplit('.').next().unwrap_or(u_head);
    d_tail == u_tail
}

fn assump_head(s: &str) -> &str {
    s.split('(').next().unwrap_or(s).trim()
}

fn collect_proof_assump_usage(
    proof: &[Spanned<ProofItem>],
    lemma_assumps: &BTreeMap<String, Vec<String>>,
    reduced: &mut Vec<(String, Span)>,
    consumed: &mut BTreeSet<String>,
) {
    for item in proof {
        match &item.node {
            ProofItem::Case { body, .. } => {
                collect_proof_assump_usage(body, lemma_assumps, reduced, consumed);
            }
            ProofItem::HopChain { hops, .. } => {
                for h in hops {
                    record_strategy_usage(&h.strategy, item.span, lemma_assumps, reduced, consumed);
                    if let Some(loss) = &h.loss {
                        collect_expr_idents(&loss.node, consumed);
                    }
                }
            }
            ProofItem::ByStrategy(strat) => {
                record_strategy_usage(strat, item.span, lemma_assumps, reduced, consumed);
            }
            ProofItem::Game { .. } | ProofItem::CheckBound { .. } | ProofItem::Stmt(_) => {}
        }
    }
}

fn record_strategy_usage(
    strat: &HopStrategy,
    span: Span,
    lemma_assumps: &BTreeMap<String, Vec<String>>,
    reduced: &mut Vec<(String, Span)>,
    consumed: &mut BTreeSet<String>,
) {
    if strat.kind == "reduce" {
        let name = if !strat.detail.is_empty() {
            strat.detail.clone()
        } else if let Some(first) = strat.args.first() {
            format_expr(&first.node)
        } else {
            String::new()
        };
        if !name.is_empty() {
            consumed.insert(name.clone());
            reduced.push((name, span));
        }
    }
    // If strategy invokes a lemma (e.g., `using single_round_ddh_rerand`), pull its assumptions.
    if !strat.detail.is_empty() {
        if let Some(assumps) = lemma_assumps.get(strat.detail.trim()) {
            for a in assumps {
                consumed.insert(a.clone());
            }
        }
    }
    for a in &strat.args {
        let mut idents = BTreeSet::new();
        collect_expr_idents(&a.node, &mut idents);
        for id in idents {
            if let Some(assumps) = lemma_assumps.get(&id) {
                for la in assumps {
                    consumed.insert(la.clone());
                }
            }
            consumed.insert(id);
        }
    }
}

// ---------------------------------------------------------------------------
// Gate 5: E_ADEQ_VACUOUS_PROTOCOL
// ---------------------------------------------------------------------------

#[derive(Default, Clone, Copy)]
struct FlowStatus {
    always_aborts: bool,
    produced_output: bool,
    abort_span: Option<Span>,
}

fn gate5_vacuous_protocols(decls: &[&Spanned<TopDecl>], diags: &mut Vec<DiagnosticEnvelope>) {
    for decl in decls {
        if let TopDecl::Protocol { name, body, .. } = &decl.node {
            let flow = analyze_proto_flow(body);
            if flow.always_aborts && !flow.produced_output {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ADEQ_VACUOUS_PROTOCOL",
                        OvenVerdict::Underbaked,
                        flow.abort_span.unwrap_or(decl.span),
                        format!(
                            "protocol '{name}' unconditionally aborts before producing any output or deliver (vacuous completeness failure)"
                        ),
                    )
                    .with_cause(BurnCause::AdequacyCollapse)
                    .with_repair("Ensure an honest execution path reaches 'output' or 'deliver' without unconditionally aborting."),
                );
            }
        }
    }
}

fn analyze_proto_flow(stmts: &[Spanned<ProtoStmt>]) -> FlowStatus {
    let mut status = FlowStatus::default();
    let mut handler_count = 0usize;
    let mut aborting_handlers = 0usize;
    let mut handler_abort_span = None;

    for item in stmts {
        if status.always_aborts {
            break;
        }
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                let sub = analyze_proto_flow(body);
                if sub.produced_output {
                    status.produced_output = true;
                }
                if sub.always_aborts && !status.produced_output {
                    status.always_aborts = true;
                    status.abort_span = sub.abort_span.or(Some(item.span));
                }
            }
            ProtoStmt::PartyBlock { body, .. } => {
                let sub = analyze_stmt_flow(body);
                if sub.produced_output {
                    status.produced_output = true;
                }
                if sub.always_aborts && !status.produced_output {
                    status.always_aborts = true;
                    status.abort_span = sub.abort_span.or(Some(item.span));
                }
            }
            ProtoStmt::OnHandler { trigger, body, .. } => {
                if trigger == "cohort" {
                    continue;
                }
                handler_count += 1;
                let sub = analyze_stmt_flow(body);
                if sub.produced_output {
                    status.produced_output = true;
                }
                if sub.always_aborts && !sub.produced_output {
                    aborting_handlers += 1;
                    handler_abort_span = handler_abort_span.or(sub.abort_span);
                }
            }
            ProtoStmt::Stmt(s) => {
                let sub = analyze_single_stmt_flow(s, item.span);
                if sub.produced_output {
                    status.produced_output = true;
                }
                if sub.always_aborts && !status.produced_output {
                    status.always_aborts = true;
                    status.abort_span = sub.abort_span.or(Some(item.span));
                }
            }
            ProtoStmt::State(_) | ProtoStmt::SendArrow { .. } => {}
        }
    }

    if !status.always_aborts
        && !status.produced_output
        && handler_count > 0
        && aborting_handlers == handler_count
    {
        status.always_aborts = true;
        status.abort_span = handler_abort_span;
    }

    status
}

fn analyze_stmt_flow(stmts: &[Spanned<Stmt>]) -> FlowStatus {
    let mut status = FlowStatus::default();
    for s in stmts {
        if status.always_aborts {
            break;
        }
        let sub = analyze_single_stmt_flow(&s.node, s.span);
        if sub.produced_output {
            status.produced_output = true;
        }
        if sub.always_aborts && !status.produced_output {
            status.always_aborts = true;
            status.abort_span = sub.abort_span.or(Some(s.span));
        }
    }
    status
}

fn analyze_single_stmt_flow(stmt: &Stmt, span: Span) -> FlowStatus {
    match stmt {
        Stmt::Output(_) | Stmt::Deliver { .. } => FlowStatus {
            always_aborts: false,
            produced_output: true,
            abort_span: None,
        },
        Stmt::Abort(_) => FlowStatus {
            always_aborts: true,
            produced_output: false,
            abort_span: Some(span),
        },
        Stmt::Verify { cond: Spanned { node: Expr::Bool(false), .. }, .. } => FlowStatus {
            always_aborts: true,
            produced_output: false,
            abort_span: Some(span),
        },
        Stmt::If { then_branch, else_branch: Some(eb), .. } => {
            let t = analyze_stmt_flow(then_branch);
            let e = analyze_stmt_flow(eb);
            FlowStatus {
                always_aborts: t.always_aborts && e.always_aborts,
                produced_output: t.produced_output || e.produced_output,
                abort_span: t.abort_span.or(e.abort_span),
            }
        }
        Stmt::If { then_branch, else_branch: None, .. } => {
            let t = analyze_stmt_flow(then_branch);
            FlowStatus {
                always_aborts: false,
                produced_output: t.produced_output,
                abort_span: None,
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            analyze_stmt_flow(body)
        }
        Stmt::Match { arms, .. } => {
            if arms.is_empty() {
                return FlowStatus::default();
            }
            let flows: Vec<FlowStatus> = arms.iter().map(|(_, b)| analyze_stmt_flow(b)).collect();
            FlowStatus {
                always_aborts: flows.iter().all(|f| f.always_aborts),
                produced_output: flows.iter().any(|f| f.produced_output),
                abort_span: flows.iter().find_map(|f| f.abort_span),
            }
        }
        _ => FlowStatus::default(),
    }
}

fn expr_head_name(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Ident(s) => Some(s.as_str()),
        Expr::Call { callee, .. } => callee_base_name(&callee.node),
        Expr::Field { field, .. } => Some(field.as_str()),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Gate 6: E_ADEQ_MOBILE_MISSING_ON_HEAL, W_MOBILE_ON_HEAL_NO_REFRESH
// ---------------------------------------------------------------------------

fn gate6_mobile_corruption(ir: &TypedIr, diags: &mut Vec<DiagnosticEnvelope>) {
    for proto in lower_protocol_irs(&ir.ast) {
        let is_mobile = matches!(proto.corruption_mode, Some(CorruptionMode::Mobile { .. }));
        if is_mobile && proto.on_heal_hooks.is_empty() {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_ADEQ_MOBILE_MISSING_ON_HEAL",
                    OvenVerdict::Underbaked,
                    proto.span,
                    format!(
                        "protocol '{}' declares a Mobile corruption threat model without an 'on_heal(...):' epoch-refresh / proactive key-resharing hook",
                        proto.name
                    ),
                )
                .with_cause(BurnCause::AdequacyCollapse)
                .with_repair(
                    "Add an 'on_heal(party):' hook that samples fresh randomness and refreshes or reshares secret state (e.g., 'sk[party] <-$ Z_q').",
                ),
            );
        }

        for hook in &proto.on_heal_hooks {
            if !hook.refreshes_state {
                diags.push(
                    DiagnosticEnvelope::warning(
                        "W_MOBILE_ON_HEAL_NO_REFRESH",
                        hook.span,
                        format!(
                            "on_heal hook in protocol '{}' does not sample fresh randomness ('<-$') or perform a state update/resharing",
                            proto.name
                        ),
                    )
                    .with_repair(
                        "Refresh secret material inside 'on_heal' using fresh randomness ('<-$') or key resharing so a previously corrupted party cannot retain stale state.",
                    ),
                );
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Gate 7: Party Declarations, Inheritance & t-of-n Validation
//   - E_ADEQ_MISSING_PARTIES
//   - E_ADEQ_UNKNOWN_PARTY
//   - E_ADEQ_PARTY_MISMATCH
//   - W_ADEQ_MISSING_PARTIES
//   - E_ADEQ_THREAT_PARTY_COUNT
// ---------------------------------------------------------------------------

fn body_has_cohorts(stmts: &[Spanned<ProtoStmt>]) -> bool {
    stmts.iter().any(|s| match &s.node {
        ProtoStmt::OnHandler { trigger, .. } => trigger == "cohort",
        ProtoStmt::ManualRound { body, .. }
        | ProtoStmt::LoopRound { body, .. }
        | ProtoStmt::Phase { body, .. } => body_has_cohorts(body),
        _ => false,
    })
}

fn collect_checked_party_uses(
    body: &[Spanned<ProtoStmt>],
    allowed: &BTreeSet<String>,
) -> Vec<(String, Span)> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let all_allowed_upper = !allowed.is_empty()
        && allowed
            .iter()
            .all(|p| p.bytes().next().is_some_and(|b| b.is_ascii_uppercase()));
    collect_checked_party_uses_proto(body, allowed, all_allowed_upper, &mut seen, &mut out);
    out
}

fn push_checked_party(
    name: &str,
    span: Span,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    if !name.is_empty() && seen.insert(name.to_string()) {
        out.push((name.to_string(), span));
    }
}

fn is_formal_handler_param(
    ident: &str,
    trigger: &str,
    guard: Option<&Spanned<Expr>>,
    body: &[Spanned<Stmt>],
    allowed: &BTreeSet<String>,
    all_allowed_upper: bool,
) -> bool {
    if allowed.contains(ident) {
        return false;
    }
    let starts_lower = ident
        .bytes()
        .next()
        .is_some_and(|b| b.is_ascii_lowercase());
    if !starts_lower {
        return false;
    }
    let mut body_idents = BTreeSet::new();
    if let Some(g) = guard {
        collect_expr_idents(&g.node, &mut body_idents);
    }
    collect_stmts_idents(body, &mut body_idents);
    let used_in_body = body_idents.contains(ident);

    if trigger == "heal" {
        // `on_heal(member):` / `on_heal(v):` binds a formal party variable when lowercase.
        all_allowed_upper || used_in_body
    } else if trigger == "corrupt" {
        // `on corrupt(p): ... p ...` is only treated as a formal binding when actually bound and
        // used as a variable while all declared party labels are uppercase.
        all_allowed_upper && used_in_body
    } else {
        false
    }
}

fn collect_checked_party_uses_proto(
    stmts: &[Spanned<ProtoStmt>],
    allowed: &BTreeSet<String>,
    all_allowed_upper: bool,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(_) => {}
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_checked_party_uses_proto(body, allowed, all_allowed_upper, seen, out);
            }
            ProtoStmt::PartyBlock { party, body } => {
                push_checked_party(party, item.span, seen, out);
                collect_checked_party_uses_stmts(body, seen, out);
            }
            ProtoStmt::SendArrow { from, to, .. } => {
                push_checked_party(from, item.span, seen, out);
                push_checked_party(to, item.span, seen, out);
            }
            ProtoStmt::OnHandler {
                trigger,
                args,
                guard,
                body,
            } => {
                if trigger == "cohort" {
                    continue;
                }
                match trigger.as_str() {
                    "input" | "recv" => {
                        if let Some(first) = args.first() {
                            if let Expr::Ident(p) = &first.node {
                                push_checked_party(p, first.span, seen, out);
                            }
                        }
                    }
                    "corrupt" | "heal" => {
                        for arg in args {
                            if let Expr::Ident(p) = &arg.node {
                                if !is_formal_handler_param(
                                    p,
                                    trigger.as_str(),
                                    guard.as_ref(),
                                    body,
                                    allowed,
                                    all_allowed_upper,
                                ) {
                                    push_checked_party(p, arg.span, seen, out);
                                }
                            }
                        }
                    }
                    _ => {}
                }
                collect_checked_party_uses_stmts(body, seen, out);
            }
            ProtoStmt::Stmt(s) => {
                collect_checked_party_uses_single_stmt(s, item.span, seen, out);
            }
        }
    }
}

fn collect_checked_party_uses_stmts(
    stmts: &[Spanned<Stmt>],
    seen: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    for s in stmts {
        collect_checked_party_uses_single_stmt(&s.node, s.span, seen, out);
    }
}

fn collect_checked_party_uses_single_stmt(
    stmt: &Stmt,
    span: Span,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    match stmt {
        Stmt::Deliver { party, .. } => push_checked_party(party, span, seen, out),
        Stmt::Send { to, .. } => push_checked_party(to, span, seen, out),
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            collect_checked_party_uses_stmts(body, seen, out);
        }
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            collect_checked_party_uses_stmts(then_branch, seen, out);
            if let Some(eb) = else_branch {
                collect_checked_party_uses_stmts(eb, seen, out);
            }
        }
        Stmt::Match { arms, .. } => {
            for (_, body) in arms {
                collect_checked_party_uses_stmts(body, seen, out);
            }
        }
        _ => {}
    }
}

fn validate_threat_clause(
    kind: &str,
    name: &str,
    threat_str: &str,
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) -> Option<crate::threat::ParsedThreat> {
    match parse_structured_threat(threat_str) {
        Ok(parsed) => Some(parsed),
        Err(err) => {
            let mut d = DiagnosticEnvelope::error(
                "E_THREAT_INVALID",
                OvenVerdict::Raw,
                span,
                format!(
                    "{kind} '{name}' has invalid threat clause '{threat_str}': {}",
                    err.message
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError);
            if let Some(sug) = &err.suggestion {
                if let Some(bad) = &err.bad_token {
                    d = d.with_repair(format!(
                        "Replace '{bad}' with '{sug}', or use valid structured threat tokens (e.g. `malicious static (1-of-2, PPT) in ROM(H)`)."
                    ));
                } else {
                    d = d.with_repair(format!("Did you mean '{sug}'?"));
                }
            } else {
                d = d.with_repair(
                    "Use valid structured threat tokens (e.g. `semi-honest (1-of-2, PPT)`, `malicious static (1-of-2, PPT) in ROM(H)`, `Mobile(threshold: 1)`, or `label \"...\"`).",
                );
            }
            diags.push(d);
            None
        }
    }
}

fn gate7_party_declarations(
    ir: &TypedIr,
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // 0. Structured threat model validation on every Theorem and Lemma (PRO-01, PRF-09, F6).
    //    (Protocol threats are validated below alongside threshold/capacity checks.)
    for decl in decls {
        match &decl.node {
            TopDecl::Theorem { name, headers, .. } => {
                if let Some(threat_str) = &headers.threat {
                    validate_threat_clause("theorem", name, threat_str, decl.span, diags);
                }
            }
            TopDecl::Lemma { name, headers, .. } => {
                if let Some(threat_str) = &headers.threat {
                    validate_threat_clause("lemma", name, threat_str, decl.span, diags);
                }
            }
            _ => {}
        }
    }

    // 1. Collect declared parties from every Functionality, reject empty `parties:`
    //    unless the functionality declares a dynamic `cohort`, and validate all party
    //    labels referenced in functionality handlers / `deliver` / arrows (PRO-04).
    let mut func_parties: BTreeMap<&str, (&[String], Span)> = BTreeMap::new();
    for decl in decls {
        if let TopDecl::Functionality {
            name,
            parties,
            body,
            ..
        } = &decl.node
        {
            let func_cohorts = extract_cohorts(body);
            let has_cohorts = !func_cohorts.is_empty() || body_has_cohorts(body);
            if parties.is_empty() && !has_cohorts {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ADEQ_MISSING_PARTIES",
                        OvenVerdict::Underbaked,
                        decl.span,
                        format!(
                            "functionality '{name}' does not declare a `parties:` list"
                        ),
                    )
                    .with_cause(BurnCause::AdequacyCollapse)
                    .with_repair(format!(
                        "Add `parties: A, B` inside functionality '{name}' to declare its participants explicitly."
                    )),
                );
            }
            if !parties.is_empty() {
                let mut func_allowed: BTreeSet<String> = BTreeSet::new();
                let mut func_allowed_ordered: Vec<String> = Vec::new();
                for p in parties {
                    if func_allowed.insert(p.clone()) {
                        func_allowed_ordered.push(p.clone());
                    }
                }
                for c in &func_cohorts {
                    if func_allowed.insert(c.name.clone()) {
                        func_allowed_ordered.push(c.name.clone());
                    }
                }
                let valid_list = func_allowed_ordered.join(", ");
                for (used_party, use_span) in collect_checked_party_uses(body, &func_allowed) {
                    if !func_allowed.contains(&used_party) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_ADEQ_UNKNOWN_PARTY",
                                OvenVerdict::Underbaked,
                                use_span,
                                format!(
                                    "functionality '{name}' references undeclared party '{used_party}' (valid parties declared by functionality '{name}': [{valid_list}])"
                                ),
                            )
                            .with_cause(BurnCause::AdequacyCollapse)
                            .with_repair(format!(
                                "Replace '{used_party}' with one of the declared parties ({valid_list}), or add '{used_party}' to `parties:`."
                            )),
                        );
                    }
                }
            }
            func_parties.insert(name.as_str(), (parties.as_slice(), decl.span));
        }
    }

    let proto_irs = lower_protocol_irs(&ir.ast);

    // 2. Validate every Protocol against declared / inherited parties, structured threat
    //    grammar, Mobile(threshold: k) bounds, and `t-of-n` threat counts.
    let mut proto_ir_idx = 0usize;
    for decl in decls {
        let TopDecl::Protocol {
            name,
            parties,
            realizes,
            threat,
            body,
            ..
        } = &decl.node
        else {
            continue;
        };

        let proto_ir = proto_irs.get(proto_ir_idx);
        proto_ir_idx += 1;

        let cohorts = proto_ir.map(|p| p.cohorts.as_slice()).unwrap_or(&[]);
        let has_cohorts = !cohorts.is_empty();
        let cohort_names: BTreeSet<String> = cohorts.iter().map(|c| c.name.clone()).collect();

        let realizes_name = realizes.as_ref().and_then(|e| expr_head_name(&e.node));
        let func_entry = realizes_name.and_then(|f| func_parties.get(f).copied());

        // 2a. Explicit vs. inherited party set resolution.
        let mut allowed: BTreeSet<String> = BTreeSet::new();
        let mut allowed_ordered: Vec<String> = Vec::new();
        let mut allowed_source = String::new();

        if !parties.is_empty() {
            if let Some((fp, fspan)) = func_entry {
                if !fp.is_empty() {
                    let proto_set: BTreeSet<&str> = parties.iter().map(String::as_str).collect();
                    let func_set: BTreeSet<&str> = fp.iter().map(String::as_str).collect();
                    if proto_set != func_set {
                        let fname = realizes_name.unwrap_or("?");
                        let mut d = DiagnosticEnvelope::error(
                            "E_ADEQ_PARTY_MISMATCH",
                            OvenVerdict::Underbaked,
                            decl.span,
                            format!(
                                "protocol '{name}' declares parties [{}] which differ from realized functionality '{fname}' parties [{}]",
                                parties.join(", "),
                                fp.join(", ")
                            ),
                        )
                        .with_cause(BurnCause::AdequacyCollapse)
                        .with_repair(format!(
                            "Align `parties: {}` with functionality '{fname}', or omit `parties:` on '{name}' to inherit them automatically.",
                            fp.join(", ")
                        ));
                        d.secondary_spans
                            .push((fspan, format!("functionality '{fname}' declares parties here")));
                        diags.push(d);
                    }
                }
            }
            for p in parties {
                if allowed.insert(p.clone()) {
                    allowed_ordered.push(p.clone());
                }
            }
            for c in &cohort_names {
                if allowed.insert(c.clone()) {
                    allowed_ordered.push(c.clone());
                }
            }
            allowed_source = format!("declared by protocol '{name}'");
        } else if let Some((fp, _)) = func_entry {
            if !fp.is_empty() {
                for p in fp {
                    if allowed.insert(p.clone()) {
                        allowed_ordered.push(p.clone());
                    }
                }
                for c in &cohort_names {
                    if allowed.insert(c.clone()) {
                        allowed_ordered.push(c.clone());
                    }
                }
                let fname = realizes_name.unwrap_or("?");
                allowed_source = format!("inherited from functionality '{fname}'");
            }
        } else if realizes.is_none() && !has_cohorts && matches!(ir.level, Level::L2 | Level::L3) {
            let inferred: Vec<String> = collect_used_parties(body)
                .into_iter()
                .map(|(p, _)| p)
                .collect();
            let suggestion = if inferred.is_empty() {
                format!("Add `parties: A, B` to protocol '{name}' (or `realizes <Functionality>` to inherit parties).")
            } else {
                format!(
                    "Add `parties: {}` to protocol '{name}' (or `realizes <Functionality>` to inherit parties).",
                    inferred.join(", ")
                )
            };
            diags.push(
                DiagnosticEnvelope::warning(
                    "W_ADEQ_MISSING_PARTIES",
                    decl.span,
                    format!(
                        "standalone {} protocol '{name}' omits an explicit `parties:` declaration",
                        match ir.level {
                            Level::L2 => "L2",
                            Level::L3 => "L3",
                            _ => "",
                        }
                    ),
                )
                .with_repair(suggestion),
            );
        }

        // 2b. Validate every party label used in protocol body (including `on corrupt` / `on heal`)
        //     against `allowed`.
        if !allowed.is_empty() {
            let used = collect_checked_party_uses(body, &allowed);
            let valid_list = allowed_ordered.join(", ");
            for (used_party, use_span) in used {
                if !allowed.contains(&used_party) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ADEQ_UNKNOWN_PARTY",
                            OvenVerdict::Underbaked,
                            use_span,
                            format!(
                                "protocol '{name}' references undeclared party '{used_party}' (valid parties {allowed_source}: [{valid_list}])"
                            ),
                        )
                        .with_cause(BurnCause::AdequacyCollapse)
                        .with_repair(format!(
                            "Replace '{used_party}' with one of the valid parties ({valid_list}), or add '{used_party}' to `parties:`."
                        )),
                    );
                }
            }
        }

        // Compute total static + concrete cohort capacity for threshold bounds checks.
        let capacity: Option<usize> = if !allowed.is_empty() || !cohorts.is_empty() {
            let static_count = allowed
                .iter()
                .filter(|p| !cohort_names.contains(*p))
                .count();
            let mut cap = Some(static_count);
            for c in cohorts {
                match (cap, c.size_const) {
                    (Some(acc), Some(sz)) => {
                        cap = acc.checked_add(sz as usize);
                    }
                    _ => {
                        cap = None;
                    }
                }
            }
            cap
        } else {
            None
        };

        // 2c. Validate structured threat grammar, `Mobile(threshold: k)`, and concrete `t-of-n`.
        if let Some(threat_str) = threat {
            let parsed = validate_threat_clause("protocol", name, threat_str, decl.span, diags);

            // Mobile(threshold: k) bounds check (PRO-01)
            if let Some(ref p) = parsed {
                if let Some(k) = p.mobile_threshold {
                    if k == 0 {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_ADEQ_THREAT_PARTY_COUNT",
                                OvenVerdict::Underbaked,
                                decl.span,
                                format!(
                                    "protocol '{name}' declares Mobile corruption threshold 0 in threat '{threat_str}' (requires threshold >= 1)"
                                ),
                            )
                            .with_cause(BurnCause::AdequacyCollapse)
                            .with_repair(format!(
                                "Set `Mobile(threshold: k)` in protocol '{name}' with k >= 1."
                            )),
                        );
                    } else if let Some(cap) = capacity {
                        if cap > 0 && k > cap {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_ADEQ_THREAT_PARTY_COUNT",
                                    OvenVerdict::Underbaked,
                                    decl.span,
                                    format!(
                                        "protocol '{name}' declares Mobile corruption threshold {k} in threat '{threat_str}' which exceeds its total party/cohort capacity {cap}"
                                    ),
                                )
                                .with_cause(BurnCause::AdequacyCollapse)
                                .with_repair(format!(
                                    "Lower the Mobile threshold to at most {cap} (e.g. `Mobile(threshold: {})`) or increase declared party/cohort capacity.",
                                    cap
                                )),
                            );
                        }
                    }
                }
            }

            let concrete_t_of_n = parsed
                .as_ref()
                .and_then(|p| match &p.threshold {
                    Some(ThreatThreshold::Concrete { corrupt, total }) => Some((*corrupt, *total)),
                    _ => None,
                })
                .or_else(|| parse_corruption_threshold(threat_str));

            if let Some((t, n)) = concrete_t_of_n {
                if n == 0 || t > n {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ADEQ_THREAT_PARTY_COUNT",
                            OvenVerdict::Underbaked,
                            decl.span,
                            format!(
                                "protocol '{name}' has invalid corruption threshold `{t}-of-{n}` in threat '{threat_str}' (requires n >= 1 and t <= n)"
                            ),
                        )
                        .with_cause(BurnCause::AdequacyCollapse)
                        .with_repair(format!(
                            "Fix the corruption threshold in protocol '{name}' so that 0 <= t <= n and n >= 1."
                        )),
                    );
                } else if !allowed.is_empty() {
                    if let Some(cap) = capacity {
                        if n > cap {
                            let valid_list = allowed_ordered.join(", ");
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_ADEQ_THREAT_PARTY_COUNT",
                                    OvenVerdict::Underbaked,
                                    decl.span,
                                    format!(
                                        "protocol '{name}' declares threat `{t}-of-{n}` which exceeds its {cap} declared/inherited parties [{valid_list}]"
                                    ),
                                )
                                .with_cause(BurnCause::AdequacyCollapse)
                                .with_repair(format!(
                                    "Update the threat threshold to `{}-of-{cap}` or declare all {n} parties in `parties:`.",
                                    t.min(cap)
                                )),
                            );
                        }
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// PRO-05: E_ADEQ_UNKNOWN_REALIZES (`realizes` target must be a declared functionality)
// ---------------------------------------------------------------------------

fn check_realizes_targets(
    decls: &[&Spanned<TopDecl>],
    imported_names: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut declared_funcs: BTreeSet<&str> = BTreeSet::new();
    for decl in decls {
        if let TopDecl::Functionality { name, .. } = &decl.node {
            declared_funcs.insert(name.as_str());
        }
    }

    for decl in decls {
        match &decl.node {
            TopDecl::Protocol {
                name,
                realizes: Some(target_expr),
                ..
            } => {
                if let Some(f_name) = expr_head_name(&target_expr.node) {
                    if !f_name.is_empty()
                        && !declared_funcs.contains(f_name)
                        && !imported_names.contains(f_name)
                    {
                        let mut d = DiagnosticEnvelope::error(
                            "E_ADEQ_UNKNOWN_REALIZES",
                            OvenVerdict::Underbaked,
                            target_expr.span,
                            format!(
                                "protocol '{name}' declares `realizes {f_name}`, but '{f_name}' is not a declared `functionality` in scope"
                            ),
                        )
                        .with_cause(BurnCause::AdequacyCollapse)
                        .with_repair(format!(
                            "Declare `functionality {f_name}:` in scope or correct the realized functionality name."
                        ));
                        if !declared_funcs.is_empty() {
                            let avail: Vec<&str> = declared_funcs.iter().copied().collect();
                            d = d.with_repair(format!(
                                "Declared functionalities in scope: [{}].",
                                avail.join(", ")
                            ));
                        }
                        diags.push(d);
                    }
                }
            }
            TopDecl::Theorem { name, headers, .. } | TopDecl::Lemma { name, headers, .. } => {
                let kind = if matches!(decl.node, TopDecl::Theorem { .. }) {
                    "theorem"
                } else {
                    "lemma"
                };
                if let Some(claim) = &headers.claim {
                    if let Expr::Realizes { func, .. } = &claim.node {
                        if let Some(f_name) = expr_head_name(&func.node) {
                            if !f_name.is_empty()
                                && !declared_funcs.contains(f_name)
                                && !imported_names.contains(f_name)
                            {
                                let mut d = DiagnosticEnvelope::error(
                                    "E_ADEQ_UNKNOWN_REALIZES",
                                    OvenVerdict::Underbaked,
                                    func.span,
                                    format!(
                                        "{kind} '{name}' claims realization of '{f_name}', which is not a declared `functionality` in scope"
                                    ),
                                )
                                .with_cause(BurnCause::AdequacyCollapse)
                                .with_repair(format!(
                                    "Declare `functionality {f_name}:` in scope or correct the functionality name."
                                ));
                                if !declared_funcs.is_empty() {
                                    let avail: Vec<&str> =
                                        declared_funcs.iter().copied().collect();
                                    d = d.with_repair(format!(
                                        "Declared functionalities in scope: [{}].",
                                        avail.join(", ")
                                    ));
                                }
                                diags.push(d);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
}
