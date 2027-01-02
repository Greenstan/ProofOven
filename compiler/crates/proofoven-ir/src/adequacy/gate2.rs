use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{Expr, ProtoStmt, Span, Spanned, TopDecl};
use serde_json::Value;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};

use super::{expr_head_name, qualify_name};

// ---------------------------------------------------------------------------
// Gate 2: E_ADEQ_PROTOCOL_IDENTITY_MISMATCH
// ---------------------------------------------------------------------------

fn resolve_proto_key(
    scope: &[String],
    raw: &str,
    proto_digests: &BTreeMap<String, Vec<(Span, String, Option<String>)>>,
) -> Option<String> {
    if proto_digests.contains_key(raw) {
        return Some(raw.to_string());
    }
    for depth in (0..=scope.len()).rev() {
        let cand = qualify_name(&scope[..depth], raw);
        if proto_digests.contains_key(&cand) {
            return Some(cand);
        }
    }
    let bare_suffix = format!(".{raw}");
    let mut matches = proto_digests.keys().filter(|k| k.ends_with(&bare_suffix));
    let first = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    Some(first.clone())
}

pub(super) fn gate2_protocol_identity(
    scoped_decls: &[(Vec<String>, &Spanned<TopDecl>)],
    proto_digests: &BTreeMap<String, Vec<(Span, String, Option<String>)>>,
    imported_names: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // 2a. Duplicate protocol definitions within the same module scope with mismatched body digests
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
    let mut known_targets: BTreeSet<String> = proto_digests.keys().cloned().collect();
    for k in proto_digests.keys() {
        if let Some(bare) = k.rsplit('.').next() {
            known_targets.insert(bare.to_string());
        }
    }
    for (scope, decl) in scoped_decls {
        match &decl.node {
            TopDecl::Functionality { name, .. }
            | TopDecl::Scheme { name, .. }
            | TopDecl::Fn { name, .. } => {
                known_targets.insert(name.clone());
                known_targets.insert(qualify_name(scope, name));
            }
            _ => {}
        }
    }

    if proto_digests.is_empty() {
        return;
    }

    // Map functionality (module-qualified) -> list of (proto_name, digest, span).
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
    for (scope, decl) in scoped_decls {
        match &decl.node {
            TopDecl::Theorem { name, headers, .. } | TopDecl::Lemma { name, headers, .. } => {
                if let Some(claim) = &headers.claim {
                    if let Expr::Realizes { proto, func } = &claim.node {
                        let p_name = expr_head_name(&proto.node).unwrap_or("");
                        let f_name = expr_head_name(&func.node).unwrap_or("");
                        let resolved_p = (!p_name.is_empty())
                            .then(|| resolve_proto_key(scope, p_name, proto_digests))
                            .flatten();
                        if !p_name.is_empty()
                            && resolved_p.is_none()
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
                        } else if let Some(pk) = resolved_p {
                            let qf = qualify_name(scope, f_name);
                            let protos_for_f = by_func.get(&qf).or_else(|| by_func.get(f_name));
                            if let Some(protos_for_f) = protos_for_f {
                                if protos_for_f.len() > 1 {
                                    let (other_name, other_digest, other_span) = protos_for_f
                                        .iter()
                                        .find(|(n, _, _)| n != &pk)
                                        .unwrap_or(&protos_for_f[0]);
                                    let cur_digest = proto_digests
                                        .get(&pk)
                                        .and_then(|v| v.first())
                                        .map(|(_, d, _)| d.as_str())
                                        .unwrap_or("");
                                    if cur_digest != other_digest {
                                        let mut d = DiagnosticEnvelope::error(
                                            "E_ADEQ_PROTOCOL_IDENTITY_MISMATCH",
                                            OvenVerdict::Underbaked,
                                            proto.span,
                                            format!(
                                                "theorem '{name}' targets '{pk}' (digest {}) while '{other_name}' also realizes '{f_name}' (digest {})",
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
            }
            TopDecl::Scenario { name, target, .. } => {
                if let Some(t_name) = expr_head_name(&target.node) {
                    if !known_targets.contains(t_name)
                        && !known_targets.contains(&qualify_name(scope, t_name))
                        && !imported_names.contains(t_name)
                    {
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
                    if resolve_proto_key(scope, p_name, proto_digests).is_none()
                        && !imported_names.contains(p_name)
                    {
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

pub(super) fn canonical_proto_body_digest(body: &[Spanned<ProtoStmt>]) -> String {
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
