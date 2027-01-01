use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::diag::DiagnosticEnvelope;
use crate::lower::format_expr;

use super::abadi_needham_classify::{AuthCallKind, SchemeKindTable, classify_auth_enc_or_sign_call, is_unauthenticated_sym_enc};
use super::abadi_needham_facts::{AnProtoFacts, is_auth_nonce_ident, is_freshness_ident, is_party_identity_ident, is_session_key_ident};

pub(super) fn lint_protocol_abadi_needham(
    proto_name: &str,
    body: &[Spanned<ProtoStmt>],
    schemes: &SchemeKindTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut facts = AnProtoFacts {
        schemes: schemes.clone(),
        ..Default::default()
    };
    facts.collect_proto(body);
    facts.finish_integrity(schemes);

    let mut emitted: BTreeSet<(usize, usize, &'static str)> = BTreeSet::new();
    for sent in &facts.sent_exprs {
        let mut visited_vars = BTreeSet::new();
        inspect_sent_expr(
            proto_name,
            &sent.node,
            sent.span,
            &facts,
            &mut visited_vars,
            &mut emitted,
            diags,
        );
    }
}

fn inspect_sent_expr(
    proto_name: &str,
    expr: &Expr,
    span: Span,
    facts: &AnProtoFacts,
    visited_vars: &mut BTreeSet<String>,
    emitted: &mut BTreeSet<(usize, usize, &'static str)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Ident(name) => {
            if visited_vars.insert(name.clone()) {
                if let Some(defs) = facts.var_defs.get(name) {
                    for def in defs {
                        inspect_sent_expr(
                            proto_name,
                            &def.node,
                            def.span,
                            facts,
                            visited_vars,
                            emitted,
                            diags,
                        );
                    }
                }
                visited_vars.remove(name);
            }
        }
        Expr::Call { callee, args, .. } => {
            // Principle 5: Encryption is not integrity (W_AN_ENC_WITHOUT_MAC)
            if is_unauthenticated_sym_enc(&callee.node, &facts.schemes) && !facts.has_integrity_protection {
                if emitted.insert((span.start, span.end, "W_AN_ENC_WITHOUT_MAC")) {
                    diags.push(
                        DiagnosticEnvelope::warning(
                            "W_AN_ENC_WITHOUT_MAC",
                            span,
                            format!(
                                "protocol '{proto_name}' sends a message encrypted with unauthenticated cipher '{}' without a companion MAC, AEAD, or signature verification (Abadi-Needham Principle 5)",
                                format_expr(&callee.node)
                            ),
                        )
                        .with_repair(
                            "Use an AEAD (`AES_GCM` or `ChaCha20_Poly1305`) or Encrypt-then-MAC (`HMAC_SHA256` / `AES_CMAC`).",
                        ),
                    );
                }
            }

            if let Some(kind) = classify_auth_enc_or_sign_call(&callee.node, &facts.schemes) {
                if args.len() >= 2 {
                    let payload_args = &args[1..];
                    let summary = summarize_payload(payload_args, facts);

                    // Principle 1 & 3: Explicit sender/responder identity (W_AN_MISSING_IDENTITY)
                    let is_auth_or_kex_tuple = summary.has_session_key
                        || (summary.is_structured_tuple && summary.has_auth_nonce);
                    if is_auth_or_kex_tuple && !summary.has_party_identity {
                        if emitted.insert((span.start, span.end, "W_AN_MISSING_IDENTITY")) {
                            diags.push(
                                DiagnosticEnvelope::warning(
                                    "W_AN_MISSING_IDENTITY",
                                    span,
                                    format!(
                                        "protocol '{proto_name}' authenticates/encrypts a key-exchange or nonce tuple via '{}' without binding any explicit party identity (Abadi-Needham Principle 1/3)",
                                        format_expr(&callee.node)
                                    ),
                                )
                                .with_repair(
                                    "Include explicit sender and responder identities inside encrypted/signed authentication messages (Abadi–Needham Principle 1/3).",
                                ),
                            );
                        }
                    }

                    // Principle 4: Freshness for session key distribution (W_AN_MISSING_FRESHNESS)
                    if kind == AuthCallKind::Encrypt
                        && facts.is_multi_round()
                        && summary.has_session_key
                        && !summary.has_freshness
                    {
                        if emitted.insert((span.start, span.end, "W_AN_MISSING_FRESHNESS")) {
                            diags.push(
                                DiagnosticEnvelope::warning(
                                    "W_AN_MISSING_FRESHNESS",
                                    span,
                                    format!(
                                        "protocol '{proto_name}' distributes a session key via '{}' without binding a fresh nonce or timestamp in the same encrypted message (Denning-Sacco stale-key replay hazard, Abadi-Needham Principle 4)",
                                        format_expr(&callee.node)
                                    ),
                                )
                                .with_repair(
                                    "Bind a fresh nonce or verified timestamp with the session key to prevent Denning–Sacco stale-key replay.",
                                ),
                            );
                        }
                    }
                }
            }

            // Recurse into arguments so nested encrypted tickets (e.g. ticket_b inside m2) are also checked.
            for a in args {
                inspect_sent_expr(
                    proto_name,
                    &a.value.node,
                    a.value.span,
                    facts,
                    visited_vars,
                    emitted,
                    diags,
                );
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                inspect_sent_expr(proto_name, &x.node, x.span, facts, visited_vars, emitted, diags);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            inspect_sent_expr(proto_name, &lhs.node, lhs.span, facts, visited_vars, emitted, diags);
            inspect_sent_expr(proto_name, &rhs.node, rhs.span, facts, visited_vars, emitted, diags);
        }
        Expr::Unary { expr, .. } => {
            inspect_sent_expr(proto_name, &expr.node, expr.span, facts, visited_vars, emitted, diags);
        }
        Expr::IfExpr { then_expr, else_expr, .. } => {
            inspect_sent_expr(
                proto_name,
                &then_expr.node,
                then_expr.span,
                facts,
                visited_vars,
                emitted,
                diags,
            );
            inspect_sent_expr(
                proto_name,
                &else_expr.node,
                else_expr.span,
                facts,
                visited_vars,
                emitted,
                diags,
            );
        }
        _ => {}
    }
}

#[derive(Default)]
struct PayloadSummary {
    is_structured_tuple: bool,
    has_session_key: bool,
    has_auth_nonce: bool,
    has_freshness: bool,
    has_party_identity: bool,
}

fn summarize_payload(args: &[CallArg], facts: &AnProtoFacts) -> PayloadSummary {
    let mut summary = PayloadSummary::default();
    let mut visited = BTreeSet::new();
    for arg in args {
        collect_payload_facts(&arg.value.node, facts, &mut visited, &mut summary);
    }
    summary
}

fn collect_payload_facts(
    expr: &Expr,
    facts: &AnProtoFacts,
    visited: &mut BTreeSet<String>,
    summary: &mut PayloadSummary,
) {
    match expr {
        Expr::Ident(name) => {
            if is_session_key_ident(name) {
                summary.has_session_key = true;
            }
            if is_auth_nonce_ident(name) {
                summary.has_auth_nonce = true;
            }
            if is_freshness_ident(name, &facts.sampled_vars) {
                summary.has_freshness = true;
            }
            if is_party_identity_ident(name, &facts.parties) {
                summary.has_party_identity = true;
            }
            // Expand non-Enc/non-Sign local variable definitions (e.g. `pt = (nonce, k_ab)`),
            // but do NOT flatten a nested encrypted ticket into the outer message's payload.
            if visited.insert(name.clone()) {
                if let Some(defs) = facts.var_defs.get(name) {
                    for def in defs {
                        let is_nested_enc = matches!(
                            &def.node,
                            Expr::Call { callee, .. } if classify_auth_enc_or_sign_call(&callee.node, &facts.schemes).is_some()
                        );
                        if !is_nested_enc {
                            collect_payload_facts(&def.node, facts, visited, summary);
                        }
                    }
                }
                visited.remove(name);
            }
        }
        Expr::Str(s) => {
            if is_party_identity_ident(s, &facts.parties) {
                summary.has_party_identity = true;
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) => {
            if xs.len() >= 2 {
                summary.is_structured_tuple = true;
            }
            for x in xs {
                collect_payload_facts(&x.node, facts, visited, summary);
            }
        }
        Expr::Binary { op, lhs, rhs } => {
            if matches!(op, BinOp::Concat) {
                summary.is_structured_tuple = true;
            }
            collect_payload_facts(&lhs.node, facts, visited, summary);
            collect_payload_facts(&rhs.node, facts, visited, summary);
        }
        Expr::Field { base, field } => {
            if is_party_identity_ident(field, &facts.parties) {
                summary.has_party_identity = true;
            }
            if is_session_key_ident(field) {
                summary.has_session_key = true;
            }
            if is_freshness_ident(field, &facts.sampled_vars) {
                summary.has_freshness = true;
            }
            collect_payload_facts(&base.node, facts, visited, summary);
        }
        Expr::Call { callee, args, .. } => {
            // Do not merge a nested Enc/Sign call's inner payload into the outer payload.
            if classify_auth_enc_or_sign_call(&callee.node, &facts.schemes).is_none() {
                for a in args {
                    collect_payload_facts(&a.value.node, facts, visited, summary);
                }
            }
        }
        Expr::Unary { expr, .. } => collect_payload_facts(&expr.node, facts, visited, summary),
        _ => {}
    }
}

// --- W_CBCMAC_VARLEN ---

