use std::collections::BTreeSet;

use proofoven_syntax::{Expr, ProtoStmt, Span, Spanned, Stmt};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{collect_expr_idents, collect_stmts_idents};
use crate::threat::parse_structured_threat;

pub(super) fn collect_checked_party_uses(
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

pub(super) fn validate_threat_clause(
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
