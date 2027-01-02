use std::collections::BTreeSet;

use proofoven_syntax::{BinOp, Expr, ProofItem, ProtoStmt, Span, Spanned, Stmt};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{collect_expr_idents, collect_stmts_idents, parse_corruption_threshold};
use crate::threat::{parse_structured_threat, AdversaryClass, ParsedThreat, ThreatThreshold};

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

#[allow(clippy::too_many_arguments)]
pub(super) fn validate_threat_bounds(
    kind: &str,
    name: &str,
    threat_str: &str,
    parsed: Option<&ParsedThreat>,
    capacity: Option<usize>,
    allowed_ordered: &[String],
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if let Some(p) = parsed {
        if let Some(k) = p.mobile_threshold {
            if k == 0 {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ADEQ_THREAT_PARTY_COUNT",
                        OvenVerdict::Underbaked,
                        span,
                        format!(
                            "{kind} '{name}' declares Mobile corruption threshold 0 in threat '{threat_str}' (requires threshold >= 1)"
                        ),
                    )
                    .with_cause(BurnCause::AdequacyCollapse)
                    .with_repair(format!(
                        "Set `Mobile(threshold: k)` in {kind} '{name}' with k >= 1."
                    )),
                );
            } else if let Some(cap) = capacity {
                if cap > 0 && k > cap {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ADEQ_THREAT_PARTY_COUNT",
                            OvenVerdict::Underbaked,
                            span,
                            format!(
                                "{kind} '{name}' declares Mobile corruption threshold {k} in threat '{threat_str}' which exceeds its total party/cohort capacity {cap}"
                            ),
                        )
                        .with_cause(BurnCause::AdequacyCollapse)
                        .with_repair(format!(
                            "Lower the Mobile threshold to at most {cap} (e.g. `Mobile(threshold: {cap})`) or increase declared party/cohort capacity."
                        )),
                    );
                }
            }
        }
    }

    let concrete_t_of_n = parsed
        .and_then(|p| match &p.threshold {
            Some(ThreatThreshold::Concrete { corrupt, total }) => Some((*corrupt, *total)),
            _ => None,
        })
        .or_else(|| parse_corruption_threshold(threat_str));

    if let Some((t, n)) = concrete_t_of_n {
        if n == 0 || t == 0 || t > n {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_ADEQ_THREAT_PARTY_COUNT",
                    OvenVerdict::Underbaked,
                    span,
                    format!(
                        "{kind} '{name}' has invalid corruption threshold `{t}-of-{n}` in threat '{threat_str}' (requires 1 <= t <= n and n >= 1)"
                    ),
                )
                .with_cause(BurnCause::AdequacyCollapse)
                .with_repair(format!(
                    "Fix the corruption threshold in {kind} '{name}' so that 1 <= t <= n and n >= 1."
                )),
            );
        } else if !allowed_ordered.is_empty() {
            if let Some(cap) = capacity {
                if n > cap {
                    let valid_list = allowed_ordered.join(", ");
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ADEQ_THREAT_PARTY_COUNT",
                            OvenVerdict::Underbaked,
                            span,
                            format!(
                                "{kind} '{name}' declares threat `{t}-of-{n}` which exceeds its {cap} declared/inherited parties [{valid_list}]"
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

pub(super) fn check_unbounded_vs_computational(
    kind: &str,
    name: &str,
    parsed: &ParsedThreat,
    assuming: &[Spanned<Expr>],
    claim: Option<&Spanned<Expr>>,
    proof: &[Spanned<ProofItem>],
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if parsed.adversary_class != Some(AdversaryClass::Unbounded) {
        return;
    }
    let has_comp_claim = claim.is_some_and(|c| {
        matches!(
            &c.node,
            Expr::Binary {
                op: BinOp::IndistComp,
                ..
            }
        )
    });
    let has_reduce = proof_uses_computational_reduce(proof);
    if !assuming.is_empty() || has_comp_claim || has_reduce {
        diags.push(
            DiagnosticEnvelope::error(
                "E_THREAT_INVALID",
                OvenVerdict::Underbaked,
                span,
                format!(
                    "{kind} '{name}' declares an 'unbounded' adversary model but relies on computational assumptions, reductions, or computational indistinguishability"
                ),
            )
            .with_cause(BurnCause::AdequacyCollapse)
            .with_repair("Change the threat adversary class to `PPT`/`QPT` for computational assumptions, or prove the claim information-theoretically using `===` / `~=_s` with no computational `assuming` clause."),
        );
    }
}

fn proof_uses_computational_reduce(proof: &[Spanned<ProofItem>]) -> bool {
    proof.iter().any(|item| match &item.node {
        ProofItem::Case { body, .. } => proof_uses_computational_reduce(body),
        ProofItem::HopChain { hops, .. } => hops.iter().any(|h| h.strategy.kind == "reduce"),
        ProofItem::ByStrategy(s) => s.kind == "reduce",
        _ => false,
    })
}
