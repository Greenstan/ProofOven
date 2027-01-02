use std::collections::BTreeSet;

use proofoven_syntax::*;

use crate::assumptions::{
    is_pq_safe_disjunct_base, lookup_assumption_meta, normalize_ident_key, split_assumption_base,
};
use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::format_expr;

/// Detect classical inspection of `query_list` on declared QROM oracles inside statements or proofs.
pub(super) fn find_qrom_query_list_in_proof(
    proof: &[Spanned<ProofItem>],
    qrom_oracles: &BTreeSet<String>,
) -> Option<(String, Span)> {
    for item in proof {
        match &item.node {
            ProofItem::Case { body, .. } => {
                if let Some(hit) = find_qrom_query_list_in_proof(body, qrom_oracles) {
                    return Some(hit);
                }
            }
            ProofItem::Game { patches, body, .. } => {
                for p in patches {
                    match &p.node {
                        GamePatch::OnHandler { body, .. } => {
                            if let Some(hit) = find_qrom_query_list_in_stmts(body, qrom_oracles) {
                                return Some(hit);
                            }
                        }
                        GamePatch::Stmt(s) => {
                            if let Some(hit) =
                                find_qrom_query_list_in_stmt(s, p.span, qrom_oracles)
                            {
                                return Some(hit);
                            }
                        }
                        GamePatch::Replace { replacement, .. } => {
                            if let Some(hit) = find_qrom_query_list_in_expr(
                                &replacement.node,
                                replacement.span,
                                qrom_oracles,
                            ) {
                                return Some(hit);
                            }
                        }
                    }
                }
                if let Some(hit) = find_qrom_query_list_in_stmts(body, qrom_oracles) {
                    return Some(hit);
                }
            }
            ProofItem::Stmt(s) => {
                if let Some(hit) = find_qrom_query_list_in_stmt(s, item.span, qrom_oracles) {
                    return Some(hit);
                }
            }
            _ => {}
        }
    }
    None
}

pub(super) fn find_qrom_query_list_in_stmts(
    stmts: &[Spanned<Stmt>],
    qrom_oracles: &BTreeSet<String>,
) -> Option<(String, Span)> {
    stmts
        .iter()
        .find_map(|s| find_qrom_query_list_in_stmt(&s.node, s.span, qrom_oracles))
}

fn find_qrom_query_list_in_stmt(
    stmt: &Stmt,
    span: Span,
    qrom_oracles: &BTreeSet<String>,
) -> Option<(String, Span)> {
    match stmt {
        Stmt::Assign { value, .. } => {
            find_qrom_query_list_in_expr(&value.node, value.span, qrom_oracles)
        }
        Stmt::Sample { dist, .. } => {
            find_qrom_query_list_in_expr(&dist.node, dist.span, qrom_oracles)
        }
        Stmt::Recv { source, .. } => {
            find_qrom_query_list_in_expr(&source.node, source.span, qrom_oracles)
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            find_qrom_query_list_in_expr(&e.node, e.span, qrom_oracles)
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            find_qrom_query_list_in_expr(&msg.node, msg.span, qrom_oracles)
        }
        Stmt::Print(xs) | Stmt::Log(xs) => xs
            .iter()
            .find_map(|x| find_qrom_query_list_in_expr(&x.node, x.span, qrom_oracles)),
        Stmt::Leak(args) | Stmt::Plot { args } => args
            .iter()
            .find_map(|a| find_qrom_query_list_in_expr(&a.value.node, a.value.span, qrom_oracles)),
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            find_qrom_query_list_in_expr(&e.node, e.span, qrom_oracles)
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            find_qrom_query_list_in_expr(&cond.node, cond.span, qrom_oracles)
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => find_qrom_query_list_in_expr(&cond.node, cond.span, qrom_oracles)
            .or_else(|| find_qrom_query_list_in_stmts(then_branch, qrom_oracles))
            .or_else(|| {
                else_branch
                    .as_deref()
                    .and_then(|eb| find_qrom_query_list_in_stmts(eb, qrom_oracles))
            }),
        Stmt::For { iter, body, .. } => {
            find_qrom_query_list_in_expr(&iter.node, iter.span, qrom_oracles)
                .or_else(|| find_qrom_query_list_in_stmts(body, qrom_oracles))
        }
        Stmt::While { cond, body, .. } => {
            find_qrom_query_list_in_expr(&cond.node, cond.span, qrom_oracles)
                .or_else(|| find_qrom_query_list_in_stmts(body, qrom_oracles))
        }
        Stmt::Loop { body } => find_qrom_query_list_in_stmts(body, qrom_oracles),
        Stmt::Match { scrutinee, arms } => {
            find_qrom_query_list_in_expr(&scrutinee.node, scrutinee.span, qrom_oracles).or_else(
                || {
                    arms.iter()
                        .find_map(|(_, b)| find_qrom_query_list_in_stmts(b, qrom_oracles))
                },
            )
        }
        _ => {
            let _ = span;
            None
        }
    }
}

fn find_qrom_query_list_in_expr(
    expr: &Expr,
    span: Span,
    qrom_oracles: &BTreeSet<String>,
) -> Option<(String, Span)> {
    match expr {
        Expr::Field { base, field } => {
            if field == "query_list" {
                if let Expr::Ident(id) = &base.node {
                    if qrom_oracles.contains(id) {
                        return Some((format!("{id}.{field}"), span));
                    }
                }
            }
            find_qrom_query_list_in_expr(&base.node, base.span, qrom_oracles)
        }
        Expr::Call {
            callee,
            using,
            args,
        } => find_qrom_query_list_in_expr(&callee.node, callee.span, qrom_oracles)
            .or_else(|| {
                using.iter().find_map(|(_, e)| {
                    find_qrom_query_list_in_expr(&e.node, e.span, qrom_oracles)
                })
            })
            .or_else(|| {
                args.iter().find_map(|a| {
                    find_qrom_query_list_in_expr(&a.value.node, a.value.span, qrom_oracles)
                })
            }),
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => find_qrom_query_list_in_expr(&expr.node, expr.span, qrom_oracles),
        Expr::Binary { lhs, rhs, .. } => {
            find_qrom_query_list_in_expr(&lhs.node, lhs.span, qrom_oracles)
                .or_else(|| find_qrom_query_list_in_expr(&rhs.node, rhs.span, qrom_oracles))
        }
        Expr::Index { base, index } => {
            find_qrom_query_list_in_expr(&base.node, base.span, qrom_oracles)
                .or_else(|| find_qrom_query_list_in_expr(&index.node, index.span, qrom_oracles))
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => xs
            .iter()
            .find_map(|x| find_qrom_query_list_in_expr(&x.node, x.span, qrom_oracles)),
        Expr::Map(entries) => entries.iter().find_map(|(k, v)| {
            find_qrom_query_list_in_expr(&k.node, k.span, qrom_oracles)
                .or_else(|| find_qrom_query_list_in_expr(&v.node, v.span, qrom_oracles))
        }),
        Expr::Lambda {
            body: LambdaBody::Expr(e),
            ..
        } => find_qrom_query_list_in_expr(&e.node, e.span, qrom_oracles),
        Expr::Lambda {
            body: LambdaBody::Block(stmts),
            ..
        } => find_qrom_query_list_in_stmts(stmts, qrom_oracles),
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => find_qrom_query_list_in_expr(&elem.node, elem.span, qrom_oracles)
            .or_else(|| find_qrom_query_list_in_expr(&iter.node, iter.span, qrom_oracles))
            .or_else(|| {
                filter
                    .as_deref()
                    .and_then(|f| find_qrom_query_list_in_expr(&f.node, f.span, qrom_oracles))
            }),
        Expr::Slice {
            base, start, end, ..
        } => find_qrom_query_list_in_expr(&base.node, base.span, qrom_oracles)
            .or_else(|| {
                start
                    .as_deref()
                    .and_then(|s| find_qrom_query_list_in_expr(&s.node, s.span, qrom_oracles))
            })
            .or_else(|| {
                end.as_deref()
                    .and_then(|e| find_qrom_query_list_in_expr(&e.node, e.span, qrom_oracles))
            }),
        Expr::Range { start, end, .. } => {
            find_qrom_query_list_in_expr(&start.node, start.span, qrom_oracles)
                .or_else(|| find_qrom_query_list_in_expr(&end.node, end.span, qrom_oracles))
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => find_qrom_query_list_in_expr(&cond.node, cond.span, qrom_oracles)
            .or_else(|| find_qrom_query_list_in_expr(&then_expr.node, then_expr.span, qrom_oracles))
            .or_else(|| find_qrom_query_list_in_expr(&else_expr.node, else_expr.span, qrom_oracles)),
        _ => None,
    }
}

fn flatten_disjunction<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::BitOr | BinOp::Or,
        lhs,
        rhs,
    } = expr
    {
        flatten_disjunction(&lhs.node, out);
        flatten_disjunction(&rhs.node, out);
    } else {
        out.push(expr);
    }
}

fn is_quantum_broken_atom(raw: &str) -> bool {
    if let Some(meta) = lookup_assumption_meta(raw) {
        return meta.shor_broken;
    }
    let base = split_assumption_base(raw).trim();
    let trimmed = base
        .strip_prefix("std.assump.")
        .or_else(|| base.strip_prefix("std.notions."))
        .unwrap_or(base);
    let key = normalize_ident_key(trimmed);
    matches!(
        key.as_str(),
        "dsa" | "gm" | "goldwassermicali" | "kzg" | "kzg10" | "eddsa" | "diffiehellman" | "groth16"
    )
}

fn is_pq_safe_guard(raw: &str) -> bool {
    if is_quantum_broken_atom(raw) {
        return false;
    }
    if lookup_assumption_meta(raw).is_some_and(|m| m.broken) {
        return false;
    }
    is_pq_safe_disjunct_base(raw)
}

/// Gate 3 / Gate 4 static quantum adequacy check for `oven check` and `oven lint`:
/// emits `E_ADEQ_QUANTUM_BROKEN_ASSUMP` when a declaration under a structured `QPT` /
/// quantum threat relies on a Shor-broken assumption not guarded by a PQ disjunction.
pub(super) fn check_quantum_broken_assumptions(
    kind: &str,
    name: &str,
    assuming: &[Spanned<Expr>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut reported: BTreeSet<String> = BTreeSet::new();
    for assump in assuming {
        let mut branches = Vec::new();
        flatten_disjunction(&assump.node, &mut branches);
        let branch_texts: Vec<String> = branches.iter().map(|b| format_expr(b)).collect();
        let guarded_by_pq = branch_texts.len() >= 2
            && branch_texts.iter().any(|txt| is_pq_safe_guard(txt));
        if guarded_by_pq {
            continue;
        }
        for txt in branch_texts {
            if !is_quantum_broken_atom(&txt) {
                continue;
            }
            let dedup_key = normalize_ident_key(split_assumption_base(&txt));
            if !reported.insert(dedup_key) {
                continue;
            }
            diags.push(
                DiagnosticEnvelope::error(
                    "E_ADEQ_QUANTUM_BROKEN_ASSUMP",
                    OvenVerdict::Burnt,
                    assump.span,
                    format!(
                        "{kind} '{name}' relies on quantum-broken assumption '{txt}' under a quantum / QPT threat model"
                    ),
                )
                .with_cause(BurnCause::AdequacyCollapse)
                .with_repair(format!(
                    "Replace '{txt}' with a post-quantum assumption (e.g. MLWE / ML-KEM / ML-DSA) or guard it with a PQ disjunction (`{txt} | MLWE(...)`)."
                )),
            );
        }
    }
}
