use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{collect_expr_idents, collect_stmt_idents, collect_stmts_idents, format_expr, is_io_expr};

pub(super) fn collect_proof_referenced_fns(decls: &[&Spanned<TopDecl>]) -> BTreeSet<String> {
    let mut fn_deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut roots = BTreeSet::new();

    for decl in decls {
        match &decl.node {
            TopDecl::Fn { name, body, .. } => {
                let mut refs = BTreeSet::new();
                collect_stmts_idents(body, &mut refs);
                fn_deps.insert(name.clone(), refs);
            }
            TopDecl::Theorem { headers, proof, refine, .. } => {
                if let Some(c) = &headers.claim {
                    collect_expr_idents(&c.node, &mut roots);
                }
                if let Some(b) = &headers.bound {
                    collect_expr_idents(&b.node, &mut roots);
                }
                for r in &headers.requires {
                    collect_expr_idents(&r.node, &mut roots);
                }
                for a in &headers.assuming {
                    collect_expr_idents(&a.node, &mut roots);
                }
                collect_proof_idents(proof, &mut roots);
                collect_stmts_idents(refine, &mut roots);
            }
            TopDecl::Lemma { headers, proof, .. } => {
                if let Some(c) = &headers.claim {
                    collect_expr_idents(&c.node, &mut roots);
                }
                if let Some(b) = &headers.bound {
                    collect_expr_idents(&b.node, &mut roots);
                }
                collect_proof_idents(proof, &mut roots);
            }
            TopDecl::Protocol { body, .. } | TopDecl::Functionality { body, .. } => {
                collect_proto_idents(body, &mut roots);
            }
            TopDecl::Game { body, patches, .. } => {
                collect_stmts_idents(body, &mut roots);
                for p in patches {
                    match &p.node {
                        GamePatch::Replace { target, replacement } => {
                            collect_expr_idents(&target.node, &mut roots);
                            collect_expr_idents(&replacement.node, &mut roots);
                        }
                        GamePatch::OnHandler { body, .. } => collect_stmts_idents(body, &mut roots),
                        GamePatch::Stmt(s) => collect_stmt_idents(s, &mut roots),
                    }
                }
            }
            TopDecl::Reduction { assumption, body, methods, .. } => {
                if let Some(a) = assumption {
                    collect_expr_idents(&a.node, &mut roots);
                }
                collect_stmts_idents(body, &mut roots);
                for m in methods {
                    if let TopDecl::Fn { body: mbody, .. } = &m.node {
                        collect_stmts_idents(mbody, &mut roots);
                    }
                }
            }
            _ => {}
        }
    }

    // BFS transitive closure over fn_deps.
    let mut visited = BTreeSet::new();
    let mut stack: Vec<String> = roots.into_iter().filter(|r| fn_deps.contains_key(r)).collect();
    while let Some(name) = stack.pop() {
        if visited.insert(name.clone()) {
            if let Some(deps) = fn_deps.get(&name) {
                for d in deps {
                    if fn_deps.contains_key(d) && !visited.contains(d) {
                        stack.push(d.clone());
                    }
                }
            }
        }
    }
    visited
}

fn collect_proof_idents(items: &[Spanned<ProofItem>], out: &mut BTreeSet<String>) {
    for item in items {
        match &item.node {
            ProofItem::Case { using, body, .. } => {
                if let Some(u) = using {
                    collect_expr_idents(&u.node, out);
                }
                collect_proof_idents(body, out);
            }
            ProofItem::Game { patches, body, .. } => {
                collect_stmts_idents(body, out);
                for p in patches {
                    match &p.node {
                        GamePatch::Replace { target, replacement } => {
                            collect_expr_idents(&target.node, out);
                            collect_expr_idents(&replacement.node, out);
                        }
                        GamePatch::OnHandler { body, .. } => collect_stmts_idents(body, out),
                        GamePatch::Stmt(s) => collect_stmt_idents(s, out),
                    }
                }
            }
            ProofItem::HopChain { start, hops } => {
                collect_expr_idents(&start.node, out);
                for h in hops {
                    collect_expr_idents(&h.target.node, out);
                    for a in &h.strategy.args {
                        collect_expr_idents(&a.node, out);
                    }
                    if let Some(l) = &h.loss {
                        collect_expr_idents(&l.node, out);
                    }
                }
            }
            ProofItem::ByStrategy(strat) => {
                for a in &strat.args {
                    collect_expr_idents(&a.node, out);
                }
            }
            ProofItem::CheckBound { lhs, rhs } => {
                collect_expr_idents(&lhs.node, out);
                collect_expr_idents(&rhs.node, out);
            }
            ProofItem::Stmt(s) => collect_stmt_idents(s, out),
        }
    }
}

fn collect_proto_idents(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (_, e) in fields {
                    collect_expr_idents(&e.node, out);
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_proto_idents(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                collect_stmts_idents(body, out);
            }
            ProtoStmt::SendArrow { msg, .. } => collect_expr_idents(&msg.node, out),
            ProtoStmt::Stmt(s) => collect_stmt_idents(s, out),
        }
    }
}

pub(super) fn check_impure_io_proto(stmts: &[Spanned<ProtoStmt>], diags: &mut Vec<DiagnosticEnvelope>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (_, e) in fields {
                    check_impure_io_expr(&e.node, e.span, diags);
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => check_impure_io_proto(body, diags),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                check_impure_io_stmts(body, diags);
            }
            ProtoStmt::SendArrow { msg, .. } => check_impure_io_expr(&msg.node, msg.span, diags),
            ProtoStmt::Stmt(s) => check_impure_io_stmt(s, item.span, diags),
        }
    }
}

pub(super) fn check_impure_io_proof(items: &[Spanned<ProofItem>], diags: &mut Vec<DiagnosticEnvelope>) {
    for item in items {
        match &item.node {
            ProofItem::Case { body, .. } => check_impure_io_proof(body, diags),
            ProofItem::Game { body, .. } => check_impure_io_stmts(body, diags),
            ProofItem::Stmt(s) => check_impure_io_stmt(s, item.span, diags),
            _ => {}
        }
    }
}

pub(super) fn check_impure_io_stmts(stmts: &[Spanned<Stmt>], diags: &mut Vec<DiagnosticEnvelope>) {
    for s in stmts {
        check_impure_io_stmt(&s.node, s.span, diags);
    }
}

pub(super) fn check_impure_io_stmt(stmt: &Stmt, span: Span, diags: &mut Vec<DiagnosticEnvelope>) {
    match stmt {
        Stmt::Assign { value, .. } => check_impure_io_expr(&value.node, value.span, diags),
        Stmt::Sample { dist, .. } => check_impure_io_expr(&dist.node, dist.span, diags),
        Stmt::Recv { source, .. } => check_impure_io_expr(&source.node, source.span, diags),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            check_impure_io_expr(&cond.node, cond.span, diags);
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            check_impure_io_expr(&e.node, e.span, diags);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            check_impure_io_expr(&msg.node, msg.span, diags);
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            check_impure_io_expr(&e.node, e.span, diags);
        }
        Stmt::For { iter, body, .. } => {
            check_impure_io_expr(&iter.node, iter.span, diags);
            check_impure_io_stmts(body, diags);
        }
        Stmt::While { cond, body, .. } => {
            check_impure_io_expr(&cond.node, cond.span, diags);
            check_impure_io_stmts(body, diags);
        }
        Stmt::Loop { body } => check_impure_io_stmts(body, diags),
        Stmt::If { cond, then_branch, else_branch } => {
            check_impure_io_expr(&cond.node, cond.span, diags);
            check_impure_io_stmts(then_branch, diags);
            if let Some(eb) = else_branch {
                check_impure_io_stmts(eb, diags);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            check_impure_io_expr(&scrutinee.node, scrutinee.span, diags);
            for (_, body) in arms {
                check_impure_io_stmts(body, diags);
            }
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                check_impure_io_expr(&x.node, x.span, diags);
            }
        }
        _ => {
            let _ = span;
        }
    }
}

pub(super) fn check_impure_io_expr(expr: &Expr, span: Span, diags: &mut Vec<DiagnosticEnvelope>) {
    match expr {
        Expr::Call { callee, using, args } => {
            if is_io_expr(&callee.node) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROOF_IMPURE_IO",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "external I/O call '{}' is forbidden inside a protocol, functionality, game, or proof-referenced function",
                            format_expr(&callee.node)
                        ),
                    )
                    .with_cause(BurnCause::ImpureIoInProof)
                    .with_repair("Move external I/O (std.io / io.*) into a test, property, bench, scenario, or top-level script."),
                );
            }
            for (_, e) in using {
                check_impure_io_expr(&e.node, e.span, diags);
            }
            for a in args {
                check_impure_io_expr(&a.value.node, a.value.span, diags);
            }
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) | Expr::Prob(expr) => {
            check_impure_io_expr(&expr.node, expr.span, diags);
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_impure_io_expr(&lhs.node, lhs.span, diags);
            check_impure_io_expr(&rhs.node, rhs.span, diags);
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
            check_impure_io_expr(&e.node, e.span, diags);
        }
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => {
            check_impure_io_stmts(stmts, diags);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_impure_io_expr(&x.node, x.span, diags);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            check_impure_io_expr(&cond.node, cond.span, diags);
            check_impure_io_expr(&then_expr.node, then_expr.span, diags);
            check_impure_io_expr(&else_expr.node, else_expr.span, diags);
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// 3. Constant-Time Static Analysis
//    (E_TYPE_SECRET_BRANCH, E_TYPE_SECRET_INDEX, E_TYPE_SECRET_VARTIME_OP)
// ---------------------------------------------------------------------------

