use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::lower::{collect_expr_idents, collect_pattern_idents, expr_contains_verify_call};

fn sample_expr_is_proof_candidate(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            matches!(callee.node, Expr::Field { .. }) || args.len() >= 2
        }
        _ => false,
    }
}

fn pattern_is_tuple_like(pat: &Pattern) -> bool {
    matches!(pat, Pattern::Tuple(_) | Pattern::Constructor { .. })
}

pub(super) fn collect_tuple_sample_vars_zkp(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    fn scan_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
        match stmt {
            Stmt::Sample { pattern, dist, .. } => {
                let take = pattern_is_tuple_like(pattern)
                    || sample_expr_is_proof_candidate(&dist.node);
                if take {
                    let mut names = Vec::new();
                    collect_pattern_idents(pattern, &mut names);
                    out.extend(names);
                }
            }
            Stmt::Assign { pattern, value, .. } => {
                if let Expr::InlineSample(inner) = &value.node {
                    let take = pattern_is_tuple_like(pattern)
                        || sample_expr_is_proof_candidate(&inner.node);
                    if take {
                        let mut names = Vec::new();
                        collect_pattern_idents(pattern, &mut names);
                        out.extend(names);
                    }
                }
            }
            Stmt::If { then_branch, else_branch, .. } => {
                for s in then_branch {
                    scan_stmt(&s.node, out);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    for s in body {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            _ => {}
        }
    }
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_tuple_sample_vars_zkp(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            ProtoStmt::Stmt(s) => scan_stmt(s, out),
            _ => {}
        }
    }
}

pub(super) fn collect_zkp_data_used_vars(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    fn scan_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
        match stmt {
            Stmt::Assign { value, .. } => collect_expr_idents(&value.node, out),
            Stmt::Output(e) | Stmt::Yield(e) => collect_expr_idents(&e.node, out),
            Stmt::Deliver { msg, .. } => collect_expr_idents(&msg.node, out),
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_expr_idents(&e.node, out),
            Stmt::If { then_branch, else_branch, .. } => {
                for s in then_branch {
                    scan_stmt(&s.node, out);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    for s in body {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            _ => {}
        }
    }
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_zkp_data_used_vars(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            ProtoStmt::Stmt(s) => scan_stmt(s, out),
            _ => {}
        }
    }
}

pub(super) fn collect_sent_proto_vars(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::SendArrow { msg, .. } => collect_expr_idents(&msg.node, out),
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_sent_proto_vars(body, out),
            ProtoStmt::Stmt(s) => {
                if let Stmt::Send { msg, .. } = s {
                    collect_expr_idents(&msg.node, out);
                }
            }
            _ => {}
        }
    }
}

pub(super) fn proto_has_any_verify(stmts: &[Spanned<ProtoStmt>]) -> bool {
    fn scan_stmt(stmt: &Stmt) -> bool {
        match stmt {
            Stmt::Verify { .. } | Stmt::Assert { .. } => true,
            Stmt::Expr(e) if expr_contains_verify_call(&e.node) => true,
            Stmt::If { then_branch, else_branch, .. } => {
                then_branch.iter().any(|s| scan_stmt(&s.node))
                    || else_branch
                        .as_ref()
                        .is_some_and(|eb| eb.iter().any(|s| scan_stmt(&s.node)))
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                body.iter().any(|s| scan_stmt(&s.node))
            }
            Stmt::Match { arms, .. } => arms
                .iter()
                .any(|(_, body)| body.iter().any(|s| scan_stmt(&s.node))),
            _ => false,
        }
    }
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                if proto_has_any_verify(body) {
                    return true;
                }
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                if body.iter().any(|s| scan_stmt(&s.node)) {
                    return true;
                }
            }
            ProtoStmt::Stmt(s) => {
                if scan_stmt(s) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

pub(super) fn collect_verify_referenced_vars(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    fn scan_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
        match stmt {
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                if expr_contains_verify_call(&cond.node) {
                    collect_expr_idents(&cond.node, out);
                }
            }
            Stmt::Expr(e) if expr_contains_verify_call(&e.node) => {
                collect_expr_idents(&e.node, out);
            }
            Stmt::If { then_branch, else_branch, .. } => {
                for s in then_branch {
                    scan_stmt(&s.node, out);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    for s in body {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            _ => {}
        }
    }
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_verify_referenced_vars(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            ProtoStmt::Stmt(s) => scan_stmt(s, out),
            _ => {}
        }
    }
}

pub(super) fn collect_state_vars(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (name, _) in fields {
                    out.insert(name.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_state_vars(body, out),
            _ => {}
        }
    }
}

