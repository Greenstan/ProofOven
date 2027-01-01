use proofoven_syntax::*;

use crate::diag::DiagnosticEnvelope;
use crate::lower::callee_base_name;

use super::abadi_needham_classify::split_callee_owner_method;

fn is_cbcmac_call(callee: &Expr) -> bool {
    let (owner, method) = split_callee_owner_method(callee);
    match (owner, method) {
        (Some("CBC_MAC" | "CBC-MAC"), m) if m != "keygen" => true,
        (None, "CBC_MAC" | "CBC-MAC") => true,
        _ => false,
    }
}

fn params_have_fixed_width(params: &[Param]) -> bool {
    params.iter().any(|p| match &p.ty {
        Some(TypeExpr::Bits(Some(_))) => true,
        Some(TypeExpr::Named { path, .. }) => path.last().is_some_and(|n| {
            matches!(n.as_str(), "Block" | "Block128" | "Bytes16" | "Bytes32")
        }),
        _ => false,
    })
}

pub(super) fn check_cbcmac_in_fn(
    name: &str,
    params: &[Param],
    body: &[Spanned<Stmt>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut calls = Vec::new();
    for s in body {
        collect_cbcmac_calls_stmt(&s.node, s.span, &mut calls);
    }
    if calls.is_empty() {
        return;
    }
    if params_have_fixed_width(params) || body.iter().any(|s| stmt_has_fixed_len_check(&s.node)) {
        return;
    }
    for span in calls {
        emit_cbcmac_varlen(&format!("fn '{name}'"), span, diags);
    }
}

pub(super) fn check_cbcmac_in_proto(
    name: &str,
    params: &[Param],
    body: &[Spanned<ProtoStmt>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut calls = Vec::new();
    collect_cbcmac_calls_proto(body, &mut calls);
    if calls.is_empty() {
        return;
    }
    if params_have_fixed_width(params) || proto_has_fixed_len_check(body) {
        return;
    }
    for span in calls {
        emit_cbcmac_varlen(&format!("protocol '{name}'"), span, diags);
    }
}

pub(super) fn emit_cbcmac_varlen(ctx: &str, span: Span, diags: &mut Vec<DiagnosticEnvelope>) {
    diags.push(
        DiagnosticEnvelope::warning(
            "W_CBCMAC_VARLEN",
            span,
            format!(
                "CBC_MAC called in {ctx} without a fixed-length domain check; raw CBC-MAC is forgeable on variable-length messages"
            ),
        )
        .with_repair(
            "Use `AES_CMAC` or `HMAC_SHA256` for variable-length messages, or enforce a fixed message length check (e.g., `verify len(msg) == 16 else abort(\"bad_len\")`) before calling `CBC_MAC`.",
        ),
    );
}

fn collect_cbcmac_calls_proto(stmts: &[Spanned<ProtoStmt>], out: &mut Vec<Span>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (_, e) in fields {
                    collect_cbcmac_calls_expr(&e.node, e.span, out);
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_cbcmac_calls_proto(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    collect_cbcmac_calls_stmt(&s.node, s.span, out);
                }
            }
            ProtoStmt::SendArrow { msg, .. } => collect_cbcmac_calls_expr(&msg.node, msg.span, out),
            ProtoStmt::Stmt(s) => collect_cbcmac_calls_stmt(s, item.span, out),
        }
    }
}

pub(super) fn collect_cbcmac_calls_stmt(stmt: &Stmt, _span: Span, out: &mut Vec<Span>) {
    match stmt {
        Stmt::Assign { value, .. } => collect_cbcmac_calls_expr(&value.node, value.span, out),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            collect_cbcmac_calls_expr(&cond.node, cond.span, out);
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            collect_cbcmac_calls_expr(&e.node, e.span, out);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            collect_cbcmac_calls_expr(&msg.node, msg.span, out);
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            collect_cbcmac_calls_expr(&e.node, e.span, out);
        }
        Stmt::For { iter, body, .. } => {
            collect_cbcmac_calls_expr(&iter.node, iter.span, out);
            for s in body {
                collect_cbcmac_calls_stmt(&s.node, s.span, out);
            }
        }
        Stmt::While { cond, body, .. } => {
            collect_cbcmac_calls_expr(&cond.node, cond.span, out);
            for s in body {
                collect_cbcmac_calls_stmt(&s.node, s.span, out);
            }
        }
        Stmt::Loop { body } => {
            for s in body {
                collect_cbcmac_calls_stmt(&s.node, s.span, out);
            }
        }
        Stmt::If { cond, then_branch, else_branch } => {
            collect_cbcmac_calls_expr(&cond.node, cond.span, out);
            for s in then_branch {
                collect_cbcmac_calls_stmt(&s.node, s.span, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_cbcmac_calls_stmt(&s.node, s.span, out);
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_cbcmac_calls_expr(&scrutinee.node, scrutinee.span, out);
            for (_, body) in arms {
                for s in body {
                    collect_cbcmac_calls_stmt(&s.node, s.span, out);
                }
            }
        }
        _ => {}
    }
}

fn collect_cbcmac_calls_expr(expr: &Expr, span: Span, out: &mut Vec<Span>) {
    match expr {
        Expr::Call { callee, args, .. } => {
            if is_cbcmac_call(&callee.node) {
                out.push(span);
            }
            collect_cbcmac_calls_expr(&callee.node, callee.span, out);
            for a in args {
                collect_cbcmac_calls_expr(&a.value.node, a.value.span, out);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_cbcmac_calls_expr(&lhs.node, lhs.span, out);
            collect_cbcmac_calls_expr(&rhs.node, rhs.span, out);
        }
        Expr::Unary { expr, .. } | Expr::Card(expr) => {
            collect_cbcmac_calls_expr(&expr.node, expr.span, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_cbcmac_calls_expr(&x.node, x.span, out);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_cbcmac_calls_expr(&cond.node, cond.span, out);
            collect_cbcmac_calls_expr(&then_expr.node, then_expr.span, out);
            collect_cbcmac_calls_expr(&else_expr.node, else_expr.span, out);
        }
        _ => {}
    }
}

fn proto_has_fixed_len_check(stmts: &[Spanned<ProtoStmt>]) -> bool {
    stmts.iter().any(|item| match &item.node {
        ProtoStmt::ManualRound { body, .. }
        | ProtoStmt::LoopRound { body, .. }
        | ProtoStmt::Phase { body, .. } => proto_has_fixed_len_check(body),
        ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
            body.iter().any(|s| stmt_has_fixed_len_check(&s.node))
        }
        ProtoStmt::Stmt(s) => stmt_has_fixed_len_check(s),
        _ => false,
    })
}

pub(super) fn stmt_has_fixed_len_check(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => expr_is_fixed_len_check(&cond.node),
        Stmt::If { cond, then_branch, else_branch } => {
            expr_is_fixed_len_check(&cond.node)
                || then_branch.iter().any(|s| stmt_has_fixed_len_check(&s.node))
                || else_branch
                    .as_deref()
                    .is_some_and(|eb| eb.iter().any(|s| stmt_has_fixed_len_check(&s.node)))
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            body.iter().any(|s| stmt_has_fixed_len_check(&s.node))
        }
        _ => false,
    }
}

fn expr_is_fixed_len_check(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { op: BinOp::Eq | BinOp::Ne, lhs, rhs } => {
            expr_mentions_len(&lhs.node) || expr_mentions_len(&rhs.node)
        }
        Expr::Binary { op: BinOp::And | BinOp::Or, lhs, rhs } => {
            expr_is_fixed_len_check(&lhs.node) || expr_is_fixed_len_check(&rhs.node)
        }
        Expr::Call { callee, .. } => matches!(
            callee_base_name(&callee.node),
            Some("fixed_len" | "check_len" | "assert_fixed_len")
        ),
        _ => false,
    }
}

fn expr_mentions_len(expr: &Expr) -> bool {
    match expr {
        Expr::Card(_) => true,
        Expr::Call { callee, .. } => matches!(
            callee_base_name(&callee.node),
            Some("len" | "length" | "byte_len" | "bit_len" | "size")
        ),
        Expr::Field { field, .. } => matches!(field.as_str(), "len" | "length" | "size"),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// 10. Linear Qubit / QReg / Note No-Cloning Static Check
//     (E_TYPE_LINEAR_USE_AFTER_MOVE)
// ---------------------------------------------------------------------------
