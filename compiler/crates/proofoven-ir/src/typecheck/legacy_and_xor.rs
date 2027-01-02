use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{callee_base_name, format_expr};
use crate::primitives::{PrimitiveStatus, scan_legacy_primitives};
use crate::type_canon::{CanonType, TypeAliasTable, canonicalize_type};
use crate::types::TypedIr;

fn is_bit_level_with_aliases(ty: &TypeExpr, aliases: &TypeAliasTable) -> bool {
    let canon = canonicalize_type(ty, aliases);
    matches!(
        canon.strip_label(),
        CanonType::Bits(_) | CanonType::Word(_) | CanonType::Byte | CanonType::Bytes
    ) || matches!(
        canon.strip_label(),
        CanonType::Array(elem, _) if elem.is_byte_like()
    )
}

pub(super) fn check_legacy_primitive_guardrails(ir: &TypedIr, diags: &mut Vec<DiagnosticEnvelope>) {
    let mut emitted: BTreeSet<(&'static str, String)> = BTreeSet::new();
    for finding in scan_legacy_primitives(&ir.ast) {
        if finding.allowed_by_attr {
            continue;
        }
        let key = (finding.primitive.name, finding.context.clone());
        if !emitted.insert(key) {
            continue;
        }
        match finding.primitive.status {
            PrimitiveStatus::Broken => {
                diags.push(
                    DiagnosticEnvelope::warning(
                        "W_BROKEN_PRIMITIVE",
                        finding.span,
                        format!(
                            "broken/toy primitive `{}` used in {} ({}); replace with {}",
                            finding.primitive.name,
                            finding.context,
                            finding.primitive.broken_assumption,
                            finding.primitive.replacement
                        ),
                    )
                    .with_repair(format!(
                        "Replace `{}` with {}.",
                        finding.primitive.name, finding.primitive.replacement
                    ))
                    .with_repair(
                        "For educational/historical scripts, silence this warning with `@allow(legacy_primitive)`.",
                    ),
                );
            }
            PrimitiveStatus::Legacy => {
                diags.push(
                    DiagnosticEnvelope::warning(
                        "W_LEGACY_PRIMITIVE",
                        finding.span,
                        format!(
                            "deprecated/weak legacy primitive `{}` used in {} ({}); replace with {}",
                            finding.primitive.name,
                            finding.context,
                            finding.primitive.broken_assumption,
                            finding.primitive.replacement
                        ),
                    )
                    .with_repair(format!(
                        "Replace `{}` with {}.",
                        finding.primitive.name, finding.primitive.replacement
                    ))
                    .with_repair(
                        "For legacy interop or educational scripts, silence this warning with `@allow(legacy_primitive)`.",
                    ),
                );
            }
            PrimitiveStatus::Recommended => {}
        }
    }
}

// ---------------------------------------------------------------------------
// 1. E_SYN_AMBIGUOUS_XOR
// ---------------------------------------------------------------------------

pub(super) fn check_ambiguous_xor_decls(
    items: &[Spanned<TopDecl>],
    outer_aliases: &TypeAliasTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let aliases = outer_aliases.clone_with_items(items);
    for item in items {
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. } => {
                check_ambiguous_xor_decls(body, &aliases, diags);
            }
            TopDecl::Impl { .. } => {}
            other => check_ambiguous_xor_decl(other, &aliases, diags),
        }
    }
}

fn check_ambiguous_xor_decl(
    decl: &TopDecl,
    aliases: &TypeAliasTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut env = BTreeSet::new();
    match decl {
        TopDecl::Fn { params, body, .. } => {
            for p in params {
                if p.ty.as_ref().is_some_and(|t| is_bit_level_with_aliases(t, aliases)) {
                    env.insert(p.name.clone());
                }
            }
            check_xor_stmts(body, &mut env, aliases, diags);
        }
        TopDecl::SBox { param, body, table, .. } => {
            if param.ty.as_ref().is_some_and(|t| is_bit_level_with_aliases(t, aliases)) {
                env.insert(param.name.clone());
            }
            if let Some(tbl) = table {
                for e in tbl {
                    check_xor_expr(&e.node, e.span, &env, aliases, diags);
                }
            }
            check_xor_stmts(body, &mut env, aliases, diags);
        }
        TopDecl::Protocol { body, .. } | TopDecl::Functionality { body, .. } => {
            check_xor_proto(body, &mut env, aliases, diags);
        }
        TopDecl::ZkTx { public_params, private_params, requires, .. } => {
            for p in public_params.iter().chain(private_params.iter()) {
                if p.ty.as_ref().is_some_and(|t| is_bit_level_with_aliases(t, aliases)) {
                    env.insert(p.name.clone());
                }
            }
            check_xor_stmts(requires, &mut env, aliases, diags);
        }
        TopDecl::Const { value, .. } => {
            check_xor_expr(&value.node, value.span, &env, aliases, diags);
        }
        TopDecl::Reduction { params, body, methods, .. } => {
            for p in params {
                if p.ty.as_ref().is_some_and(|t| is_bit_level_with_aliases(t, aliases)) {
                    env.insert(p.name.clone());
                }
            }
            check_xor_stmts(body, &mut env, aliases, diags);
            for m in methods {
                check_ambiguous_xor_decl(&m.node, aliases, diags);
            }
        }
        TopDecl::Game { body, .. }
        | TopDecl::Simulator { body, .. }
        | TopDecl::Oracle { body, .. }
        | TopDecl::Stub { body, .. }
        | TopDecl::Assumption { body, .. }
        | TopDecl::Test { body, .. }
        | TopDecl::Property { body, .. }
        | TopDecl::Bench { body, .. }
        | TopDecl::Detector { body, .. }
        | TopDecl::AttackModel { body, .. }
        | TopDecl::Refine { body, .. } => {
            check_xor_stmts(body, &mut env, aliases, diags);
        }
        TopDecl::Scenario { attacks, steps, expects, .. } => {
            for atk in attacks {
                check_xor_stmts(&atk.node.body, &mut env, aliases, diags);
            }
            check_xor_stmts(steps, &mut env, aliases, diags);
            for e in expects {
                check_xor_expr(&e.node, e.span, &env, aliases, diags);
            }
        }
        TopDecl::Stmt(s) => {
            check_xor_stmt(s, Span::default(), &mut env, aliases, diags);
        }
        _ => {}
    }
}

fn check_xor_proto(
    stmts: &[Spanned<ProtoStmt>],
    env: &mut BTreeSet<String>,
    aliases: &TypeAliasTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (name, e) in fields {
                    if is_obvious_bits_expr(&e.node, env) {
                        env.insert(name.clone());
                    }
                    check_xor_expr(&e.node, e.span, env, aliases, diags);
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => check_xor_proto(body, env, aliases, diags),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                check_xor_stmts(body, env, aliases, diags);
            }
            ProtoStmt::SendArrow { msg, .. } => check_xor_expr(&msg.node, msg.span, env, aliases, diags),
            ProtoStmt::Stmt(s) => check_xor_stmt(s, item.span, env, aliases, diags),
        }
    }
}

fn check_xor_stmts(
    stmts: &[Spanned<Stmt>],
    env: &mut BTreeSet<String>,
    aliases: &TypeAliasTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        check_xor_stmt(&s.node, s.span, env, aliases, diags);
    }
}

fn check_xor_stmt(
    stmt: &Stmt,
    span: Span,
    env: &mut BTreeSet<String>,
    aliases: &TypeAliasTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match stmt {
        Stmt::Assign { pattern, ty, value } => {
            check_xor_expr(&value.node, value.span, env, aliases, diags);
            let is_bits = ty.as_ref().is_some_and(|t| is_bit_level_with_aliases(t, aliases))
                || is_obvious_bits_expr(&value.node, env);
            if is_bits {
                if let Pattern::Ident(name) = pattern {
                    env.insert(name.clone());
                }
            }
        }
        Stmt::Sample { pattern, ty, dist } => {
            check_xor_expr(&dist.node, dist.span, env, aliases, diags);
            if ty.as_ref().is_some_and(|t| is_bit_level_with_aliases(t, aliases))
                || is_obvious_bits_expr(&dist.node, env)
            {
                if let Pattern::Ident(name) = pattern {
                    env.insert(name.clone());
                }
            }
        }
        Stmt::Recv { pattern, ty, source, .. } => {
            check_xor_expr(&source.node, source.span, env, aliases, diags);
            if ty.as_ref().is_some_and(|t| is_bit_level_with_aliases(t, aliases)) {
                if let Pattern::Ident(name) = pattern {
                    env.insert(name.clone());
                }
            }
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            check_xor_expr(&cond.node, cond.span, env, aliases, diags);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                check_xor_expr(&x.node, x.span, env, aliases, diags);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            check_xor_expr(&e.node, e.span, env, aliases, diags);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            check_xor_expr(&msg.node, msg.span, env, aliases, diags);
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            check_xor_expr(&e.node, e.span, env, aliases, diags);
        }
        Stmt::For { iter, body, .. } => {
            check_xor_expr(&iter.node, iter.span, env, aliases, diags);
            check_xor_stmts(body, env, aliases, diags);
        }
        Stmt::While { cond, body, .. } => {
            check_xor_expr(&cond.node, cond.span, env, aliases, diags);
            check_xor_stmts(body, env, aliases, diags);
        }
        Stmt::Loop { body } => check_xor_stmts(body, env, aliases, diags),
        Stmt::If { cond, then_branch, else_branch } => {
            check_xor_expr(&cond.node, cond.span, env, aliases, diags);
            check_xor_stmts(then_branch, env, aliases, diags);
            if let Some(eb) = else_branch {
                check_xor_stmts(eb, env, aliases, diags);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            check_xor_expr(&scrutinee.node, scrutinee.span, env, aliases, diags);
            for (_, body) in arms {
                check_xor_stmts(body, env, aliases, diags);
            }
        }
        _ => {
            let _ = span;
        }
    }
}

fn check_xor_expr(
    expr: &Expr,
    span: Span,
    env: &BTreeSet<String>,
    aliases: &TypeAliasTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Binary { op: BinOp::Pow, lhs, rhs } => {
            if is_obvious_bits_expr(&lhs.node, env) || is_obvious_bits_expr(&rhs.node, env) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_SYN_AMBIGUOUS_XOR",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "operator '^' is exponentiation, not bitwise XOR, on bit-level operands '{} ^ {}'",
                            format_expr(&lhs.node),
                            format_expr(&rhs.node)
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Use 'xor' instead: '{} xor {}'.",
                        format_expr(&lhs.node),
                        format_expr(&rhs.node)
                    )),
                );
            }
            check_xor_expr(&lhs.node, lhs.span, env, aliases, diags);
            check_xor_expr(&rhs.node, rhs.span, env, aliases, diags);
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_xor_expr(&lhs.node, lhs.span, env, aliases, diags);
            check_xor_expr(&rhs.node, rhs.span, env, aliases, diags);
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => check_xor_expr(&expr.node, expr.span, env, aliases, diags),
        Expr::Call { callee, args, .. } => {
            check_xor_expr(&callee.node, callee.span, env, aliases, diags);
            for a in args {
                check_xor_expr(&a.value.node, a.value.span, env, aliases, diags);
            }
        }
        Expr::Lambda { params, body } => {
            let mut local = env.clone();
            for p in params {
                if p.ty.as_ref().is_some_and(|t| is_bit_level_with_aliases(t, aliases)) {
                    local.insert(p.name.clone());
                }
            }
            match body {
                LambdaBody::Expr(e) => check_xor_expr(&e.node, e.span, &local, aliases, diags),
                LambdaBody::Block(stmts) => check_xor_stmts(stmts, &mut local, aliases, diags),
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_xor_expr(&x.node, x.span, env, aliases, diags);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            check_xor_expr(&cond.node, cond.span, env, aliases, diags);
            check_xor_expr(&then_expr.node, then_expr.span, env, aliases, diags);
            check_xor_expr(&else_expr.node, else_expr.span, env, aliases, diags);
        }
        _ => {}
    }
}

fn is_obvious_bits_expr(expr: &Expr, env: &BTreeSet<String>) -> bool {
    match expr {
        Expr::Bits { .. } | Expr::HexBytes(_) => true,
        Expr::Ident(s) => env.contains(s),
        Expr::Call { callee, .. } => matches!(
            callee_base_name(&callee.node),
            Some("Bits" | "Byte" | "Hex" | "Word" | "Bytes")
        ),
        Expr::Binary { op: BinOp::Xor | BinOp::BitAnd | BinOp::BitOr | BinOp::Concat | BinOp::RotL | BinOp::RotR | BinOp::Shl | BinOp::Shr, lhs, rhs } => {
            is_obvious_bits_expr(&lhs.node, env) || is_obvious_bits_expr(&rhs.node, env)
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// 2. E_PROOF_IMPURE_IO
// ---------------------------------------------------------------------------

