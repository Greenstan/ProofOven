//! Build a `DeriveContext` from a parsed `SourceFile` AST.

use proofoven_syntax::*;

use super::types::{DeriveContext, FnDecl};
use super::ast_math::callee_ident;

/// Build a `DeriveContext` from a parsed source file (top-level and nested declarations).
pub fn context_from_source_file(ast: &SourceFile) -> DeriveContext {
    let mut ctx = DeriveContext::default();
    collect_ctx_decls(&ast.items, &mut Vec::new(), &mut ctx);
    ctx
}

fn collect_ctx_decls(items: &[Spanned<TopDecl>], prefix: &mut Vec<String>, ctx: &mut DeriveContext) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, body, .. }
            | TopDecl::Scheme { name, body, .. }
            | TopDecl::Algebra { name, body, .. } => {
                prefix.push(name.clone());
                collect_ctx_decls(body, prefix, ctx);
                prefix.pop();
            }
            TopDecl::Fn { attrs, name, params, ret, body, .. } => {
                let decl = FnDecl::from_top_decl(name, attrs, params, ret.as_ref(), body);
                let q = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", prefix.join("."))
                };
                ctx.functions.insert(q.clone(), decl.clone());
                ctx.functions.entry(name.clone()).or_insert(decl);
            }
            TopDecl::SBox { name, table, .. } => {
                ctx.sboxes.insert(name.clone());
                let q = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", prefix.join("."))
                };
                if !prefix.is_empty() {
                    ctx.sboxes.insert(q.clone());
                }
                if let Some(tbl) = table {
                    let mut vals = Vec::with_capacity(tbl.len());
                    let mut ok = true;
                    for e in tbl {
                        if let Some(v) = ctx_eval_i128(e, ctx, 0) {
                            if v >= 0 && v <= u64::MAX as i128 {
                                vals.push(v as u64);
                            } else {
                                ok = false;
                                break;
                            }
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok {
                        ctx.sbox_tables.insert(name.clone(), vals.clone());
                        ctx.sbox_tables.insert(q, vals);
                    }
                }
            }
            TopDecl::Const { name, value, .. } => {
                ctx.consts.insert(name.clone(), value.clone());
                if let Some((deg, low)) = ctx_gf_call(value, ctx) {
                    ctx.gf_fields.insert(name.clone(), (deg, low));
                }
            }
            TopDecl::TypeAlias { name, target, .. } => {
                if let Some(t) = target {
                    ctx.type_aliases.insert(name.clone(), t.clone());
                }
            }
            _ => {}
        }
    }
}

fn ctx_gf_call(expr: &Spanned<Expr>, ctx: &DeriveContext) -> Option<(u8, u64)> {
    let Expr::Call { callee, args, .. } = &expr.node else {
        return None;
    };
    if callee_ident(callee).as_deref() != Some("GF") || args.is_empty() {
        return None;
    }
    let order = ctx_eval_i128(&args[0].value, ctx, 0)?;
    if order < 2 || (order & (order - 1)) != 0 {
        return None;
    }
    let deg = (127 - order.leading_zeros()) as u8;
    let mask = if deg >= 64 { u64::MAX } else { (1u64 << deg) - 1 };
    let low = if let Some(a1) = args.get(1) {
        let p = ctx_eval_i128(&a1.value, ctx, 0).unwrap_or(0x11b) as u64;
        p & mask
    } else if deg == 8 {
        0x1b
    } else {
        return None;
    };
    Some((deg, low))
}

fn ctx_eval_i128(expr: &Spanned<Expr>, ctx: &DeriveContext, depth: usize) -> Option<i128> {
    if depth > 16 {
        return None;
    }
    match &expr.node {
        Expr::Int(n) => Some(*n),
        Expr::Bits { raw, .. } => {
            let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
            if let Some(hex) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
                i128::from_str_radix(hex, 16).ok()
            } else {
                cleaned.parse::<i128>().ok()
            }
        }
        Expr::Unary { op: UnaryOp::Neg, expr: e } => ctx_eval_i128(e, ctx, depth + 1).map(|v| -v),
        Expr::Binary { op, lhs, rhs } => {
            let a = ctx_eval_i128(lhs, ctx, depth + 1)?;
            let b = ctx_eval_i128(rhs, ctx, depth + 1)?;
            match op {
                BinOp::Add => a.checked_add(b),
                BinOp::Sub => a.checked_sub(b),
                BinOp::Mul => a.checked_mul(b),
                BinOp::Pow if (0..=63).contains(&b) => a.checked_pow(b as u32),
                _ => None,
            }
        }
        Expr::Ident(n) => ctx.consts.get(n).and_then(|e| ctx_eval_i128(e, ctx, depth + 1)),
        _ => None,
    }
}
