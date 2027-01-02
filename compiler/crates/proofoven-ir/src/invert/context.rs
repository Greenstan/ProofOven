//! Build a `DeriveContext` from a parsed `SourceFile` AST.

use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use super::ast_math::{callee_ident, gf_poly_is_irreducible};
use super::types::{DeriveContext, FnDecl};

#[derive(Default)]
struct ScopeTracker {
    consts_origin: BTreeMap<String, String>,
    consts_ambiguous: BTreeSet<String>,
    gf_origin: BTreeMap<String, String>,
    gf_ambiguous: BTreeSet<String>,
    sbox_origin: BTreeMap<String, String>,
    sbox_ambiguous: BTreeSet<String>,
}

fn qualify_name(prefix: &[String], name: &str) -> String {
    if prefix.is_empty() {
        name.to_string()
    } else {
        format!("{}.{name}", prefix.join("."))
    }
}

fn insert_scoped<V: Clone>(
    map: &mut BTreeMap<String, V>,
    origins: &mut BTreeMap<String, String>,
    ambiguous: &mut BTreeSet<String>,
    short: &str,
    qualified: &str,
    val: V,
) {
    map.insert(qualified.to_string(), val.clone());
    if ambiguous.contains(short) {
        return;
    }
    if let Some(prev_origin) = origins.get(short) {
        if prev_origin != qualified {
            map.remove(short);
            ambiguous.insert(short.to_string());
            return;
        }
    } else {
        origins.insert(short.to_string(), qualified.to_string());
    }
    map.insert(short.to_string(), val);
}

/// Build a `DeriveContext` from a parsed source file (top-level and nested declarations).
pub fn context_from_source_file(ast: &SourceFile) -> DeriveContext {
    let mut ctx = DeriveContext::default();
    let mut tracker = ScopeTracker::default();
    collect_ctx_decls(&ast.items, &mut Vec::new(), &mut ctx, &mut tracker);
    ctx
}

fn collect_ctx_decls(
    items: &[Spanned<TopDecl>],
    prefix: &mut Vec<String>,
    ctx: &mut DeriveContext,
    tracker: &mut ScopeTracker,
) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, body, .. }
            | TopDecl::Scheme { name, body, .. }
            | TopDecl::Algebra { name, body, .. } => {
                prefix.push(name.clone());
                collect_ctx_decls(body, prefix, ctx, tracker);
                prefix.pop();
            }
            TopDecl::Fn { attrs, name, params, ret, body, .. } => {
                let decl = FnDecl::from_top_decl(name, attrs, params, ret.as_ref(), body);
                let q = qualify_name(prefix, name);
                ctx.functions.insert(q, decl.clone());
                ctx.functions.entry(name.clone()).or_insert(decl);
            }
            TopDecl::SBox { name, table, .. } => {
                ctx.sboxes.insert(name.clone());
                let q = qualify_name(prefix, name);
                if !prefix.is_empty() {
                    ctx.sboxes.insert(q.clone());
                }
                if let Some(tbl) = table {
                    let mut vals = Vec::with_capacity(tbl.len());
                    let mut ok = true;
                    for e in tbl {
                        if let Some(v) = ctx_eval_i128(e, ctx, prefix, 0) {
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
                        insert_scoped(
                            &mut ctx.sbox_tables,
                            &mut tracker.sbox_origin,
                            &mut tracker.sbox_ambiguous,
                            name,
                            &q,
                            vals,
                        );
                    }
                }
            }
            TopDecl::Const { name, value, .. } => {
                let q = qualify_name(prefix, name);
                insert_scoped(
                    &mut ctx.consts,
                    &mut tracker.consts_origin,
                    &mut tracker.consts_ambiguous,
                    name,
                    &q,
                    value.clone(),
                );
                if let Some((deg, low)) = ctx_gf_call(value, ctx, prefix) {
                    insert_scoped(
                        &mut ctx.gf_fields,
                        &mut tracker.gf_origin,
                        &mut tracker.gf_ambiguous,
                        name,
                        &q,
                        (deg, low),
                    );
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

fn lookup_ctx_const<'a>(
    name: &str,
    ctx: &'a DeriveContext,
    prefix: &[String],
) -> Option<&'a Spanned<Expr>> {
    for depth in (1..=prefix.len()).rev() {
        let q = format!("{}.{name}", prefix[..depth].join("."));
        if let Some(e) = ctx.consts.get(&q) {
            return Some(e);
        }
    }
    ctx.consts.get(name)
}

fn ctx_gf_call(expr: &Spanned<Expr>, ctx: &DeriveContext, prefix: &[String]) -> Option<(u8, u64)> {
    let Expr::Call { callee, args, .. } = &expr.node else {
        return None;
    };
    if callee_ident(callee).as_deref() != Some("GF") || args.is_empty() || args.len() > 2 {
        return None;
    }
    let order = ctx_eval_i128(&args[0].value, ctx, prefix, 0)?;
    if order < 2 || (order & (order - 1)) != 0 {
        return None;
    }
    let deg_u32 = 127 - order.leading_zeros();
    if deg_u32 == 0 || deg_u32 > 64 {
        return None;
    }
    let deg = deg_u32 as u8;
    let low = if let Some(a1) = args.get(1) {
        let full_poly = match ctx_eval_i128(&a1.value, ctx, prefix, 0) {
            Some(p) => u128::try_from(p).ok()?,
            None => ctx_eval_gf_poly(&a1.value, ctx, prefix, 0)?,
        };
        let top = 1u128 << deg;
        let limit = top.checked_shl(1)?;
        if (full_poly & top) == 0 || full_poly >= limit {
            return None;
        }
        let low = (full_poly - top) as u64;
        if !gf_poly_is_irreducible(deg, low) {
            return None;
        }
        low
    } else if deg == 8 {
        0x1b
    } else {
        return None;
    };
    Some((deg, low))
}

fn ctx_eval_gf_poly(
    expr: &Spanned<Expr>,
    ctx: &DeriveContext,
    prefix: &[String],
    depth: usize,
) -> Option<u128> {
    if depth > 16 {
        return None;
    }
    match &expr.node {
        Expr::Ident(n) if n == "X" || n == "x" => Some(2u128),
        Expr::Ident(n) => lookup_ctx_const(n, ctx, prefix)
            .and_then(|e| ctx_eval_gf_poly(e, ctx, prefix, depth + 1)),
        Expr::Int(n) if *n >= 0 => Some((*n & 1) as u128),
        Expr::Bits { raw, .. } => {
            let v = parse_ctx_int(raw)?;
            if v >= 0 {
                Some((v & 1) as u128)
            } else {
                None
            }
        }
        Expr::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Xor,
            lhs,
            rhs,
        } => {
            let a = ctx_eval_gf_poly(lhs, ctx, prefix, depth + 1)?;
            let b = ctx_eval_gf_poly(rhs, ctx, prefix, depth + 1)?;
            Some(a ^ b)
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            let exp = ctx_eval_i128(rhs, ctx, prefix, depth + 1)?;
            if !(0..=64).contains(&exp) {
                return None;
            }
            if matches!(&lhs.node, Expr::Ident(n) if n == "X" || n == "x") {
                Some(1u128 << (exp as u32))
            } else {
                None
            }
        }
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            let a = ctx_eval_gf_poly(lhs, ctx, prefix, depth + 1)?;
            let b = ctx_eval_gf_poly(rhs, ctx, prefix, depth + 1)?;
            if a == 0 || b == 0 {
                return Some(0);
            }
            let da = 127 - a.leading_zeros();
            let db = 127 - b.leading_zeros();
            if da.checked_add(db)? > 126 {
                return None;
            }
            let mut acc = 0u128;
            let mut cur = b;
            let mut shift = 0u32;
            while cur != 0 {
                if (cur & 1) != 0 {
                    acc ^= a << shift;
                }
                cur >>= 1;
                shift += 1;
            }
            Some(acc)
        }
        _ => None,
    }
}

fn parse_ctx_int(raw: &str) -> Option<i128> {
    let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
    if let Some(hex) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
        i128::from_str_radix(hex, 16).ok()
    } else if let Some(bin) = cleaned.strip_prefix("0b").or_else(|| cleaned.strip_prefix("0B")) {
        i128::from_str_radix(bin, 2).ok()
    } else {
        cleaned.parse::<i128>().ok()
    }
}

fn ctx_eval_i128(
    expr: &Spanned<Expr>,
    ctx: &DeriveContext,
    prefix: &[String],
    depth: usize,
) -> Option<i128> {
    if depth > 16 {
        return None;
    }
    match &expr.node {
        Expr::Int(n) => Some(*n),
        Expr::Bits { raw, .. } => parse_ctx_int(raw),
        Expr::Unary { op: UnaryOp::Neg, expr: e } => {
            ctx_eval_i128(e, ctx, prefix, depth + 1).and_then(i128::checked_neg)
        }
        Expr::Binary { op, lhs, rhs } => {
            let a = ctx_eval_i128(lhs, ctx, prefix, depth + 1)?;
            let b = ctx_eval_i128(rhs, ctx, prefix, depth + 1)?;
            match op {
                BinOp::Add => a.checked_add(b),
                BinOp::Sub => a.checked_sub(b),
                BinOp::Mul => a.checked_mul(b),
                BinOp::Pow if (0..=63).contains(&b) => a.checked_pow(b as u32),
                _ => None,
            }
        }
        Expr::Ident(n) => lookup_ctx_const(n, ctx, prefix)
            .and_then(|e| ctx_eval_i128(e, ctx, prefix, depth + 1)),
        _ => None,
    }
}
