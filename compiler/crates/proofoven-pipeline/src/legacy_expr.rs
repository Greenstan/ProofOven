//! Pure expression/statement helpers for legacy and broken primitive scanning.

use proofoven_ir::primitives::lookup_primitive_or_alias;
use proofoven_ir::schemes::SchemeKind;
use proofoven_ir::{PrimitiveInfo, PrimitiveKind, TypedIr};
use proofoven_syntax::{Expr, LambdaBody, Stmt};
use std::collections::BTreeSet;

pub(crate) fn normalize_crypto_token(s: &str) -> String {
    s.chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .map(|c| c.to_ascii_uppercase())
        .collect()
}

pub(crate) fn text_mentions_primitive(text: &str, prim_name: &str) -> bool {
    let target_norm = normalize_crypto_token(prim_name);
    if target_norm.is_empty() {
        return false;
    }
    text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '-')
        .filter(|tok| !tok.is_empty())
        .any(|tok| normalize_crypto_token(tok) == target_norm)
}

pub(crate) fn is_broken_hash_primitive(prim: &PrimitiveInfo) -> bool {
    let norm = normalize_crypto_token(prim.name);
    matches!(prim.kind, PrimitiveKind::Hash | PrimitiveKind::Checksum)
        || matches!(norm.as_str(), "MD5" | "SHA1" | "MD4" | "CRC32")
}

pub(crate) fn bake_expr_dotted_path(expr: &Expr) -> Option<Vec<String>> {
    match expr {
        Expr::Ident(s) => Some(vec![s.clone()]),
        Expr::Field { base, field } => {
            let mut p = bake_expr_dotted_path(&base.node)?;
            p.push(field.clone());
            Some(p)
        }
        _ => None,
    }
}

pub(crate) fn bake_callee_owner_method(callee: &Expr) -> Option<(Vec<String>, Option<String>)> {
    let path = bake_expr_dotted_path(callee)?;
    if path.is_empty() {
        return None;
    }
    if path.len() == 1 {
        Some((path, None))
    } else {
        let method = path.last().cloned();
        let mut owner = path;
        owner.pop();
        Some((owner, method))
    }
}

pub(crate) fn bake_find_scheme<'a>(
    ir: &'a TypedIr,
    owner_path: &[String],
) -> Option<&'a proofoven_ir::schemes::SchemeInfo> {
    let owner = owner_path.join(".");
    if let Some(s) = ir
        .schemes
        .iter()
        .find(|s| s.qualified_name == owner || s.name == owner)
    {
        return Some(s);
    }
    let suffix = format!(".{owner}");
    let mut matches = ir
        .schemes
        .iter()
        .filter(|s| s.qualified_name.ends_with(&suffix) || s.name == owner);
    let first = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    Some(first)
}

pub(crate) fn bake_scheme_call<'a>(
    callee: &Expr,
    ir: &'a TypedIr,
) -> Option<(&'a proofoven_ir::schemes::SchemeInfo, Option<String>)> {
    let (owner_path, method) = bake_callee_owner_method(callee)?;
    let scheme = bake_find_scheme(ir, &owner_path)?;
    Some((scheme, method))
}

pub(crate) fn bake_resolved_primitive_callee(
    callee: &Expr,
) -> Option<(&'static PrimitiveInfo, Option<String>)> {
    let (owner_path, method) = bake_callee_owner_method(callee)?;
    let owner = owner_path.join(".");
    let info = lookup_primitive_or_alias(&owner)?;
    Some((info, method))
}

pub(crate) fn callee_is_strong_aead(callee: &Expr, ir: &TypedIr) -> bool {
    if let Some((scheme, _)) = bake_scheme_call(callee, ir)
        && scheme.is_aead
    {
        return true;
    }
    bake_resolved_primitive_callee(callee).is_some_and(|(info, _)| info.kind == PrimitiveKind::Aead)
}

/// Whether a resolved call is a MAC / signature / KDF / commitment / proof sink
/// whose input hash is security-critical.
pub(crate) fn callee_is_critical_hash_sink(callee: &Expr, ir: &TypedIr) -> bool {
    if let Some((scheme, _)) = bake_scheme_call(callee, ir)
        && matches!(scheme.effective_kind, Some(SchemeKind::MAC | SchemeKind::Sig))
    {
        return true;
    }
    if let Some((info, _)) = bake_resolved_primitive_callee(callee)
        && matches!(
            info.kind,
            PrimitiveKind::Mac
                | PrimitiveKind::Kdf
                | PrimitiveKind::Signature
                | PrimitiveKind::ThresholdSig
                | PrimitiveKind::AdaptorSig
                | PrimitiveKind::Zkp
        )
    {
        return true;
    }
    false
}

pub(crate) fn bake_call_arg_slot_names(
    callee: &Expr,
    args: &[proofoven_syntax::CallArg],
) -> Vec<Option<String>> {
    let spec_params = bake_callee_owner_method(callee).and_then(|(owner, method)| {
        let method = method?;
        let owner_join = owner.join(".");
        let full = format!("{owner_join}.{method}");
        proofoven_ir::stdlib_api::lookup_arg_order(&full)
            .or_else(|| {
                let leaf_owner = owner.last()?;
                proofoven_ir::stdlib_api::lookup_arg_order(&format!("{leaf_owner}.{method}"))
            })
            .map(|spec| spec.params)
    });
    args.iter()
        .enumerate()
        .map(|(i, a)| {
            if let Some(n) = &a.name {
                Some(n.clone())
            } else {
                spec_params.and_then(|p| p.get(i)).map(|s| (*s).to_string())
            }
        })
        .collect()
}

pub(crate) fn bake_aead_key_arg_indices(
    callee: &Expr,
    args: &[proofoven_syntax::CallArg],
    ir: &TypedIr,
) -> Vec<usize> {
    let names = bake_call_arg_slot_names(callee, args);
    let mut out = Vec::new();
    for (i, name) in names.iter().enumerate() {
        if name
            .as_deref()
            .is_some_and(|n| matches!(n, "key" | "k" | "sk"))
        {
            out.push(i);
        }
    }
    if out.is_empty()
        && let Some((scheme, _)) = bake_scheme_call(callee, ir)
        && let Some(key_name) = scheme.roles.as_ref().and_then(|r| r.key.as_deref())
    {
        for (i, name) in names.iter().enumerate() {
            if name.as_deref() == Some(key_name)
                || args.get(i).and_then(|a| a.name.as_deref()) == Some(key_name)
            {
                out.push(i);
            }
        }
    }
    if out.is_empty() && !args.is_empty() {
        out.push(0);
    }
    out
}

pub(crate) fn expr_references_broken_primitive_bake(expr: &Expr, prim_name: &str) -> bool {
    match expr {
        Expr::Ident(name) => lookup_primitive_or_alias(name).is_some_and(|info| info.name == prim_name),
        Expr::Field { base, .. } => {
            if let Some(path) = bake_expr_dotted_path(expr)
                && let Some(info) = lookup_primitive_or_alias(&path.join("."))
                && info.name == prim_name
            {
                return true;
            }
            expr_references_broken_primitive_bake(&base.node, prim_name)
        }
        Expr::Index { base, index } => {
            if let Some(base_path) = bake_expr_dotted_path(&base.node)
                && base_path.first().map(String::as_str) == Some("std")
                && let Expr::Str(key) = &index.node
                && lookup_primitive_or_alias(key).is_some_and(|info| info.name == prim_name)
            {
                return true;
            }
            expr_references_broken_primitive_bake(&base.node, prim_name)
                || expr_references_broken_primitive_bake(&index.node, prim_name)
        }
        Expr::Call { callee, using, args } => {
            expr_references_broken_primitive_bake(&callee.node, prim_name)
                || using.iter().any(|(_, e)| expr_references_broken_primitive_bake(&e.node, prim_name))
                || args.iter().any(|a| expr_references_broken_primitive_bake(&a.value.node, prim_name))
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) | Expr::Prob(expr) => {
            expr_references_broken_primitive_bake(&expr.node, prim_name)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_references_broken_primitive_bake(&lhs.node, prim_name)
                || expr_references_broken_primitive_bake(&rhs.node, prim_name)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| expr_references_broken_primitive_bake(&x.node, prim_name))
        }
        Expr::Map(pairs) => pairs.iter().any(|(k, v)| {
            expr_references_broken_primitive_bake(&k.node, prim_name)
                || expr_references_broken_primitive_bake(&v.node, prim_name)
        }),
        Expr::Slice {
            base, start, end, ..
        } => {
            expr_references_broken_primitive_bake(&base.node, prim_name)
                || start.as_ref().is_some_and(|s| expr_references_broken_primitive_bake(&s.node, prim_name))
                || end.as_ref().is_some_and(|e| expr_references_broken_primitive_bake(&e.node, prim_name))
        }
        Expr::Range { start, end, .. } => {
            expr_references_broken_primitive_bake(&start.node, prim_name)
                || expr_references_broken_primitive_bake(&end.node, prim_name)
        }
        Expr::ListComp { elem, iter, filter, .. } | Expr::SetComp { elem, iter, filter, .. } => {
            expr_references_broken_primitive_bake(&elem.node, prim_name)
                || expr_references_broken_primitive_bake(&iter.node, prim_name)
                || filter.as_ref().is_some_and(|f| expr_references_broken_primitive_bake(&f.node, prim_name))
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
            expr_references_broken_primitive_bake(&e.node, prim_name)
        }
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => {
            stmts.iter().any(|s| stmt_references_broken_primitive_bake(&s.node, prim_name))
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            expr_references_broken_primitive_bake(&cond.node, prim_name)
                || expr_references_broken_primitive_bake(&then_expr.node, prim_name)
                || expr_references_broken_primitive_bake(&else_expr.node, prim_name)
        }
        _ => false,
    }
}

pub(crate) fn stmt_references_broken_primitive_bake(stmt: &Stmt, prim_name: &str) -> bool {
    match stmt {
        Stmt::Assign { value, .. } => expr_references_broken_primitive_bake(&value.node, prim_name),
        Stmt::Sample { dist, .. } => expr_references_broken_primitive_bake(&dist.node, prim_name),
        Stmt::Recv { source, .. } => expr_references_broken_primitive_bake(&source.node, prim_name),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            expr_references_broken_primitive_bake(&cond.node, prim_name)
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            xs.iter().any(|e| expr_references_broken_primitive_bake(&e.node, prim_name))
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            expr_references_broken_primitive_bake(&e.node, prim_name)
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            expr_references_broken_primitive_bake(&msg.node, prim_name)
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            args.iter().any(|a| expr_references_broken_primitive_bake(&a.value.node, prim_name))
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            expr_references_broken_primitive_bake(&e.node, prim_name)
        }
        Stmt::For { iter, body, .. } => {
            expr_references_broken_primitive_bake(&iter.node, prim_name)
                || body.iter().any(|s| stmt_references_broken_primitive_bake(&s.node, prim_name))
        }
        Stmt::While { cond, body, .. } => {
            expr_references_broken_primitive_bake(&cond.node, prim_name)
                || body.iter().any(|s| stmt_references_broken_primitive_bake(&s.node, prim_name))
        }
        Stmt::Loop { body } => body.iter().any(|s| stmt_references_broken_primitive_bake(&s.node, prim_name)),
        Stmt::If { cond, then_branch, else_branch } => {
            expr_references_broken_primitive_bake(&cond.node, prim_name)
                || then_branch.iter().any(|s| stmt_references_broken_primitive_bake(&s.node, prim_name))
                || else_branch.as_ref().is_some_and(|eb| {
                    eb.iter().any(|s| stmt_references_broken_primitive_bake(&s.node, prim_name))
                })
        }
        Stmt::Match { scrutinee, arms } => {
            expr_references_broken_primitive_bake(&scrutinee.node, prim_name)
                || arms.iter().any(|(_, body)| {
                    body.iter().any(|s| stmt_references_broken_primitive_bake(&s.node, prim_name))
                })
        }
        _ => false,
    }
}

pub(crate) fn expr_uses_prim_or_vars_bake(
    expr: &Expr,
    prim_name: &str,
    hash_vars: &BTreeSet<String>,
    prim_fns: &BTreeSet<String>,
) -> bool {
    if expr_references_broken_primitive_bake(expr, prim_name) {
        return true;
    }
    let mut ids = BTreeSet::new();
    crate::legacy_flow::collect_expr_idents_bake(expr, &mut ids);
    if ids.iter().any(|id| hash_vars.contains(id)) {
        return true;
    }
    if !prim_fns.is_empty() {
        let mut called = BTreeSet::new();
        crate::legacy_reach::collect_called_fn_names_expr(expr, &mut called);
        if called.iter().any(|c| prim_fns.contains(c)) {
            return true;
        }
    }
    false
}

/// Whether `expr` exposes a broken hash value (directly, via `hash_vars`, or via
/// a hash-returning helper in `prim_fns`) outside a non-key slot of a strong AEAD call.
pub(crate) fn expr_exposes_broken_hash_bake(
    expr: &Expr,
    prim_name: &str,
    hash_vars: &BTreeSet<String>,
    prim_fns: &BTreeSet<String>,
    ir: &TypedIr,
) -> bool {
    match expr {
        Expr::Call {
            callee,
            using,
            args,
        } if callee_is_strong_aead(&callee.node, ir) => {
            for idx in bake_aead_key_arg_indices(&callee.node, args, ir) {
                if let Some(arg) = args.get(idx)
                    && expr_exposes_broken_hash_bake(
                        &arg.value.node,
                        prim_name,
                        hash_vars,
                        prim_fns,
                        ir,
                    )
                {
                    return true;
                }
            }
            using.iter().any(|(_, e)| {
                expr_exposes_broken_hash_bake(&e.node, prim_name, hash_vars, prim_fns, ir)
            })
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => xs.iter().any(|x| {
            expr_exposes_broken_hash_bake(&x.node, prim_name, hash_vars, prim_fns, ir)
        }),
        _ => expr_uses_prim_or_vars_bake(expr, prim_name, hash_vars, prim_fns),
    }
}

pub(crate) fn expr_has_critical_hash_call_bake(
    expr: &Expr,
    prim_name: &str,
    hash_vars: &BTreeSet<String>,
    prim_fns: &BTreeSet<String>,
    ir: &TypedIr,
) -> bool {
    match expr {
        Expr::Call { callee, using, args } => {
            if callee_is_strong_aead(&callee.node, ir) {
                for idx in bake_aead_key_arg_indices(&callee.node, args, ir) {
                    if let Some(arg) = args.get(idx)
                        && expr_uses_prim_or_vars_bake(
                            &arg.value.node,
                            prim_name,
                            hash_vars,
                            prim_fns,
                        )
                    {
                        return true;
                    }
                }
            } else if callee_is_critical_hash_sink(&callee.node, ir)
                && args.iter().any(|a| {
                    expr_uses_prim_or_vars_bake(&a.value.node, prim_name, hash_vars, prim_fns)
                })
            {
                return true;
            }
            expr_has_critical_hash_call_bake(&callee.node, prim_name, hash_vars, prim_fns, ir)
                || using.iter().any(|(_, e)| {
                    expr_has_critical_hash_call_bake(&e.node, prim_name, hash_vars, prim_fns, ir)
                })
                || args.iter().any(|a| {
                    expr_has_critical_hash_call_bake(&a.value.node, prim_name, hash_vars, prim_fns, ir)
                })
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) | Expr::Prob(expr) => {
            expr_has_critical_hash_call_bake(&expr.node, prim_name, hash_vars, prim_fns, ir)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_has_critical_hash_call_bake(&lhs.node, prim_name, hash_vars, prim_fns, ir)
                || expr_has_critical_hash_call_bake(&rhs.node, prim_name, hash_vars, prim_fns, ir)
        }
        Expr::Index { base, index } => {
            expr_has_critical_hash_call_bake(&base.node, prim_name, hash_vars, prim_fns, ir)
                || expr_has_critical_hash_call_bake(&index.node, prim_name, hash_vars, prim_fns, ir)
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            expr_has_critical_hash_call_bake(&base.node, prim_name, hash_vars, prim_fns, ir)
                || start.as_ref().is_some_and(|s| {
                    expr_has_critical_hash_call_bake(&s.node, prim_name, hash_vars, prim_fns, ir)
                })
                || end.as_ref().is_some_and(|e| {
                    expr_has_critical_hash_call_bake(&e.node, prim_name, hash_vars, prim_fns, ir)
                })
        }
        Expr::Range { start, end, .. } => {
            expr_has_critical_hash_call_bake(&start.node, prim_name, hash_vars, prim_fns, ir)
                || expr_has_critical_hash_call_bake(&end.node, prim_name, hash_vars, prim_fns, ir)
        }
        Expr::Field { base, .. } => {
            expr_has_critical_hash_call_bake(&base.node, prim_name, hash_vars, prim_fns, ir)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => xs.iter().any(|x| {
            expr_has_critical_hash_call_bake(&x.node, prim_name, hash_vars, prim_fns, ir)
        }),
        Expr::Map(pairs) => pairs.iter().any(|(k, v)| {
            expr_has_critical_hash_call_bake(&k.node, prim_name, hash_vars, prim_fns, ir)
                || expr_has_critical_hash_call_bake(&v.node, prim_name, hash_vars, prim_fns, ir)
        }),
        Expr::ListComp { elem, iter, filter, .. } | Expr::SetComp { elem, iter, filter, .. } => {
            expr_has_critical_hash_call_bake(&elem.node, prim_name, hash_vars, prim_fns, ir)
                || expr_has_critical_hash_call_bake(&iter.node, prim_name, hash_vars, prim_fns, ir)
                || filter.as_ref().is_some_and(|f| {
                    expr_has_critical_hash_call_bake(&f.node, prim_name, hash_vars, prim_fns, ir)
                })
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
            expr_has_critical_hash_call_bake(&e.node, prim_name, hash_vars, prim_fns, ir)
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            expr_has_critical_hash_call_bake(&cond.node, prim_name, hash_vars, prim_fns, ir)
                || expr_has_critical_hash_call_bake(
                    &then_expr.node,
                    prim_name,
                    hash_vars,
                    prim_fns,
                    ir,
                )
                || expr_has_critical_hash_call_bake(
                    &else_expr.node,
                    prim_name,
                    hash_vars,
                    prim_fns,
                    ir,
                )
        }
        _ => false,
    }
}

pub(crate) fn expr_contains_strong_aead_call(expr: &Expr, ir: &TypedIr) -> bool {
    match expr {
        Expr::Call { callee, using, args } => {
            callee_is_strong_aead(&callee.node, ir)
                || expr_contains_strong_aead_call(&callee.node, ir)
                || using.iter().any(|(_, e)| expr_contains_strong_aead_call(&e.node, ir))
                || args.iter().any(|a| expr_contains_strong_aead_call(&a.value.node, ir))
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) | Expr::Prob(expr) => {
            expr_contains_strong_aead_call(&expr.node, ir)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_contains_strong_aead_call(&lhs.node, ir)
                || expr_contains_strong_aead_call(&rhs.node, ir)
        }
        Expr::Index { base, index } => {
            expr_contains_strong_aead_call(&base.node, ir)
                || expr_contains_strong_aead_call(&index.node, ir)
        }
        Expr::Field { base, .. } => expr_contains_strong_aead_call(&base.node, ir),
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| expr_contains_strong_aead_call(&x.node, ir))
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            expr_contains_strong_aead_call(&cond.node, ir)
                || expr_contains_strong_aead_call(&then_expr.node, ir)
                || expr_contains_strong_aead_call(&else_expr.node, ir)
        }
        _ => false,
    }
}
