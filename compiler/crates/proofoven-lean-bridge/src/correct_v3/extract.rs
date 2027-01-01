//! Scheme AST lookup, helper collection, domain conversion, and S-box inversion.

use super::shapes::{shape_from_type_expr, HelperFn, LowerShape};
use proofoven_certcheck::core_v3_correct::{CDomain, CExpr};
use proofoven_ir::invert::FnDecl;
use proofoven_ir::schemes::SchemeInfo;
use proofoven_ir::type_canon::CanonType;
use proofoven_syntax::{Expr, Spanned, Stmt, TopDecl, UnaryOp};
use std::collections::BTreeMap;

pub(super) fn find_scheme_body<'a>(
    items: &'a [Spanned<TopDecl>],
    module_path: &mut Vec<String>,
    qualified: &str,
) -> Option<&'a [Spanned<TopDecl>]> {
    for item in items {
        match &item.node {
            TopDecl::Module { name, body, .. } => {
                module_path.push(name.clone());
                if let Some(found) = find_scheme_body(body, module_path, qualified) {
                    return Some(found);
                }
                module_path.pop();
            }
            TopDecl::Scheme { name, body, .. } => {
                let q = if module_path.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", module_path.join("."))
                };
                if q == qualified {
                    return Some(body.as_slice());
                }
            }
            _ => {}
        }
    }
    None
}

fn collect_direct_fns(items: &[Spanned<TopDecl>], out: &mut BTreeMap<String, HelperFn>) {
    for item in items {
        if let TopDecl::Fn {
            name,
            params,
            ret,
            body,
            ..
        } = &item.node
        {
            let mut param_shapes = BTreeMap::new();
            for p in params {
                let sh = p
                    .ty
                    .as_ref()
                    .map(shape_from_type_expr)
                    .unwrap_or(LowerShape::Scalar);
                param_shapes.insert(p.name.clone(), sh);
            }
            let ret_shape = ret
                .as_ref()
                .map(shape_from_type_expr)
                .unwrap_or(LowerShape::Scalar);
            out.insert(
                name.clone(),
                HelperFn {
                    params: params.iter().map(|p| p.name.clone()).collect(),
                    param_shapes,
                    ret_shape,
                    body: body.clone(),
                },
            );
        }
    }
}

/// AUD-COR-39: Collect helper `fn` declarations strictly in lexical scope of the
/// target scheme (root -> enclosing module chain -> target scheme body), never
/// leaking or overwriting from sibling schemes, other modules, or `impl`/`assumption` blocks.
pub(super) fn collect_helpers_for_scheme(
    items: &[Spanned<TopDecl>],
    module_path: &mut Vec<String>,
    qualified: &str,
    out: &mut BTreeMap<String, HelperFn>,
) -> bool {
    // Check if the target scheme lives directly inside `items` or a child module.
    for item in items {
        match &item.node {
            TopDecl::Scheme { name, body, .. } => {
                let q = if module_path.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", module_path.join("."))
                };
                if q == qualified {
                    // Enclosing scope's direct `fn`s first, then scheme-local `fn`s override.
                    collect_direct_fns(items, out);
                    collect_direct_fns(body, out);
                    return true;
                }
            }
            TopDecl::Module { name, body, .. } => {
                module_path.push(name.clone());
                let mut inner_helpers = BTreeMap::new();
                if collect_helpers_for_scheme(body, module_path, qualified, &mut inner_helpers) {
                    // Enclosing scope first, then inner module + scheme override.
                    collect_direct_fns(items, out);
                    out.extend(inner_helpers);
                    module_path.pop();
                    return true;
                }
                module_path.pop();
            }
            _ => {}
        }
    }
    false
}

pub(super) fn explicit_bit_width(c: &CanonType) -> Option<u64> {
    match c {
        CanonType::Byte => Some(8),
        CanonType::Bits(Some(w)) | CanonType::Word(Some(w)) => Some(*w as u64),
        _ => None,
    }
}

pub(super) fn explicit_elem_bit_width(c: &CanonType) -> Option<u64> {
    match c {
        CanonType::Bytes => Some(8),
        CanonType::Array(elem, _) => explicit_bit_width(elem),
        _ => None,
    }
}

/// Return `true` iff `e` is structurally guaranteed to evaluate to a value `< bound`
/// without relying on unreduced `Nat` overflow (`AUD-COR-43`).
pub(super) fn cexpr_guaranteed_lt_bound(e: &CExpr, bound: u64, key_bound: Option<u64>, msg_bound: Option<u64>) -> bool {
    match e {
        CExpr::NatLit(n) => *n < bound,
        CExpr::Var(name) => match name.as_str() {
            "k" => key_bound.is_some_and(|kb| kb <= bound),
            "m" => msg_bound.is_some_and(|mb| mb <= bound),
            _ => false,
        },
        CExpr::Mod(_, m) => matches!(m.as_ref(), CExpr::NatLit(q) if *q > 0 && *q <= bound),
        CExpr::ModAdd(_, _, q) | CExpr::ModSub(_, _, q) => *q > 0 && *q <= bound,
        CExpr::BitAnd(a, b) => {
            cexpr_guaranteed_lt_bound(a, bound, key_bound, msg_bound)
                || cexpr_guaranteed_lt_bound(b, bound, key_bound, msg_bound)
        }
        CExpr::Xor(a, b) | CExpr::BitOr(a, b) => {
            bound.is_power_of_two()
                && cexpr_guaranteed_lt_bound(a, bound, key_bound, msg_bound)
                && cexpr_guaranteed_lt_bound(b, bound, key_bound, msg_bound)
        }
        CExpr::Ite(_, t, f) => {
            cexpr_guaranteed_lt_bound(t, bound, key_bound, msg_bound)
                && cexpr_guaranteed_lt_bound(f, bound, key_bound, msg_bound)
        }
        _ => false,
    }
}

pub(super) fn cexpr_contains_raw_sub(e: &CExpr) -> bool {
    match e {
        CExpr::Sub(_, _) => true,
        CExpr::Var(_) | CExpr::NatLit(_) | CExpr::BoolLit(_) | CExpr::ListNil | CExpr::NatList(_) | CExpr::Err => false,
        CExpr::Fst(a) | CExpr::Snd(a) | CExpr::Len(a) | CExpr::BNot(a) | CExpr::ReverseList(a) => {
            cexpr_contains_raw_sub(a)
        }
        CExpr::Pair(a, b)
        | CExpr::ListCons(a, b)
        | CExpr::Index(a, b)
        | CExpr::Add(a, b)
        | CExpr::Mul(a, b)
        | CExpr::Mod(a, b)
        | CExpr::Xor(a, b)
        | CExpr::BitAnd(a, b)
        | CExpr::BitOr(a, b)
        | CExpr::Shl(a, b)
        | CExpr::Shr(a, b)
        | CExpr::Eq(a, b)
        | CExpr::Lt(a, b)
        | CExpr::Le(a, b)
        | CExpr::BAnd(a, b)
        | CExpr::BOr(a, b)
        | CExpr::ModAdd(a, b, _)
        | CExpr::ModSub(a, b, _) => cexpr_contains_raw_sub(a) || cexpr_contains_raw_sub(b),
        CExpr::Ite(c, t, f) => {
            cexpr_contains_raw_sub(c) || cexpr_contains_raw_sub(t) || cexpr_contains_raw_sub(f)
        }
        CExpr::LetIn { value, body, .. } => {
            cexpr_contains_raw_sub(value) || cexpr_contains_raw_sub(body)
        }
        CExpr::MapList { list, body, .. } | CExpr::MapRange { bound: list, body, .. } => {
            cexpr_contains_raw_sub(list) || cexpr_contains_raw_sub(body)
        }
        CExpr::ZipMap { list_a, list_b, body, .. } => {
            cexpr_contains_raw_sub(list_a)
                || cexpr_contains_raw_sub(list_b)
                || cexpr_contains_raw_sub(body)
        }
        CExpr::RotList { list, amount, .. } => {
            cexpr_contains_raw_sub(list) || cexpr_contains_raw_sub(amount)
        }
    }
}

pub(super) fn cexpr_contains_xor(e: &CExpr) -> bool {
    match e {
        CExpr::Xor(_, _) => true,
        CExpr::Var(_) | CExpr::NatLit(_) | CExpr::BoolLit(_) | CExpr::ListNil | CExpr::NatList(_) | CExpr::Err => false,
        CExpr::Fst(a) | CExpr::Snd(a) | CExpr::Len(a) | CExpr::BNot(a) | CExpr::ReverseList(a) => cexpr_contains_xor(a),
        CExpr::Pair(a, b)
        | CExpr::ListCons(a, b)
        | CExpr::Index(a, b)
        | CExpr::Add(a, b)
        | CExpr::Sub(a, b)
        | CExpr::Mul(a, b)
        | CExpr::Mod(a, b)
        | CExpr::BitAnd(a, b)
        | CExpr::BitOr(a, b)
        | CExpr::Shl(a, b)
        | CExpr::Shr(a, b)
        | CExpr::Eq(a, b)
        | CExpr::Lt(a, b)
        | CExpr::Le(a, b)
        | CExpr::BAnd(a, b)
        | CExpr::BOr(a, b)
        | CExpr::ModAdd(a, b, _)
        | CExpr::ModSub(a, b, _) => cexpr_contains_xor(a) || cexpr_contains_xor(b),
        CExpr::Ite(c, t, f) => cexpr_contains_xor(c) || cexpr_contains_xor(t) || cexpr_contains_xor(f),
        CExpr::LetIn { value, body, .. } => cexpr_contains_xor(value) || cexpr_contains_xor(body),
        CExpr::MapList { list, body, .. } | CExpr::MapRange { bound: list, body, .. } => {
            cexpr_contains_xor(list) || cexpr_contains_xor(body)
        }
        CExpr::ZipMap { list_a, list_b, body, .. } => {
            cexpr_contains_xor(list_a) || cexpr_contains_xor(list_b) || cexpr_contains_xor(body)
        }
        CExpr::RotList { list, amount, .. } => cexpr_contains_xor(list) || cexpr_contains_xor(amount),
    }
}

pub(super) fn canon_to_domain(c: &CanonType) -> Result<CDomain, String> {
    match c {
        CanonType::Byte | CanonType::Bits(Some(8)) => Ok(CDomain::Nat(256)),
        CanonType::Bits(Some(0)) | CanonType::Word(Some(0)) => {
            Err("zero-width bitvector domain unsupported in Core correctness".to_string())
        }
        CanonType::Bits(Some(w)) if *w > 0 && *w <= 63 => Ok(CDomain::Nat(1u64 << *w)),
        CanonType::Word(Some(w)) if *w > 0 && *w <= 63 => Ok(CDomain::Nat(1u64 << *w)),
        CanonType::Bool => Ok(CDomain::Bool),
        CanonType::ZMod(proofoven_ir::type_canon::ModSpec::Const(0))
        | CanonType::Field(proofoven_ir::type_canon::ModSpec::Const(0)) => {
            Err("zero-modulus ring/field domain unsupported in Core correctness".to_string())
        }
        CanonType::ZMod(proofoven_ir::type_canon::ModSpec::Const(q))
        | CanonType::Field(proofoven_ir::type_canon::ModSpec::Const(q))
            if *q > 0 && *q <= u64::MAX as u128 =>
        {
            Ok(CDomain::Nat(*q as u64))
        }
        CanonType::Array(elem, Some(len)) => {
            let ed = canon_to_domain(elem)?;
            let len = u64::try_from(*len).map_err(|_| "array length overflow".to_string())?;
            Ok(CDomain::ListOf(Box::new(ed), Some(len)))
        }
        CanonType::Array(elem, None) => Ok(CDomain::ListOf(
            Box::new(canon_to_domain(elem)?),
            None,
        )),
        CanonType::Bytes => Ok(CDomain::ListOf(Box::new(CDomain::Nat(256)), None)),
        CanonType::Tuple(ts) => match ts.as_slice() {
            [one] => canon_to_domain(one),
            [a, b] => Ok(CDomain::Pair(
                Box::new(canon_to_domain(a)?),
                Box::new(canon_to_domain(b)?),
            )),
            _ => Err(format!("tuple domain `{c}` unsupported in Core correctness")),
        },
        CanonType::Int | CanonType::Nat | CanonType::Any => Ok(CDomain::AnyNat),
        CanonType::Bits(_) | CanonType::Word(_) => Ok(CDomain::AnyNat),
        other => Err(format!("type `{other}` has no supported Core correctness domain")),
    }
}

pub(super) fn is_key_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    matches!(
        low.as_str(),
        "k" | "key" | "sym_key" | "secret_key" | "enc_key" | "sk"
    ) || low.ends_with("_key")
        || low.ends_with("key")
}

pub(super) fn fn_decl<'a>(
    body: &'a [Spanned<TopDecl>],
    name: &str,
) -> Option<(Vec<String>, &'a [Spanned<Stmt>])> {
    body.iter().find_map(|d| match &d.node {
        TopDecl::Fn {
            name: fn_name,
            params,
            body: fn_body,
            ..
        } if fn_name == name => Some((
            params.iter().map(|p| p.name.clone()).collect(),
            fn_body.as_slice(),
        )),
        _ => None,
    })
}

pub(super) fn method_role<'a>(scheme: &'a SchemeInfo, role: &str) -> Option<&'a proofoven_ir::schemes::SchemeMethodInfo> {
    scheme.methods.iter().find(|m| {
        m.role_key.as_deref() == Some(role)
            || proofoven_ir::schemes::canonical_method_role(&m.name) == Some(role)
    })
}

pub(super) fn find_scheme_alias<'a>(
    body: &'a [Spanned<TopDecl>],
    name: &str,
) -> Option<&'a Spanned<Expr>> {
    body.iter().find_map(|d| match &d.node {
        TopDecl::SchemeAlias {
            name: alias_name,
            value,
            ..
        } if alias_name == name => Some(value),
        _ => None,
    })
}

pub(super) fn find_fn_decl_full<'a>(
    body: &'a [Spanned<TopDecl>],
    name: &str,
) -> Option<FnDecl> {
    body.iter().find_map(|d| match &d.node {
        TopDecl::Fn {
            attrs,
            name: fn_name,
            params,
            ret,
            body: fn_body,
            ..
        } if fn_name == name => Some(FnDecl::from_top_decl(
            fn_name,
            attrs,
            params,
            ret.as_ref(),
            fn_body,
        )),
        _ => None,
    })
}

pub(super) fn alias_inverse_target(value: &Expr) -> Option<String> {
    match value {
        Expr::Unary {
            op: UnaryOp::Inv,
            expr: inner,
        } => match &inner.node {
            Expr::Ident(n) => Some(n.clone()),
            _ => None,
        },
        Expr::Call { callee, args, .. } => {
            if matches!(&callee.node, Expr::Ident(n) if n == "inv")
                && args.len() == 1
                && args[0].name.is_none()
            {
                match &args[0].value.node {
                    Expr::Ident(n) => Some(n.clone()),
                    _ => None,
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn invert_sbox_table(table: &[u64]) -> Result<Vec<u64>, String> {
    if table.is_empty() || table.len() > 65_536 {
        return Err("sbox table length unsupported by derived kernel".to_string());
    }
    let n = table.len() as u64;
    let mut inv = vec![u64::MAX; table.len()];
    for (i, &v) in table.iter().enumerate() {
        if v >= n {
            return Err(format!("sbox table value {v} out of range {n}"));
        }
        if inv[v as usize] != u64::MAX {
            return Err("sbox table is not injective".to_string());
        }
        inv[v as usize] = i as u64;
    }
    Ok(inv)
}
