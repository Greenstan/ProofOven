//! Numeric expression evaluation, type bit-width resolution, and distribution entropy.

use std::collections::BTreeSet;

use proofoven_syntax::{BinOp, Expr, TypeArg, TypeExpr};

use crate::bound_algebra::format_expr_compact;
use crate::estimator::eval_numeric_str;

use super::{NumericEnv, TypeAliasEnv};

pub(crate) fn eval_expr_numeric(expr: &Expr, env: &NumericEnv) -> Option<f64> {
    match expr {
        Expr::Int(n) => Some(*n as f64),
        Expr::BigInt(s) => s.trim().parse::<f64>().ok(),
        Expr::Float(x) => Some(*x),
        Expr::Ident(id) => env.get(id).copied(),
        Expr::Unary { expr, .. } => eval_expr_numeric(&expr.node, env).map(|v| -v),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_expr_numeric(&lhs.node, env)?;
            let r = eval_expr_numeric(&rhs.node, env)?;
            match op {
                BinOp::Add => Some(l + r),
                BinOp::Sub => Some(l - r),
                BinOp::Mul => Some(l * r),
                BinOp::Div if r.abs() > 1e-12 => Some(l / r),
                BinOp::Pow => Some(l.powf(r)),
                BinOp::Mod if r.abs() > 1e-12 => Some(l % r),
                BinOp::Shl => Some(l * (2.0_f64).powf(r)),
                BinOp::Shr => Some(l / (2.0_f64).powf(r)),
                _ => None,
            }
        }
        _ => eval_numeric_str(&format_expr_compact(expr)),
    }
}


pub(crate) fn type_arg_numeric(arg: &TypeArg, env: &NumericEnv) -> Option<f64> {
    match arg {
        TypeArg::Expr(e) => eval_expr_numeric(&e.node, env),
        TypeArg::Type(TypeExpr::Named { path, .. }) if path.len() == 1 => {
            let name = &path[0];
            name.parse::<f64>()
                .ok()
                .or_else(|| env.get(name).copied())
        }
        TypeArg::Named { value, .. } => type_arg_numeric(value, env),
        _ => None,
    }
}

#[allow(dead_code)]
pub(crate) fn eval_type_bits(ty: &TypeExpr, env: &NumericEnv) -> Option<f64> {
    eval_type_bits_with_aliases(ty, env, &TypeAliasEnv::new())
}

pub(crate) fn eval_type_bits_with_aliases(
    ty: &TypeExpr,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
) -> Option<f64> {
    let mut visited = BTreeSet::new();
    eval_type_bits_inner(ty, env, aliases, &mut visited)
}

fn lookup_type_alias<'a>(path: &[String], aliases: &'a TypeAliasEnv) -> Option<(String, &'a TypeExpr)> {
    let joined = path.join(".");
    if let Some(t) = aliases.get(&joined) {
        return Some((joined, t));
    }
    if let Some(last) = path.last() {
        if let Some(t) = aliases.get(last) {
            return Some((last.clone(), t));
        }
        let norm = proofoven_ir::assumptions::normalize_ident_key(last);
        if let Some((k, t)) = aliases
            .iter()
            .find(|(k, _)| proofoven_ir::assumptions::normalize_ident_key(k) == norm)
        {
            return Some((k.clone(), t));
        }
    }
    let norm_joined = proofoven_ir::assumptions::normalize_ident_key(&joined);
    aliases
        .iter()
        .find(|(k, _)| proofoven_ir::assumptions::normalize_ident_key(k) == norm_joined)
        .map(|(k, t)| (k.clone(), t))
}

fn eval_type_bits_inner(
    ty: &TypeExpr,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    visited: &mut BTreeSet<String>,
) -> Option<f64> {
    match ty {
        TypeExpr::Bits(Some(e)) => eval_expr_numeric(&e.node, env),
        TypeExpr::Bits(None) => None,
        TypeExpr::Word(e) => eval_expr_numeric(&e.node, env),
        TypeExpr::Array { elem, len } => {
            let l = len.as_ref().and_then(|e| eval_expr_numeric(&e.node, env))?;
            let eb = eval_type_bits_inner(elem, env, aliases, visited)?;
            Some(l * eb)
        }
        TypeExpr::Tuple(ts) => {
            if ts.is_empty() {
                return Some(0.0);
            }
            let mut sum = 0.0;
            for t in ts {
                sum += eval_type_bits_inner(t, env, aliases, visited)?;
            }
            Some(sum)
        }
        TypeExpr::Named { path, args } => {
            let last_raw = path.last()?;
            let last = proofoven_ir::assumptions::normalize_ident_key(last_raw);
            match last.as_str() {
                "bool" => Some(1.0),
                "byte" | "u8" => Some(8.0),
                "u16" => Some(16.0),
                "u32" => Some(32.0),
                "u64" => Some(64.0),
                "word" => type_arg_numeric(args.first()?, env),
                "bits" | "bitvec" => type_arg_numeric(args.first()?, env),
                "bytes" => type_arg_numeric(args.first()?, env).map(|n| 8.0 * n),
                "z" => {
                    let q = type_arg_numeric(args.first()?, env)?;
                    if q.is_finite() && q >= 0.0 {
                        Some(if q <= 1.0 { 0.0 } else { q.log2() })
                    } else {
                        None
                    }
                }
                _ => {
                    if let Some((alias_key, target)) = lookup_type_alias(path, aliases) {
                        if !visited.insert(alias_key.clone()) {
                            return None;
                        }
                        let res = eval_type_bits_inner(target, env, aliases, visited);
                        visited.remove(&alias_key);
                        return res;
                    }
                    if let Some(suffix) = last.strip_prefix("z") {
                        if !suffix.is_empty() {
                            if let Ok(q) = suffix.parse::<f64>() {
                                if q.is_finite() && q >= 0.0 {
                                    return Some(if q <= 1.0 { 0.0 } else { q.log2() });
                                }
                            }
                            if let Some(q) = env.get(suffix) {
                                if q.is_finite() && *q >= 0.0 {
                                    return Some(if *q <= 1.0 { 0.0 } else { q.log2() });
                                }
                            }
                        }
                    }
                    None
                }
            }
        }
        TypeExpr::Fn { .. } | TypeExpr::Circuit { .. } | TypeExpr::Share { .. } => None,
    }
}

pub(crate) fn is_key_param_name(name: &str) -> bool {
    let norm = proofoven_ir::assumptions::normalize_ident_key(name);
    matches!(
        norm.as_str(),
        "key" | "k" | "sk" | "secret" | "secretkey" | "keybytes" | "keybits" | "seed"
    ) || norm.starts_with("key")
        || norm.ends_with("key")
        || norm.starts_with("sk")
}

pub(super) fn callee_root_name(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(id) => Some(id.clone()),
        Expr::Field { base, field } => {
            let mut s = callee_root_name(&base.node)?;
            s.push('.');
            s.push_str(field);
            Some(s)
        }
        _ => None,
    }
}

fn call_callee_last(expr: &Expr) -> Option<String> {
    let full = callee_root_name(expr)?;
    Some(full.rsplit('.').next().unwrap_or(&full).to_string())
}

/// Entropy bits of a sampling distribution expression such as `Bits(16)`,
/// `Byte`, `Bytes(16)`, `Z_26`, `Z(2^64)`, `0..256`, or `uniform(0..16)`.
pub fn dist_bits(expr: &Expr, env: &NumericEnv) -> Option<f64> {
    match expr {
        Expr::Bits { width, .. } => width.map(|w| w as f64),
        Expr::Int(_) | Expr::BigInt(_) | Expr::Float(_) | Expr::HexBytes(_) => Some(0.0),
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            let lo = eval_expr_numeric(&start.node, env)?;
            let hi = eval_expr_numeric(&end.node, env)?;
            let count = if *inclusive { hi - lo + 1.0 } else { hi - lo };
            if !count.is_finite() {
                None
            } else if count >= 1.0 {
                Some(count.log2())
            } else {
                Some(0.0)
            }
        }
        Expr::Ident(name) => {
            let norm = proofoven_ir::assumptions::normalize_ident_key(name);
            match norm.as_str() {
                "bool" | "bit" => Some(1.0),
                "byte" | "u8" => Some(8.0),
                "u16" => Some(16.0),
                "u32" => Some(32.0),
                "u64" => Some(64.0),
                _ => norm
                    .strip_prefix('z')
                    .filter(|s| !s.is_empty())
                    .and_then(|s| {
                        s.parse::<f64>()
                            .ok()
                            .or_else(|| env.get(s).copied())
                            .or_else(|| {
                                env.iter()
                                    .find(|(k, _)| {
                                        proofoven_ir::assumptions::normalize_ident_key(k) == s
                                    })
                                    .map(|(_, v)| *v)
                            })
                    })
                    .filter(|q| q.is_finite() && *q >= 0.0)
                    .map(|q| if q <= 1.0 { 0.0 } else { q.log2() }),
            }
        }
        Expr::Call { callee, args, .. } => {
            let name = call_callee_last(&callee.node)?;
            let norm = proofoven_ir::assumptions::normalize_ident_key(&name);
            let first_expr = args.first().map(|a| &a.value.node);
            let first = first_expr.and_then(|e| eval_expr_numeric(e, env));
            match norm.as_str() {
                "bits" | "bitvec" | "word" => first,
                "bytes" => first.map(|n| 8.0 * n),
                "z" | "zmod" | "zq" => first
                    .filter(|q| q.is_finite() && *q >= 0.0)
                    .map(|q| if q <= 1.0 { 0.0 } else { q.log2() }),
                "uniform" => match first_expr? {
                    Expr::Range { .. } => dist_bits(first_expr?, env),
                    other => first
                        .filter(|q| q.is_finite() && *q >= 0.0)
                        .map(|q| if q <= 1.0 { 0.0 } else { q.log2() })
                        .or_else(|| dist_bits(other, env)),
                },
                _ => None,
            }
        }
        _ => None,
    }
}

/// Shared distribution entropy resolver for `estimator.rs::sample_dist_key_bits`
/// (`DS:EXT-GW5-98`). Resolves `Z_q` with scoped const `q`, `uniform(2^16)`,
/// `Bits(n)`, `Bytes(n)`, `Byte`, etc.
pub(crate) fn dist_bits_for_estimator(dist: &Expr, env: &NumericEnv) -> Option<f64> {
    dist_bits(dist, env)
}

pub(crate) fn is_symmetric_tuple_key_scheme_kind(kind: &str) -> bool {
    matches!(
        proofoven_ir::assumptions::normalize_ident_key(kind).as_str(),
        "symenc" | "mac" | "aead" | "blockcipher" | "streamcipher" | "prf" | "prp" | "kdf"
    )
}

/// Evaluate secret-key bit length for a `keygen()`/`gen()` return type.
/// For symmetric schemes (`SymEnc`, `MAC`, `AEAD`, `BlockCipher`, `StreamCipher`,
/// `PRF`, `PRP`, `KDF`), tuple components represent parts of a single secret key
/// and are summed (`(Bits(8), Bits(8))` -> `16.0` b; keygen body entropy still
/// catches duplicated/correlated elements). For asymmetric schemes (or unknown kind),
/// returns the minimum evaluable component so `(pk, sk)` and `(sk, pk)` yield `sk`.
#[allow(dead_code)]
pub(crate) fn eval_secret_key_type_bits(
    ty: &TypeExpr,
    scheme_kind: Option<&str>,
    env: &NumericEnv,
) -> Option<f64> {
    eval_secret_key_type_bits_with_aliases(ty, scheme_kind, env, &TypeAliasEnv::new())
}

pub(crate) fn eval_secret_key_type_bits_with_aliases(
    ty: &TypeExpr,
    scheme_kind: Option<&str>,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
) -> Option<f64> {
    let resolved_tuple = match ty {
        TypeExpr::Tuple(ts) => Some(ts),
        TypeExpr::Named { path, .. } => {
            let mut visited = BTreeSet::new();
            let mut out = None;
            if let Some((k, target)) = lookup_type_alias(path, aliases) {
                visited.insert(k);
                let mut cur = target;
                while let TypeExpr::Named { path: np, .. } = cur {
                    if let Some((nk, nt)) = lookup_type_alias(np, aliases) {
                        if !visited.insert(nk) {
                            return None;
                        }
                        cur = nt;
                    } else {
                        break;
                    }
                }
                if let TypeExpr::Tuple(ts) = cur {
                    out = Some(ts);
                }
            }
            out
        }
        _ => None,
    };
    if let Some(ts) = resolved_tuple {
        if scheme_kind.is_some_and(is_symmetric_tuple_key_scheme_kind) {
            if ts.is_empty() {
                return Some(0.0);
            }
            let mut sum = 0.0;
            for t in ts {
                sum += eval_type_bits_with_aliases(t, env, aliases)?;
            }
            return (sum.is_finite() && sum >= 0.0).then_some(sum);
        }
        return ts
            .iter()
            .filter_map(|t| eval_type_bits_with_aliases(t, env, aliases))
            .filter(|b| b.is_finite() && *b >= 0.0)
            .reduce(f64::min);
    }
    eval_type_bits_with_aliases(ty, env, aliases)
}
