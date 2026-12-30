//! Key-space derivation from scheme `keygen`/key parameter types and from
//! theorem-game key samples / keyed primitive calls.

use std::collections::BTreeMap;

use proofoven_ir::primitives::{lookup_primitive_or_alias, PrimitiveInfo, PrimitiveKind};
use proofoven_ir::stdlib_api::{
    canonical_named_param, lookup_arg_order, lookup_arg_order_owner_method, ArgOrderMode,
};
use proofoven_syntax::{BinOp, Expr, Param, Pattern, Spanned, Stmt, TypeArg, TypeExpr};

use crate::bound_algebra::format_expr_compact;
use crate::estimator::eval_numeric_str;

pub type NumericEnv = BTreeMap<String, f64>;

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

pub(crate) fn eval_type_bits(ty: &TypeExpr, env: &NumericEnv) -> Option<f64> {
    match ty {
        TypeExpr::Bits(Some(e)) => eval_expr_numeric(&e.node, env),
        TypeExpr::Bits(None) => None,
        TypeExpr::Word(e) => eval_expr_numeric(&e.node, env),
        TypeExpr::Array { elem, len } => {
            let l = len.as_ref().and_then(|e| eval_expr_numeric(&e.node, env))?;
            let eb = eval_type_bits(elem, env)?;
            Some(l * eb)
        }
        TypeExpr::Tuple(ts) => {
            if ts.is_empty() {
                return Some(0.0);
            }
            let mut sum = 0.0;
            for t in ts {
                sum += eval_type_bits(t, env)?;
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
                    if q > 1.0 {
                        Some(q.log2())
                    } else {
                        None
                    }
                }
                _ => {
                    if let Some(suffix) = last.strip_prefix("z") {
                        if !suffix.is_empty() {
                            if let Ok(q) = suffix.parse::<f64>() {
                                if q > 1.0 {
                                    return Some(q.log2());
                                }
                            }
                            if let Some(q) = env.get(suffix) {
                                if *q > 1.0 {
                                    return Some(q.log2());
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

fn callee_root_name(expr: &Expr) -> Option<String> {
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
                "bool" => Some(1.0),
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
                    .filter(|q| *q > 1.0)
                    .map(|q| q.log2()),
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
                "z" | "zmod" | "zq" => first.filter(|q| *q > 1.0).map(|q| q.log2()),
                "uniform" => match first_expr? {
                    Expr::Range { .. } => dist_bits(first_expr?, env),
                    _ => first.filter(|q| *q >= 1.0).map(|q| q.log2()),
                },
                _ => None,
            }
        }
        _ => None,
    }
}

/// Evaluate secret-key bit length for a `keygen()`/`gen()` return type.
/// For 2-tuples such as `(pk, sk)`, returns the minimum evaluable component
/// so `(Bits(1024), Bits(16))` yields `16.0` (and `(sk, pk)` is equally safe).
pub(crate) fn eval_secret_key_type_bits(
    ty: &TypeExpr,
    _scheme_kind: Option<&str>,
    env: &NumericEnv,
) -> Option<f64> {
    if let TypeExpr::Tuple(ts) = ty {
        return ts
            .iter()
            .filter_map(|t| eval_type_bits(t, env))
            .filter(|b| b.is_finite() && *b >= 0.0)
            .reduce(f64::min);
    }
    eval_type_bits(ty, env)
}

#[derive(Debug, Clone)]
struct EntropyVal {
    bits_upper: f64,
    sources: BTreeMap<String, f64>, // unique independent sampled/param source -> max bits
    expr_key: Option<String>,       // canonical expression string for identical-operand checks
    max_width: Option<f64>,         // static width bound if known (e.g. Slice/Index/Bits)
}

type EntropyEnv = BTreeMap<String, EntropyVal>;

fn combine_sources(s1: &BTreeMap<String, f64>, s2: &BTreeMap<String, f64>) -> BTreeMap<String, f64> {
    let mut out = s1.clone();
    for (k, &v) in s2 {
        out.entry(k.clone())
            .and_modify(|prev| *prev = prev.max(v))
            .or_insert(v);
    }
    out
}

fn sum_sources(s: &BTreeMap<String, f64>) -> f64 {
    s.values()
        .copied()
        .filter(|v| v.is_finite() && *v > 0.0)
        .sum()
}

fn cap_by_width(bits: f64, width: Option<f64>) -> f64 {
    match width {
        Some(w) if w.is_finite() => bits.min(w.max(0.0)),
        _ => bits,
    }
}

fn zero_entropy(expr_key: Option<String>, max_width: Option<f64>) -> EntropyVal {
    EntropyVal {
        bits_upper: 0.0,
        sources: BTreeMap::new(),
        expr_key,
        max_width,
    }
}

fn canonical_expr_key(expr: &Expr) -> String {
    format_expr_compact(expr)
}

fn same_expr_key(
    lhs_raw: &str,
    rhs_raw: &str,
    lhs_val: Option<&EntropyVal>,
    rhs_val: Option<&EntropyVal>,
) -> bool {
    if !lhs_raw.is_empty() && lhs_raw == rhs_raw {
        return true;
    }
    matches!(
        (
            lhs_val.and_then(|v| v.expr_key.as_deref()),
            rhs_val.and_then(|v| v.expr_key.as_deref()),
        ),
        (Some(lk), Some(rk)) if !lk.is_empty() && lk == rk
    )
}

fn merge_entropy_val(a: &EntropyVal, b: &EntropyVal) -> EntropyVal {
    let expr_key = if a.expr_key.is_some() && a.expr_key == b.expr_key {
        a.expr_key.clone()
    } else {
        None
    };
    let max_width = match (a.max_width, b.max_width) {
        (Some(wa), Some(wb)) => Some(wa.min(wb)),
        _ => None,
    };
    let weaker = if a.bits_upper <= b.bits_upper { a } else { b };
    EntropyVal {
        bits_upper: weaker.bits_upper,
        sources: weaker.sources.clone(),
        expr_key,
        max_width,
    }
}

fn merge_entropy_envs(before: &EntropyEnv, branches: &[EntropyEnv]) -> EntropyEnv {
    let mut keys = std::collections::BTreeSet::new();
    for k in before.keys() {
        keys.insert(k.clone());
    }
    for br in branches {
        for k in br.keys() {
            keys.insert(k.clone());
        }
    }
    let mut out = EntropyEnv::new();
    for k in keys {
        let mut merged: Option<EntropyVal> = None;
        for br in branches {
            let candidate = br.get(&k).or_else(|| before.get(&k));
            if let Some(ev) = candidate {
                merged = Some(match merged {
                    Some(prev) => merge_entropy_val(&prev, ev),
                    None => ev.clone(),
                });
            }
        }
        if let Some(ev) = merged {
            out.insert(k, ev);
        }
    }
    out
}

fn expr_entropy_val(expr: &Expr, entropy: &EntropyEnv, env: &NumericEnv) -> Option<EntropyVal> {
    match expr {
        Expr::Ident(id) => match entropy.get(id) {
            Some(ev) => Some(ev.clone()),
            None => env
                .get(id)
                .map(|_| zero_entropy(Some(id.clone()), None)),
        },
        Expr::Bits { width, .. } => Some(zero_entropy(
            Some(canonical_expr_key(expr)),
            width.map(|w| w as f64),
        )),
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::HexBytes(_) => Some(zero_entropy(Some(canonical_expr_key(expr)), None)),
        Expr::Binary { op, lhs, rhs } => {
            let l_raw = canonical_expr_key(&lhs.node);
            let r_raw = canonical_expr_key(&rhs.node);
            let l_opt = expr_entropy_val(&lhs.node, entropy, env);
            let r_opt = expr_entropy_val(&rhs.node, entropy, env);
            match op {
                BinOp::Xor => {
                    if same_expr_key(&l_raw, &r_raw, l_opt.as_ref(), r_opt.as_ref()) {
                        let width = match (
                            l_opt.as_ref().and_then(|v| v.max_width),
                            r_opt.as_ref().and_then(|v| v.max_width),
                        ) {
                            (Some(lw), Some(rw)) => Some(lw.max(rw)),
                            (w, None) | (None, w) => w,
                        };
                        return Some(zero_entropy(Some("0".to_string()), width));
                    }
                    let l = l_opt?;
                    let r = r_opt?;
                    let sources = combine_sources(&l.sources, &r.sources);
                    let max_width = match (l.max_width, r.max_width) {
                        (Some(lw), Some(rw)) => Some(lw.max(rw)),
                        (w, None) | (None, w) => w,
                    };
                    let bits_upper = cap_by_width(sum_sources(&sources), max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                    })
                }
                BinOp::Concat => {
                    let l = l_opt?;
                    let r = r_opt?;
                    let max_width = match (l.max_width, r.max_width) {
                        (Some(lw), Some(rw)) => Some(lw + rw),
                        _ => None,
                    };
                    let sources = combine_sources(&l.sources, &r.sources);
                    let identical = same_expr_key(&l_raw, &r_raw, Some(&l), Some(&r));
                    let combined_bits = if identical {
                        l.bits_upper.max(r.bits_upper)
                    } else {
                        (l.bits_upper + r.bits_upper).min(sum_sources(&sources))
                    };
                    let bits_upper = cap_by_width(combined_bits, max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                    })
                }
                BinOp::Sub => {
                    if same_expr_key(&l_raw, &r_raw, l_opt.as_ref(), r_opt.as_ref()) {
                        let width = match (
                            l_opt.as_ref().and_then(|v| v.max_width),
                            r_opt.as_ref().and_then(|v| v.max_width),
                        ) {
                            (Some(lw), Some(rw)) => Some(lw.max(rw)),
                            (w, None) | (None, w) => w,
                        };
                        return Some(zero_entropy(Some("0".to_string()), width));
                    }
                    let l = l_opt?;
                    let r = r_opt?;
                    let sources = combine_sources(&l.sources, &r.sources);
                    let max_width = match (l.max_width, r.max_width) {
                        (Some(lw), Some(rw)) => Some(lw.max(rw)),
                        (w, None) | (None, w) => w,
                    };
                    let bits_upper = cap_by_width(sum_sources(&sources), max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                    })
                }
                BinOp::Add => {
                    let l = l_opt?;
                    let r = r_opt?;
                    let sources = combine_sources(&l.sources, &r.sources);
                    let max_width = match (l.max_width, r.max_width) {
                        (Some(lw), Some(rw)) => Some(lw.max(rw)),
                        (w, None) | (None, w) => w,
                    };
                    let identical = same_expr_key(&l_raw, &r_raw, Some(&l), Some(&r));
                    let raw_bits = if identical {
                        l.bits_upper.max(r.bits_upper)
                    } else {
                        sum_sources(&sources)
                    };
                    let bits_upper = cap_by_width(raw_bits, max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                    })
                }
                _ => {
                    let l = l_opt?;
                    let r = r_opt?;
                    let sources = combine_sources(&l.sources, &r.sources);
                    let max_width = match (l.max_width, r.max_width) {
                        (Some(lw), Some(rw)) => Some(lw.max(rw)),
                        _ => None,
                    };
                    let bits_upper = cap_by_width(sum_sources(&sources), max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                    })
                }
            }
        }
        Expr::Unary { expr: inner, .. } => {
            let mut ev = expr_entropy_val(&inner.node, entropy, env)?;
            ev.expr_key = Some(canonical_expr_key(expr));
            Some(ev)
        }
        Expr::Index { base, .. } => {
            let base_ev = expr_entropy_val(&base.node, entropy, env)?;
            let max_width = Some(base_ev.max_width.map_or(8.0, |w| w.min(8.0)));
            let bits_upper = base_ev.bits_upper.min(8.0);
            Some(EntropyVal {
                bits_upper,
                sources: base_ev.sources,
                expr_key: Some(canonical_expr_key(expr)),
                max_width,
            })
        }
        Expr::Slice { base, start, end } => {
            let base_ev = expr_entropy_val(&base.node, entropy, env)?;
            let lo = match start {
                Some(s) => eval_expr_numeric(&s.node, env),
                None => Some(0.0),
            };
            let hi = match end {
                Some(e) => eval_expr_numeric(&e.node, env),
                None => base_ev.max_width.map(|w| w / 8.0),
            };
            if let (Some(lo_v), Some(hi_v)) = (lo, hi) {
                let slice_bits = ((hi_v - lo_v).max(0.0)) * 8.0;
                let max_width = Some(
                    base_ev
                        .max_width
                        .map_or(slice_bits, |w| w.min(slice_bits)),
                );
                Some(EntropyVal {
                    bits_upper: base_ev.bits_upper.min(slice_bits),
                    sources: base_ev.sources,
                    expr_key: Some(canonical_expr_key(expr)),
                    max_width,
                })
            } else {
                Some(EntropyVal {
                    bits_upper: base_ev.bits_upper,
                    sources: base_ev.sources,
                    expr_key: Some(canonical_expr_key(expr)),
                    max_width: base_ev.max_width,
                })
            }
        }
        Expr::Call { callee, args, .. }
            if matches!(&callee.node, Expr::Ident(id) if id == "__bit_slice")
                && args.len() == 3 =>
        {
            // EVL-10: `a[i : w]` lowers to `__bit_slice(a, i, w)` where `w` is bit width.
            let base_ev = expr_entropy_val(&args[0].value.node, entropy, env)?;
            if let Some(width_bits) =
                eval_expr_numeric(&args[2].value.node, env).filter(|w| w.is_finite())
            {
                let w = width_bits.max(0.0);
                let max_width = Some(base_ev.max_width.map_or(w, |prev| prev.min(w)));
                Some(EntropyVal {
                    bits_upper: base_ev.bits_upper.min(w),
                    sources: base_ev.sources,
                    expr_key: Some(canonical_expr_key(expr)),
                    max_width,
                })
            } else {
                Some(EntropyVal {
                    bits_upper: base_ev.bits_upper,
                    sources: base_ev.sources,
                    expr_key: Some(canonical_expr_key(expr)),
                    max_width: base_ev.max_width,
                })
            }
        }
        _ => None,
    }
}

fn is_keyed_primitive(p: &PrimitiveInfo) -> bool {
    p.signature.key_bits > 0
        && matches!(
            p.kind,
            PrimitiveKind::BlockCipher
                | PrimitiveKind::StreamCipher
                | PrimitiveKind::Aead
                | PrimitiveKind::SymEncMode
                | PrimitiveKind::Mac
                | PrimitiveKind::Kdf
                | PrimitiveKind::PuncturedPrf
                | PrimitiveKind::ClassicalCipher
        )
}

fn find_callee_primitive(expr: &Expr) -> Option<(&'static PrimitiveInfo, Option<String>)> {
    let full = callee_root_name(expr)?;
    let segs: Vec<&str> = full.split('.').collect();
    for (i, seg) in segs.iter().enumerate() {
        let prim = lookup_primitive_or_alias(seg).or_else(|| {
            proofoven_ir::assumptions::lookup_stdlib_primitive_name(seg)
                .and_then(lookup_primitive_or_alias)
        });
        if let Some(p) = prim {
            let method = segs.get(i + 1).map(|m| (*m).to_string());
            return Some((p, method));
        }
    }
    None
}

fn record_sample_pattern(
    pattern: &Pattern,
    dist: &Expr,
    env: &NumericEnv,
    next_sample_id: &mut usize,
    entropy: &mut EntropyEnv,
) {
    match pattern {
        Pattern::Ident(name) => {
            if let Some(bits) = dist_bits(dist, env) {
                let id = *next_sample_id;
                *next_sample_id += 1;
                let src_key = format!("sample#{id}");
                let mut sources = BTreeMap::new();
                if bits > 0.0 {
                    sources.insert(src_key.clone(), bits);
                }
                entropy.insert(
                    name.clone(),
                    EntropyVal {
                        bits_upper: bits,
                        sources,
                        expr_key: Some(src_key),
                        max_width: Some(bits),
                    },
                );
            } else {
                entropy.remove(name);
            }
        }
        Pattern::Tuple(pats) => {
            if let Expr::Tuple(ds) = dist
                && ds.len() == pats.len()
            {
                for (p, d) in pats.iter().zip(ds.iter()) {
                    record_sample_pattern(p, &d.node, env, next_sample_id, entropy);
                }
            } else {
                for p in pats {
                    record_sample_pattern(p, dist, env, next_sample_id, entropy);
                }
            }
        }
        _ => {}
    }
}

fn record_assign_pattern(
    pattern: &Pattern,
    ty: Option<&TypeExpr>,
    value: &Expr,
    entropy: &mut EntropyEnv,
    env: &NumericEnv,
) {
    match pattern {
        Pattern::Ident(var) => {
            if let Some(mut ev) = expr_entropy_val(value, entropy, env) {
                if let Some(t) = ty
                    && let Some(w) = eval_type_bits(t, env)
                {
                    ev.max_width = Some(ev.max_width.map_or(w, |prev| prev.min(w)));
                    ev.bits_upper = cap_by_width(ev.bits_upper, ev.max_width);
                }
                entropy.insert(var.clone(), ev);
            } else {
                entropy.remove(var);
            }
        }
        Pattern::Tuple(pats) => {
            if let Expr::Tuple(vs) = value
                && vs.len() == pats.len()
            {
                for (p, v) in pats.iter().zip(vs.iter()) {
                    record_assign_pattern(p, None, &v.node, entropy, env);
                }
            }
        }
        _ => {}
    }
}

fn visit_expr_keys(
    expr: &Expr,
    entropy: &EntropyEnv,
    env: &NumericEnv,
    out: &mut Vec<f64>,
) {
    match expr {
        Expr::Call { callee, using, args } => {
            if let Some((prim, method)) = find_callee_primitive(&callee.node)
                && is_keyed_primitive(prim)
            {
                let spec = match method.as_deref() {
                    Some(m) => lookup_arg_order_owner_method(prim.name, m),
                    None => lookup_arg_order(prim.name),
                };
                let mut found_named_key = false;
                for arg in args {
                    let is_key_arg = match arg.name.as_deref() {
                        Some(n) => {
                            if let Some(s) = spec {
                                canonical_named_param(s, n) == Some("key")
                            } else {
                                n == "key" || is_key_param_name(n)
                            }
                        }
                        None => false,
                    };
                    if is_key_arg {
                        found_named_key = true;
                        if let Some(ev) = expr_entropy_val(&arg.value.node, entropy, env) {
                            out.push(ev.bits_upper);
                        }
                    }
                }
                if !found_named_key {
                    let pos_args: Vec<&proofoven_syntax::CallArg> =
                        args.iter().filter(|a| a.name.is_none()).collect();
                    let chosen = if let Some(s) = spec {
                        if s.mode == ArgOrderMode::PreferredKeyFirst
                            || s.params == s.current_params
                        {
                            s.params
                                .iter()
                                .position(|p| *p == "key")
                                .and_then(|idx| pos_args.get(idx).copied())
                        } else {
                            let key_named_pos = pos_args.iter().copied().find(|a| {
                                matches!(&a.value.node, Expr::Ident(id) if is_key_param_name(id))
                            });
                            key_named_pos.or_else(|| {
                                s.current_params
                                    .iter()
                                    .position(|p| *p == "key")
                                    .and_then(|idx| pos_args.get(idx).copied())
                            })
                        }
                    } else {
                        pos_args
                            .iter()
                            .copied()
                            .find(|a| {
                                matches!(&a.value.node, Expr::Ident(id) if is_key_param_name(id))
                            })
                            .or_else(|| {
                                if pos_args.len() >= 2 {
                                    pos_args.first().copied()
                                } else {
                                    None
                                }
                            })
                    };
                    if let Some(arg) = chosen
                        && let Some(ev) = expr_entropy_val(&arg.value.node, entropy, env)
                    {
                        out.push(ev.bits_upper);
                    }
                }
            }
            for arg in args {
                visit_expr_keys(&arg.value.node, entropy, env, out);
            }
            for (_, e) in using {
                visit_expr_keys(&e.node, entropy, env, out);
            }
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => visit_expr_keys(&expr.node, entropy, env, out),
        Expr::Binary { lhs, rhs, .. } => {
            visit_expr_keys(&lhs.node, entropy, env, out);
            visit_expr_keys(&rhs.node, entropy, env, out);
        }
        Expr::Field { base, .. } => visit_expr_keys(&base.node, entropy, env, out),
        Expr::Index { base, index } => {
            visit_expr_keys(&base.node, entropy, env, out);
            visit_expr_keys(&index.node, entropy, env, out);
        }
        Expr::Slice { base, start, end } => {
            visit_expr_keys(&base.node, entropy, env, out);
            if let Some(s) = start {
                visit_expr_keys(&s.node, entropy, env, out);
            }
            if let Some(e) = end {
                visit_expr_keys(&e.node, entropy, env, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                visit_expr_keys(&x.node, entropy, env, out);
            }
        }
        Expr::Map(xs) => {
            for (k, v) in xs {
                visit_expr_keys(&k.node, entropy, env, out);
                visit_expr_keys(&v.node, entropy, env, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            visit_expr_keys(&elem.node, entropy, env, out);
            visit_expr_keys(&iter.node, entropy, env, out);
            if let Some(f) = filter {
                visit_expr_keys(&f.node, entropy, env, out);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            visit_expr_keys(&cond.node, entropy, env, out);
            visit_expr_keys(&then_expr.node, entropy, env, out);
            visit_expr_keys(&else_expr.node, entropy, env, out);
        }
        _ => {}
    }
}

fn visit_stmt_keys(
    stmts: &[Spanned<Stmt>],
    entropy: &mut EntropyEnv,
    env: &NumericEnv,
    next_sample_id: &mut usize,
    out: &mut Vec<f64>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, ty, value } => {
                visit_expr_keys(&value.node, entropy, env, out);
                record_assign_pattern(pattern, ty.as_ref(), &value.node, entropy, env);
            }
            Stmt::Sample { pattern, dist } => {
                visit_expr_keys(&dist.node, entropy, env, out);
                record_sample_pattern(pattern, &dist.node, env, next_sample_id, entropy);
            }
            Stmt::Recv { source, .. } => visit_expr_keys(&source.node, entropy, env, out),
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                visit_expr_keys(&cond.node, entropy, env, out)
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    visit_expr_keys(&x.node, entropy, env, out);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Send { msg: e, .. } | Stmt::Deliver { msg: e, .. } => {
                visit_expr_keys(&e.node, entropy, env, out)
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    visit_expr_keys(&a.value.node, entropy, env, out);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                visit_expr_keys(&e.node, entropy, env, out)
            }
            Stmt::For { iter, body, .. } => {
                visit_expr_keys(&iter.node, entropy, env, out);
                let mut loop_env = entropy.clone();
                visit_stmt_keys(body, &mut loop_env, env, next_sample_id, out);
                let merged = merge_entropy_envs(entropy, &[entropy.clone(), loop_env]);
                *entropy = merged;
            }
            Stmt::While { cond, body, .. } => {
                visit_expr_keys(&cond.node, entropy, env, out);
                let mut loop_env = entropy.clone();
                visit_stmt_keys(body, &mut loop_env, env, next_sample_id, out);
                let merged = merge_entropy_envs(entropy, &[entropy.clone(), loop_env]);
                *entropy = merged;
            }
            Stmt::Loop { body } => {
                let mut loop_env = entropy.clone();
                visit_stmt_keys(body, &mut loop_env, env, next_sample_id, out);
                let merged = merge_entropy_envs(entropy, &[entropy.clone(), loop_env]);
                *entropy = merged;
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                visit_expr_keys(&cond.node, entropy, env, out);
                let mut then_env = entropy.clone();
                visit_stmt_keys(then_branch, &mut then_env, env, next_sample_id, out);
                let mut else_env = entropy.clone();
                if let Some(eb) = else_branch {
                    visit_stmt_keys(eb, &mut else_env, env, next_sample_id, out);
                }
                let merged = merge_entropy_envs(entropy, &[then_env, else_env]);
                *entropy = merged;
            }
            Stmt::Match { scrutinee, arms } => {
                visit_expr_keys(&scrutinee.node, entropy, env, out);
                if !arms.is_empty() {
                    let mut branch_envs = Vec::with_capacity(arms.len());
                    for (_, body) in arms {
                        let mut arm_env = entropy.clone();
                        visit_stmt_keys(body, &mut arm_env, env, next_sample_id, out);
                        branch_envs.push(arm_env);
                    }
                    let merged = merge_entropy_envs(entropy, &branch_envs);
                    *entropy = merged;
                }
            }
            Stmt::Expr(e) => visit_expr_keys(&e.node, entropy, env, out),
            _ => {}
        }
    }
}

/// Derive the minimum key entropy observed inside a scheme method body by
/// seeding every typed parameter with its bit width and tracing `Stmt::Sample`
/// and `Stmt::Assign` through keyed catalog primitive calls.
pub(crate) fn scheme_method_keyspace_bits(
    params: &[Param],
    body: &[Spanned<Stmt>],
    env: &NumericEnv,
) -> Option<f64> {
    let mut entropy = EntropyEnv::new();
    for p in params {
        if let Some(ty) = &p.ty
            && let Some(bits) = eval_type_bits(ty, env)
        {
            let src_key = format!("param:{}", p.name);
            let mut sources = BTreeMap::new();
            if bits > 0.0 {
                sources.insert(src_key.clone(), bits);
            }
            entropy.insert(
                p.name.clone(),
                EntropyVal {
                    bits_upper: bits,
                    sources,
                    expr_key: Some(src_key),
                    max_width: Some(bits),
                },
            );
        }
    }
    let mut keys = Vec::new();
    let mut next_sample_id = 0usize;
    visit_stmt_keys(body, &mut entropy, env, &mut next_sample_id, &mut keys);
    keys.into_iter()
        .filter(|b| b.is_finite() && *b >= 0.0)
        .reduce(f64::min)
}

/// Derive the minimum key entropy observed in a game body by tracing `key`
/// arguments passed to catalogued keyed primitives back to sampled/assigned
/// variables using independent-source entropy tracking.
pub fn game_keyspace_bits(body: &[Spanned<Stmt>], env: &NumericEnv) -> Option<f64> {
    let mut entropy = EntropyEnv::new();
    let mut keys = Vec::new();
    let mut next_sample_id = 0usize;
    visit_stmt_keys(body, &mut entropy, env, &mut next_sample_id, &mut keys);
    keys.into_iter()
        .filter(|b| b.is_finite() && *b >= 0.0)
        .reduce(f64::min)
}
