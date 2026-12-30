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
pub type FnDefs = BTreeMap<String, (Vec<Param>, Vec<Spanned<Stmt>>)>;

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn low_bits_mask(w: u32) -> u128 {
    if w == 0 {
        0
    } else if w >= 128 {
        u128::MAX
    } else {
        (1u128 << w) - 1
    }
}

fn parse_uint_u128(raw: &str) -> Option<u128> {
    let cleaned = raw.trim().replace('_', "");
    let s = cleaned.split(':').next().unwrap_or(&cleaned).trim();
    if s.is_empty() {
        return None;
    }
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u128::from_str_radix(hex, 16).ok()
    } else if let Some(bin) = s.strip_prefix("0b").or_else(|| s.strip_prefix("0B")) {
        u128::from_str_radix(bin, 2).ok()
    } else {
        s.parse::<u128>().ok()
    }
}

fn parse_hexbytes_u128(bs: &[u8]) -> Option<u128> {
    if bs.len() > 16 {
        return None;
    }
    let mut acc = 0u128;
    for &b in bs {
        acc = (acc << 8) | (b as u128);
    }
    Some(acc)
}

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
                    if q.is_finite() && q >= 0.0 {
                        Some(if q <= 1.0 { 0.0 } else { q.log2() })
                    } else {
                        None
                    }
                }
                _ => {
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
    const_u128: Option<u128>,       // exact non-negative constant when known
    neg_of: Option<String>,         // expr_key negated by unary `-` or `0 - x`
    const_factor: Option<u128>,     // known multiplicative integer factor on `x * c` / `x << s`
    tuple_elems: Option<Vec<EntropyVal>>,
    list_elems: Option<Vec<EntropyVal>>,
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
        const_u128: None,
        neg_of: None,
        const_factor: None,
        tuple_elems: None,
        list_elems: None,
    }
}

fn zero_const_entropy(val: u128, expr_key: Option<String>, max_width: Option<f64>) -> EntropyVal {
    let mut ev = zero_entropy(expr_key, max_width);
    ev.const_u128 = Some(val);
    ev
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

fn merge_entropy_vec(a: Option<&[EntropyVal]>, b: Option<&[EntropyVal]>) -> Option<Vec<EntropyVal>> {
    match (a, b) {
        (Some(xa), Some(xb)) if xa.len() == xb.len() => Some(
            xa.iter()
                .zip(xb.iter())
                .map(|(ea, eb)| merge_entropy_val(ea, eb))
                .collect(),
        ),
        _ => None,
    }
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
    let const_u128 = if a.const_u128.is_some() && a.const_u128 == b.const_u128 {
        a.const_u128
    } else {
        None
    };
    let neg_of = if a.neg_of.is_some() && a.neg_of == b.neg_of {
        a.neg_of.clone()
    } else {
        None
    };
    let const_factor = if a.const_factor.is_some() && a.const_factor == b.const_factor {
        a.const_factor
    } else {
        None
    };
    let weaker = if a.bits_upper <= b.bits_upper { a } else { b };
    EntropyVal {
        bits_upper: weaker.bits_upper,
        sources: weaker.sources.clone(),
        expr_key,
        max_width,
        const_u128,
        neg_of,
        const_factor,
        tuple_elems: merge_entropy_vec(a.tuple_elems.as_deref(), b.tuple_elems.as_deref()),
        list_elems: merge_entropy_vec(a.list_elems.as_deref(), b.list_elems.as_deref()),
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

fn eval_fn_return_entropy(
    callee_expr: &Expr,
    args: &[proofoven_syntax::CallArg],
    caller_entropy: &EntropyEnv,
    env: &NumericEnv,
    fn_defs: &FnDefs,
    depth: usize,
) -> Option<EntropyVal> {
    if depth >= 4 {
        return None;
    }
    let full = callee_root_name(callee_expr)?;
    let (params, body) = fn_defs
        .get(&full)
        .or_else(|| {
            let short = full.rsplit('.').next().unwrap_or(&full);
            fn_defs.get(short)
        })?;
    let mut fn_env = EntropyEnv::new();
    let mut pos_idx = 0usize;
    for arg in args {
        let bound_name = if let Some(n) = &arg.name {
            params.iter().find(|p| &p.name == n).map(|p| p.name.clone())
        } else {
            let p = params.get(pos_idx).map(|p| p.name.clone());
            pos_idx += 1;
            p
        };
        if let Some(pname) = bound_name {
            if let Some(ev) =
                expr_entropy_val(&arg.value.node, caller_entropy, env, fn_defs, depth + 1)
            {
                fn_env.insert(pname, ev);
            }
        }
    }
    let mut returns = Vec::new();
    let mut next_id = 0usize;
    let ns = format!("fn#{depth}#");
    let mut dummy_keys = Vec::new();
    collect_fn_returns(
        body,
        &mut fn_env,
        env,
        fn_defs,
        depth + 1,
        &ns,
        &mut next_id,
        &mut dummy_keys,
        &mut returns,
    );
    let mut merged: Option<EntropyVal> = None;
    for r in returns {
        merged = Some(match merged {
            Some(prev) => merge_entropy_val(&prev, &r),
            None => r,
        });
    }
    merged
}

#[allow(clippy::too_many_arguments)]
fn collect_fn_returns(
    stmts: &[Spanned<Stmt>],
    entropy: &mut EntropyEnv,
    env: &NumericEnv,
    fn_defs: &FnDefs,
    depth: usize,
    ns: &str,
    next_sample_id: &mut usize,
    out_keys: &mut Vec<f64>,
    returns: &mut Vec<EntropyVal>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, ty, value } => {
                record_assign_pattern(
                    pattern,
                    ty.as_ref(),
                    &value.node,
                    entropy,
                    env,
                    fn_defs,
                    depth,
                );
            }
            Stmt::Sample { pattern, dist } => {
                record_sample_pattern(pattern, &dist.node, env, ns, next_sample_id, entropy);
            }
            Stmt::Return(Some(e)) => {
                if let Some(ev) = expr_entropy_val(&e.node, entropy, env, fn_defs, depth) {
                    returns.push(ev);
                }
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                let mut then_env = entropy.clone();
                collect_fn_returns(
                    then_branch,
                    &mut then_env,
                    env,
                    fn_defs,
                    depth,
                    ns,
                    next_sample_id,
                    out_keys,
                    returns,
                );
                let mut else_env = entropy.clone();
                if let Some(eb) = else_branch {
                    collect_fn_returns(
                        eb,
                        &mut else_env,
                        env,
                        fn_defs,
                        depth,
                        ns,
                        next_sample_id,
                        out_keys,
                        returns,
                    );
                }
                *entropy = merge_entropy_envs(entropy, &[then_env, else_env]);
            }
            Stmt::Match { arms, .. } => {
                if !arms.is_empty() {
                    let mut branch_envs = Vec::with_capacity(arms.len());
                    for (_, body) in arms {
                        let mut arm_env = entropy.clone();
                        collect_fn_returns(
                            body,
                            &mut arm_env,
                            env,
                            fn_defs,
                            depth,
                            ns,
                            next_sample_id,
                            out_keys,
                            returns,
                        );
                        branch_envs.push(arm_env);
                    }
                    *entropy = merge_entropy_envs(entropy, &branch_envs);
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                let mut loop_env = entropy.clone();
                collect_fn_returns(
                    body,
                    &mut loop_env,
                    env,
                    fn_defs,
                    depth,
                    ns,
                    next_sample_id,
                    out_keys,
                    returns,
                );
                *entropy = merge_entropy_envs(entropy, &[entropy.clone(), loop_env]);
            }
            _ => {}
        }
    }
}

fn eval_const_u128_opt(expr: &Expr, env: &NumericEnv) -> Option<u128> {
    match expr {
        Expr::Int(n) if *n >= 0 => Some(*n as u128),
        Expr::BigInt(s) => parse_uint_u128(s),
        Expr::Bits { raw, .. } => parse_uint_u128(raw),
        Expr::HexBytes(bs) => parse_hexbytes_u128(bs),
        _ => eval_expr_numeric(expr, env).and_then(|v| {
            if v.is_finite() && v >= 0.0 && (v - v.round()).abs() < 1e-9 && v <= (u128::MAX as f64)
            {
                Some(v.round() as u128)
            } else {
                None
            }
        }),
    }
}

fn expr_entropy_val(
    expr: &Expr,
    entropy: &EntropyEnv,
    env: &NumericEnv,
    fn_defs: &FnDefs,
    depth: usize,
) -> Option<EntropyVal> {
    match expr {
        Expr::Ident(id) => match entropy.get(id) {
            Some(ev) => Some(ev.clone()),
            None => env.get(id).map(|&v| {
                let c = if v.is_finite() && v >= 0.0 && (v - v.round()).abs() < 1e-9 {
                    Some(v.round() as u128)
                } else {
                    None
                };
                match c {
                    Some(cv) => zero_const_entropy(cv, Some(id.clone()), None),
                    None => zero_entropy(Some(id.clone()), None),
                }
            }),
        },
        Expr::Bits { raw, width } => match parse_uint_u128(raw) {
            Some(cv) => Some(zero_const_entropy(
                cv,
                Some(canonical_expr_key(expr)),
                width.map(|w| w as f64),
            )),
            None => Some(zero_entropy(
                Some(canonical_expr_key(expr)),
                width.map(|w| w as f64),
            )),
        },
        Expr::Int(n) => {
            if *n >= 0 {
                Some(zero_const_entropy(
                    *n as u128,
                    Some(canonical_expr_key(expr)),
                    None,
                ))
            } else {
                Some(zero_entropy(Some(canonical_expr_key(expr)), None))
            }
        }
        Expr::BigInt(s) => match parse_uint_u128(s) {
            Some(cv) => Some(zero_const_entropy(cv, Some(canonical_expr_key(expr)), None)),
            None => Some(zero_entropy(Some(canonical_expr_key(expr)), None)),
        },
        Expr::HexBytes(bs) => match parse_hexbytes_u128(bs) {
            Some(cv) => Some(zero_const_entropy(
                cv,
                Some(canonical_expr_key(expr)),
                Some((bs.len() * 8) as f64),
            )),
            None => Some(zero_entropy(
                Some(canonical_expr_key(expr)),
                Some((bs.len() * 8) as f64),
            )),
        },
        Expr::Float(_) | Expr::Bool(_) | Expr::Str(_) => {
            Some(zero_entropy(Some(canonical_expr_key(expr)), None))
        }
        Expr::Tuple(xs) => {
            let elems: Option<Vec<EntropyVal>> = xs
                .iter()
                .map(|x| expr_entropy_val(&x.node, entropy, env, fn_defs, depth))
                .collect();
            let elems = elems?;
            let mut sources = BTreeMap::new();
            let mut width_sum = Some(0.0);
            for el in &elems {
                sources = combine_sources(&sources, &el.sources);
                width_sum = match (width_sum, el.max_width) {
                    (Some(ws), Some(ew)) => Some(ws + ew),
                    _ => None,
                };
            }
            let bits_upper = cap_by_width(sum_sources(&sources), width_sum);
            Some(EntropyVal {
                bits_upper,
                sources,
                expr_key: Some(canonical_expr_key(expr)),
                max_width: width_sum,
                const_u128: None,
                neg_of: None,
                const_factor: None,
                tuple_elems: Some(elems),
                list_elems: None,
            })
        }
        Expr::List(xs) => {
            let elems: Option<Vec<EntropyVal>> = xs
                .iter()
                .map(|x| expr_entropy_val(&x.node, entropy, env, fn_defs, depth))
                .collect();
            let elems = elems?;
            let mut sources = BTreeMap::new();
            let mut width_sum = Some(0.0);
            for el in &elems {
                sources = combine_sources(&sources, &el.sources);
                width_sum = match (width_sum, el.max_width) {
                    (Some(ws), Some(ew)) => Some(ws + ew),
                    _ => None,
                };
            }
            let bits_upper = cap_by_width(sum_sources(&sources), width_sum);
            Some(EntropyVal {
                bits_upper,
                sources,
                expr_key: Some(canonical_expr_key(expr)),
                max_width: width_sum,
                const_u128: None,
                neg_of: None,
                const_factor: None,
                tuple_elems: None,
                list_elems: Some(elems),
            })
        }
        Expr::Binary { op, lhs, rhs } => {
            let l_raw = canonical_expr_key(&lhs.node);
            let r_raw = canonical_expr_key(&rhs.node);
            let l_opt = expr_entropy_val(&lhs.node, entropy, env, fn_defs, depth);
            let r_opt = expr_entropy_val(&rhs.node, entropy, env, fn_defs, depth);
            let combined_w_max = match (
                l_opt.as_ref().and_then(|v| v.max_width),
                r_opt.as_ref().and_then(|v| v.max_width),
            ) {
                (Some(lw), Some(rw)) => Some(lw.max(rw)),
                (w, None) | (None, w) => w,
            };
            match op {
                BinOp::Xor => {
                    if let Some(l) = l_opt.as_ref()
                        && let Some(r) = r_opt.as_ref()
                    {
                        if r.const_u128 == Some(0) {
                            return Some(l.clone());
                        }
                        if l.const_u128 == Some(0) {
                            return Some(r.clone());
                        }
                    }
                    if same_expr_key(&l_raw, &r_raw, l_opt.as_ref(), r_opt.as_ref()) {
                        return Some(zero_const_entropy(
                            0,
                            Some("0".to_string()),
                            combined_w_max,
                        ));
                    }
                    let l = l_opt?;
                    let r = r_opt?;
                    let sources = combine_sources(&l.sources, &r.sources);
                    let max_width = combined_w_max;
                    let bits_upper = cap_by_width(sum_sources(&sources), max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_u128: match (l.const_u128, r.const_u128) {
                            (Some(a), Some(b)) => Some(a ^ b),
                            _ => None,
                        },
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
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
                        const_u128: None,
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::Sub => {
                    if let Some(l) = l_opt.as_ref()
                        && let Some(r) = r_opt.as_ref()
                    {
                        if r.const_u128 == Some(0) {
                            return Some(l.clone());
                        }
                        if l.const_u128 == Some(0) {
                            let mut neg = r.clone();
                            neg.neg_of = r.expr_key.clone().or_else(|| Some(r_raw.clone()));
                            neg.expr_key = Some(canonical_expr_key(expr));
                            neg.const_u128 = if r.const_u128 == Some(0) {
                                Some(0)
                            } else {
                                None
                            };
                            return Some(neg);
                        }
                    }
                    if same_expr_key(&l_raw, &r_raw, l_opt.as_ref(), r_opt.as_ref()) {
                        return Some(zero_const_entropy(
                            0,
                            Some("0".to_string()),
                            combined_w_max,
                        ));
                    }
                    let l = l_opt?;
                    let r = r_opt?;
                    let sources = combine_sources(&l.sources, &r.sources);
                    let max_width = combined_w_max;
                    let bits_upper = cap_by_width(sum_sources(&sources), max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_u128: match (l.const_u128, r.const_u128) {
                            (Some(a), Some(b)) if a >= b => Some(a - b),
                            _ => None,
                        },
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::Add => {
                    if let Some(l) = l_opt.as_ref()
                        && let Some(r) = r_opt.as_ref()
                    {
                        if r.const_u128 == Some(0) {
                            return Some(l.clone());
                        }
                        if l.const_u128 == Some(0) {
                            return Some(r.clone());
                        }
                        let l_cancels_r = l.neg_of.as_deref().is_some_and(|n| {
                            r.expr_key.as_deref() == Some(n) || r_raw == n
                        });
                        let r_cancels_l = r.neg_of.as_deref().is_some_and(|n| {
                            l.expr_key.as_deref() == Some(n) || l_raw == n
                        });
                        if l_cancels_r || r_cancels_l {
                            return Some(zero_const_entropy(
                                0,
                                Some("0".to_string()),
                                combined_w_max,
                            ));
                        }
                    }
                    let l = l_opt?;
                    let r = r_opt?;
                    let sources = combine_sources(&l.sources, &r.sources);
                    let max_width = combined_w_max;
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
                        const_u128: match (l.const_u128, r.const_u128) {
                            (Some(a), Some(b)) => a.checked_add(b),
                            _ => None,
                        },
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::BitAnd => {
                    let l = l_opt?;
                    let r = r_opt?;
                    if l.const_u128 == Some(0) || r.const_u128 == Some(0) {
                        return Some(zero_const_entropy(
                            0,
                            Some("0".to_string()),
                            combined_w_max,
                        ));
                    }
                    let const_u128 = match (l.const_u128, r.const_u128) {
                        (Some(a), Some(b)) => Some(a & b),
                        _ => None,
                    };
                    let mask_bits = match (l.const_u128, r.const_u128) {
                        (Some(a), Some(b)) => Some((a & b).count_ones() as f64),
                        (Some(m), None) | (None, Some(m)) => Some(m.count_ones() as f64),
                        (None, None) => None,
                    };
                    let sources = combine_sources(&l.sources, &r.sources);
                    let mut max_width = combined_w_max;
                    let mut bits_upper = l.bits_upper.min(r.bits_upper).min(sum_sources(&sources));
                    if let Some(mb) = mask_bits {
                        max_width = Some(max_width.map_or(mb, |w| w.min(mb)));
                        bits_upper = bits_upper.min(mb);
                    }
                    bits_upper = cap_by_width(bits_upper, max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_u128,
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::BitOr => {
                    let l = l_opt?;
                    let r = r_opt?;
                    if r.const_u128 == Some(0) {
                        return Some(l);
                    }
                    if l.const_u128 == Some(0) {
                        return Some(r);
                    }
                    let const_u128 = match (l.const_u128, r.const_u128) {
                        (Some(a), Some(b)) => Some(a | b),
                        _ => None,
                    };
                    let sources = combine_sources(&l.sources, &r.sources);
                    let max_width = combined_w_max;
                    let mut bits_upper = cap_by_width(sum_sources(&sources), max_width);
                    let cap_with_or_mask = |mask: u128, other: &EntropyVal, cur: f64| -> f64 {
                        if let Some(w) = other.max_width
                            && w.is_finite()
                            && w >= 0.0
                            && w <= 128.0
                        {
                            let wu = w.round() as u32;
                            let fixed_ones = (mask & low_bits_mask(wu)).count_ones();
                            let free_bits = wu.saturating_sub(fixed_ones) as f64;
                            cur.min(free_bits)
                        } else {
                            cur
                        }
                    };
                    if let Some(m) = l.const_u128 {
                        bits_upper = cap_with_or_mask(m, &r, bits_upper);
                    }
                    if let Some(m) = r.const_u128 {
                        bits_upper = cap_with_or_mask(m, &l, bits_upper);
                    }
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_u128,
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::Mul => {
                    let l = l_opt?;
                    let r = r_opt?;
                    if l.const_u128 == Some(0) || r.const_u128 == Some(0) {
                        return Some(zero_const_entropy(
                            0,
                            Some("0".to_string()),
                            combined_w_max,
                        ));
                    }
                    let const_u128 = match (l.const_u128, r.const_u128) {
                        (Some(a), Some(b)) => a.checked_mul(b),
                        _ => None,
                    };
                    let const_factor = match (l.const_u128, r.const_u128) {
                        (Some(c), _) if c > 0 => {
                            Some(r.const_factor.unwrap_or(1).saturating_mul(c))
                        }
                        (_, Some(c)) if c > 0 => {
                            Some(l.const_factor.unwrap_or(1).saturating_mul(c))
                        }
                        _ => match (l.const_factor, r.const_factor) {
                            (Some(a), Some(b)) => Some(a.saturating_mul(b)),
                            (Some(a), None) | (None, Some(a)) => Some(a),
                            (None, None) => None,
                        },
                    };
                    let sources = combine_sources(&l.sources, &r.sources);
                    let max_width = match (l.max_width, r.max_width) {
                        (Some(lw), Some(rw)) => Some(lw + rw),
                        _ => None,
                    };
                    let bits_upper = cap_by_width(sum_sources(&sources), max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_u128,
                        neg_of: None,
                        const_factor,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::Mod => {
                    let l = l_opt?;
                    let r = r_opt?;
                    let mod_val = r
                        .const_u128
                        .or_else(|| eval_const_u128_opt(&rhs.node, env));
                    if let Some(m) = mod_val {
                        if m <= 1 {
                            return Some(zero_const_entropy(0, Some("0".to_string()), Some(0.0)));
                        }
                        let factor = l.const_factor.unwrap_or(1);
                        let eff_m = m / gcd_u128(factor, m);
                        if eff_m <= 1 {
                            return Some(zero_const_entropy(0, Some("0".to_string()), Some(0.0)));
                        }
                        let cap_bits = (eff_m as f64).log2();
                        let sources = combine_sources(&l.sources, &r.sources);
                        let max_width = Some(l.max_width.map_or(cap_bits, |w| w.min(cap_bits)));
                        let bits_upper = l.bits_upper.min(cap_bits);
                        return Some(EntropyVal {
                            bits_upper: cap_by_width(bits_upper, max_width),
                            sources,
                            expr_key: Some(canonical_expr_key(expr)),
                            max_width,
                            const_u128: l.const_u128.map(|lv| lv % m),
                            neg_of: None,
                            const_factor: None,
                            tuple_elems: None,
                            list_elems: None,
                        });
                    }
                    let sources = combine_sources(&l.sources, &r.sources);
                    let bits_upper = cap_by_width(sum_sources(&sources), l.max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width: l.max_width,
                        const_u128: None,
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::Shr => {
                    let l = l_opt?;
                    let r = r_opt?;
                    let shift = r
                        .const_u128
                        .map(|s| s as f64)
                        .or_else(|| eval_expr_numeric(&rhs.node, env));
                    let sources = combine_sources(&l.sources, &r.sources);
                    let max_width = match (l.max_width, shift) {
                        (Some(w), Some(s)) if s.is_finite() && s >= 0.0 => Some((w - s).max(0.0)),
                        _ => l.max_width,
                    };
                    let bits_upper = match (l.max_width, shift) {
                        (Some(_), Some(s)) if s.is_finite() && s >= 0.0 => {
                            cap_by_width(l.bits_upper, max_width)
                        }
                        _ => cap_by_width(sum_sources(&sources), max_width),
                    };
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width,
                        const_u128: match (l.const_u128, shift) {
                            (Some(lv), Some(s)) if s.is_finite() && s >= 0.0 => {
                                let su = s.round() as u32;
                                Some(if su >= 128 { 0 } else { lv >> su })
                            }
                            _ => None,
                        },
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
                BinOp::Shl => {
                    let l = l_opt?;
                    let r = r_opt?;
                    let shift = r
                        .const_u128
                        .or_else(|| eval_const_u128_opt(&rhs.node, env));
                    let const_factor = match shift {
                        Some(s) if s < 128 => {
                            Some(l.const_factor.unwrap_or(1).saturating_mul(1u128 << s))
                        }
                        _ => l.const_factor,
                    };
                    let sources = combine_sources(&l.sources, &r.sources);
                    let bits_upper = cap_by_width(sum_sources(&sources), l.max_width);
                    Some(EntropyVal {
                        bits_upper,
                        sources,
                        expr_key: Some(canonical_expr_key(expr)),
                        max_width: l.max_width,
                        const_u128: match (l.const_u128, shift) {
                            (Some(lv), Some(s)) if s < 128 => lv.checked_shl(s as u32),
                            _ => None,
                        },
                        neg_of: None,
                        const_factor,
                        tuple_elems: None,
                        list_elems: None,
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
                        const_u128: None,
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
                    })
                }
            }
        }
        Expr::Unary { op, expr: inner } => {
            let mut ev = expr_entropy_val(&inner.node, entropy, env, fn_defs, depth)?;
            if matches!(op, proofoven_syntax::UnaryOp::Neg) {
                ev.neg_of = ev
                    .expr_key
                    .clone()
                    .or_else(|| Some(canonical_expr_key(&inner.node)));
                if ev.const_u128 != Some(0) {
                    ev.const_u128 = None;
                }
                ev.const_factor = None;
            }
            ev.expr_key = Some(canonical_expr_key(expr));
            Some(ev)
        }
        Expr::Index { base, index } => {
            let base_ev = expr_entropy_val(&base.node, entropy, env, fn_defs, depth)?;
            if let Some(elems) = base_ev
                .list_elems
                .as_ref()
                .or(base_ev.tuple_elems.as_ref())
                && let Some(idx_f) = eval_expr_numeric(&index.node, env)
                && idx_f.is_finite()
                && idx_f >= 0.0
                && (idx_f - idx_f.round()).abs() < 1e-9
            {
                let idx_u = idx_f.round() as usize;
                if let Some(el) = elems.get(idx_u) {
                    return Some(el.clone());
                }
            }
            let max_width = Some(base_ev.max_width.map_or(8.0, |w| w.min(8.0)));
            let bits_upper = base_ev.bits_upper.min(8.0);
            Some(EntropyVal {
                bits_upper,
                sources: base_ev.sources,
                expr_key: Some(canonical_expr_key(expr)),
                max_width,
                const_u128: None,
                neg_of: None,
                const_factor: None,
                tuple_elems: None,
                list_elems: None,
            })
        }
        Expr::Slice { base, start, end } => {
            let base_ev = expr_entropy_val(&base.node, entropy, env, fn_defs, depth)?;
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
                    const_u128: None,
                    neg_of: None,
                    const_factor: None,
                    tuple_elems: None,
                    list_elems: None,
                })
            } else {
                Some(EntropyVal {
                    bits_upper: base_ev.bits_upper,
                    sources: base_ev.sources,
                    expr_key: Some(canonical_expr_key(expr)),
                    max_width: base_ev.max_width,
                    const_u128: None,
                    neg_of: None,
                    const_factor: None,
                    tuple_elems: None,
                    list_elems: None,
                })
            }
        }
        Expr::Call { callee, args, .. }
            if matches!(&callee.node, Expr::Ident(id) if id == "__bit_slice")
                && args.len() == 3 =>
        {
            // EVL-10: `a[i : w]` lowers to `__bit_slice(a, i, w)` where `w` is bit width.
            let base_ev = expr_entropy_val(&args[0].value.node, entropy, env, fn_defs, depth)?;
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
                    const_u128: None,
                    neg_of: None,
                    const_factor: None,
                    tuple_elems: None,
                    list_elems: None,
                })
            } else {
                Some(EntropyVal {
                    bits_upper: base_ev.bits_upper,
                    sources: base_ev.sources,
                    expr_key: Some(canonical_expr_key(expr)),
                    max_width: base_ev.max_width,
                    const_u128: None,
                    neg_of: None,
                    const_factor: None,
                    tuple_elems: None,
                    list_elems: None,
                })
            }
        }
        Expr::Call { callee, args, .. } => {
            eval_fn_return_entropy(&callee.node, args, entropy, env, fn_defs, depth)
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

fn bind_shared_sample_pattern(
    pattern: &Pattern,
    ev: &EntropyVal,
    entropy: &mut EntropyEnv,
) {
    match pattern {
        Pattern::Ident(name) => {
            entropy.insert(name.clone(), ev.clone());
        }
        Pattern::Tuple(pats) => {
            for p in pats {
                bind_shared_sample_pattern(p, ev, entropy);
            }
        }
        _ => {}
    }
}

fn record_sample_pattern(
    pattern: &Pattern,
    dist: &Expr,
    env: &NumericEnv,
    ns: &str,
    next_sample_id: &mut usize,
    entropy: &mut EntropyEnv,
) {
    match pattern {
        Pattern::Ident(name) => {
            if let Some(bits) = dist_bits(dist, env) {
                let id = *next_sample_id;
                *next_sample_id += 1;
                let src_key = format!("{ns}sample#{id}");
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
                        const_u128: None,
                        neg_of: None,
                        const_factor: None,
                        tuple_elems: None,
                        list_elems: None,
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
                    record_sample_pattern(p, &d.node, env, ns, next_sample_id, entropy);
                }
            } else if let Some(bits) = dist_bits(dist, env) {
                // H2: Unpacking a non-tuple distribution `(a, b) <-$ Bits(16)` shares ONE
                // sample#id across all bound elements so `a || b` never double-counts entropy.
                let id = *next_sample_id;
                *next_sample_id += 1;
                let src_key = format!("{ns}sample#{id}");
                let mut sources = BTreeMap::new();
                if bits > 0.0 {
                    sources.insert(src_key.clone(), bits);
                }
                let shared = EntropyVal {
                    bits_upper: bits,
                    sources,
                    expr_key: Some(src_key),
                    max_width: Some(bits),
                    const_u128: None,
                    neg_of: None,
                    const_factor: None,
                    tuple_elems: None,
                    list_elems: None,
                };
                for p in pats {
                    bind_shared_sample_pattern(p, &shared, entropy);
                }
            } else {
                for p in pats {
                    record_sample_pattern(p, dist, env, ns, next_sample_id, entropy);
                }
            }
        }
        _ => {}
    }
}

fn bind_tuple_pattern_from_val(
    pattern: &Pattern,
    ev: &EntropyVal,
    entropy: &mut EntropyEnv,
) {
    match pattern {
        Pattern::Ident(var) => {
            entropy.insert(var.clone(), ev.clone());
        }
        Pattern::Tuple(pats) => {
            if let Some(elems) = &ev.tuple_elems
                && elems.len() == pats.len()
            {
                for (p, el) in pats.iter().zip(elems.iter()) {
                    bind_tuple_pattern_from_val(p, el, entropy);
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
    fn_defs: &FnDefs,
    depth: usize,
) {
    match pattern {
        Pattern::Ident(var) => {
            if let Some(mut ev) = expr_entropy_val(value, entropy, env, fn_defs, depth) {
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
                    record_assign_pattern(p, None, &v.node, entropy, env, fn_defs, depth);
                }
            } else if let Some(ev) = expr_entropy_val(value, entropy, env, fn_defs, depth) {
                bind_tuple_pattern_from_val(pattern, &ev, entropy);
            } else {
                for p in pats {
                    if let Pattern::Ident(var) = p {
                        entropy.remove(var);
                    }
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
    fn_defs: &FnDefs,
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
                        if let Some(ev) = expr_entropy_val(&arg.value.node, entropy, env, fn_defs, 0)
                        {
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
                        && let Some(ev) = expr_entropy_val(&arg.value.node, entropy, env, fn_defs, 0)
                    {
                        out.push(ev.bits_upper);
                    }
                }
            }
            for arg in args {
                visit_expr_keys(&arg.value.node, entropy, env, fn_defs, out);
            }
            for (_, e) in using {
                visit_expr_keys(&e.node, entropy, env, fn_defs, out);
            }
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => visit_expr_keys(&expr.node, entropy, env, fn_defs, out),
        Expr::Binary { lhs, rhs, .. } => {
            visit_expr_keys(&lhs.node, entropy, env, fn_defs, out);
            visit_expr_keys(&rhs.node, entropy, env, fn_defs, out);
        }
        Expr::Field { base, .. } => visit_expr_keys(&base.node, entropy, env, fn_defs, out),
        Expr::Index { base, index } => {
            visit_expr_keys(&base.node, entropy, env, fn_defs, out);
            visit_expr_keys(&index.node, entropy, env, fn_defs, out);
        }
        Expr::Slice { base, start, end } => {
            visit_expr_keys(&base.node, entropy, env, fn_defs, out);
            if let Some(s) = start {
                visit_expr_keys(&s.node, entropy, env, fn_defs, out);
            }
            if let Some(e) = end {
                visit_expr_keys(&e.node, entropy, env, fn_defs, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                visit_expr_keys(&x.node, entropy, env, fn_defs, out);
            }
        }
        Expr::Map(xs) => {
            for (k, v) in xs {
                visit_expr_keys(&k.node, entropy, env, fn_defs, out);
                visit_expr_keys(&v.node, entropy, env, fn_defs, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            visit_expr_keys(&elem.node, entropy, env, fn_defs, out);
            visit_expr_keys(&iter.node, entropy, env, fn_defs, out);
            if let Some(f) = filter {
                visit_expr_keys(&f.node, entropy, env, fn_defs, out);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            visit_expr_keys(&cond.node, entropy, env, fn_defs, out);
            visit_expr_keys(&then_expr.node, entropy, env, fn_defs, out);
            visit_expr_keys(&else_expr.node, entropy, env, fn_defs, out);
        }
        _ => {}
    }
}

fn visit_stmt_keys(
    stmts: &[Spanned<Stmt>],
    entropy: &mut EntropyEnv,
    env: &NumericEnv,
    fn_defs: &FnDefs,
    next_sample_id: &mut usize,
    out: &mut Vec<f64>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, ty, value } => {
                visit_expr_keys(&value.node, entropy, env, fn_defs, out);
                record_assign_pattern(pattern, ty.as_ref(), &value.node, entropy, env, fn_defs, 0);
            }
            Stmt::Sample { pattern, dist } => {
                visit_expr_keys(&dist.node, entropy, env, fn_defs, out);
                record_sample_pattern(pattern, &dist.node, env, "", next_sample_id, entropy);
            }
            Stmt::Recv { source, .. } => visit_expr_keys(&source.node, entropy, env, fn_defs, out),
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                visit_expr_keys(&cond.node, entropy, env, fn_defs, out)
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    visit_expr_keys(&x.node, entropy, env, fn_defs, out);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Send { msg: e, .. } | Stmt::Deliver { msg: e, .. } => {
                visit_expr_keys(&e.node, entropy, env, fn_defs, out)
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    visit_expr_keys(&a.value.node, entropy, env, fn_defs, out);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                visit_expr_keys(&e.node, entropy, env, fn_defs, out)
            }
            Stmt::For { iter, body, .. } => {
                visit_expr_keys(&iter.node, entropy, env, fn_defs, out);
                let mut loop_env = entropy.clone();
                visit_stmt_keys(body, &mut loop_env, env, fn_defs, next_sample_id, out);
                let merged = merge_entropy_envs(entropy, &[entropy.clone(), loop_env]);
                *entropy = merged;
            }
            Stmt::While { cond, body, .. } => {
                visit_expr_keys(&cond.node, entropy, env, fn_defs, out);
                let mut loop_env = entropy.clone();
                visit_stmt_keys(body, &mut loop_env, env, fn_defs, next_sample_id, out);
                let merged = merge_entropy_envs(entropy, &[entropy.clone(), loop_env]);
                *entropy = merged;
            }
            Stmt::Loop { body } => {
                let mut loop_env = entropy.clone();
                visit_stmt_keys(body, &mut loop_env, env, fn_defs, next_sample_id, out);
                let merged = merge_entropy_envs(entropy, &[entropy.clone(), loop_env]);
                *entropy = merged;
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                visit_expr_keys(&cond.node, entropy, env, fn_defs, out);
                let mut then_env = entropy.clone();
                visit_stmt_keys(then_branch, &mut then_env, env, fn_defs, next_sample_id, out);
                let mut else_env = entropy.clone();
                if let Some(eb) = else_branch {
                    visit_stmt_keys(eb, &mut else_env, env, fn_defs, next_sample_id, out);
                }
                let merged = merge_entropy_envs(entropy, &[then_env, else_env]);
                *entropy = merged;
            }
            Stmt::Match { scrutinee, arms } => {
                visit_expr_keys(&scrutinee.node, entropy, env, fn_defs, out);
                if !arms.is_empty() {
                    let mut branch_envs = Vec::with_capacity(arms.len());
                    for (_, body) in arms {
                        let mut arm_env = entropy.clone();
                        visit_stmt_keys(body, &mut arm_env, env, fn_defs, next_sample_id, out);
                        branch_envs.push(arm_env);
                    }
                    let merged = merge_entropy_envs(entropy, &branch_envs);
                    *entropy = merged;
                }
            }
            Stmt::Expr(e) => visit_expr_keys(&e.node, entropy, env, fn_defs, out),
            _ => {}
        }
    }
}

/// Derive the minimum key entropy observed inside a scheme method body by
/// seeding every typed parameter with its bit width and tracing `Stmt::Sample`
/// and `Stmt::Assign` through keyed catalog primitive calls.
pub(crate) fn scheme_method_keyspace_bits_with_fns(
    params: &[Param],
    body: &[Spanned<Stmt>],
    env: &NumericEnv,
    fn_defs: &FnDefs,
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
                    const_u128: None,
                    neg_of: None,
                    const_factor: None,
                    tuple_elems: None,
                    list_elems: None,
                },
            );
        }
    }
    let mut keys = Vec::new();
    let mut next_sample_id = 0usize;
    visit_stmt_keys(body, &mut entropy, env, fn_defs, &mut next_sample_id, &mut keys);
    keys.into_iter()
        .filter(|b| b.is_finite() && *b >= 0.0)
        .reduce(f64::min)
}

/// Derive the minimum key entropy observed in a game body by tracing `key`
/// arguments passed to catalogued keyed primitives back to sampled/assigned
/// variables using independent-source entropy tracking.
pub(crate) fn game_keyspace_bits_with_fns(
    body: &[Spanned<Stmt>],
    env: &NumericEnv,
    fn_defs: &FnDefs,
) -> Option<f64> {
    let mut entropy = EntropyEnv::new();
    let mut keys = Vec::new();
    let mut next_sample_id = 0usize;
    visit_stmt_keys(body, &mut entropy, env, fn_defs, &mut next_sample_id, &mut keys);
    keys.into_iter()
        .filter(|b| b.is_finite() && *b >= 0.0)
        .reduce(f64::min)
}

pub fn game_keyspace_bits(body: &[Spanned<Stmt>], env: &NumericEnv) -> Option<f64> {
    game_keyspace_bits_with_fns(body, env, &FnDefs::new())
}
