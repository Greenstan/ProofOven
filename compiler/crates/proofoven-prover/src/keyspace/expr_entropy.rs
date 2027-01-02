//! Expression-level entropy propagation, casts, indexing, and bit slicing.

use proofoven_syntax::Expr;

use super::binary_arith::eval_binary_entropy;
use super::bit_intervals::{cap_sources_total, combine_sources, sum_sources, SourceMap};
use super::const_bits::ConstBits;
use super::control_flow::eval_fn_return_entropy;
use super::entropy_val::{
    canonical_expr_key, cap_by_width, slice_entropy_val, zero_const_entropy, zero_entropy,
    EntropyEnv, EntropyVal,
};
use super::type_dist::{callee_root_name, eval_expr_numeric};
use super::{FnDefs, NumericEnv, TypeAliasEnv, MAX_CONST_BITS};

pub(super) fn eval_const_bits_opt(expr: &Expr, env: &NumericEnv) -> Option<ConstBits> {
    match expr {
        Expr::Int(n) if *n >= 0 => Some(ConstBits::from_u128(*n as u128)),
        Expr::BigInt(s) => ConstBits::parse_str(s),
        Expr::Bits { raw, .. } => ConstBits::parse_str(raw),
        Expr::HexBytes(bs) => ConstBits::from_be_bytes(bs),
        _ => eval_expr_numeric(expr, env).and_then(|v| {
            if v.is_finite() && v >= 0.0 && (v - v.round()).abs() < 1e-9 && v <= (u128::MAX as f64)
            {
                Some(ConstBits::from_u128(v.round() as u128))
            } else {
                None
            }
        }),
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_conversion_builtin_entropy(
    callee_expr: &Expr,
    args: &[proofoven_syntax::CallArg],
    entropy: &EntropyEnv,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
    depth: usize,
    full_expr: &Expr,
) -> Option<EntropyVal> {
    let full = callee_root_name(callee_expr)?;
    let short = full.rsplit('.').next().unwrap_or(&full);
    if fn_defs.contains_key(&full) || fn_defs.contains_key(short) {
        return None;
    }
    let norm = proofoven_ir::assumptions::normalize_ident_key(short);
    let preserves_bit_order = match norm.as_str() {
        "int" | "nat" | "bits" | "bytes" | "word" | "byte" | "tobytesbe" | "frombytesbe" => true,
        "tobytesle" | "frombytesle" => false,
        _ => return None,
    };
    let first_arg = args.first()?;
    let mut ev = expr_entropy_val(&first_arg.value.node, entropy, env, aliases, fn_defs, depth)?;
    let explicit_width = match norm.as_str() {
        "byte" => Some(8.0),
        "bits" | "word" => args
            .get(1)
            .and_then(|a| eval_expr_numeric(&a.value.node, env))
            .filter(|w| w.is_finite() && *w >= 0.0),
        "tobytesbe" | "tobytesle" => args
            .get(1)
            .and_then(|a| eval_expr_numeric(&a.value.node, env))
            .filter(|w| w.is_finite() && *w >= 0.0)
            .map(|n| n * 8.0),
        _ => None,
    };
    if !preserves_bit_order {
        ev.bit_map = None;
    }
    if let Some(w) = explicit_width {
        let wu = if w >= (MAX_CONST_BITS as f64) {
            MAX_CONST_BITS as u64
        } else {
            w.round() as u64
        };
        if ev.max_width.is_some_and(|prev| w < prev) {
            ev = slice_entropy_val(ev, 0, wu, canonical_expr_key(full_expr));
        } else {
            ev.max_width = Some(w);
            ev.bits_upper = cap_by_width(ev.bits_upper.min(sum_sources(&ev.sources)), ev.max_width);
            ev.expr_key = Some(canonical_expr_key(full_expr));
        }
    } else {
        ev.expr_key = Some(canonical_expr_key(full_expr));
    }
    Some(ev)
}

pub(super) fn expr_entropy_val(
    expr: &Expr,
    entropy: &EntropyEnv,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
    depth: usize,
) -> Option<EntropyVal> {
    match expr {
        Expr::Ident(id) => match entropy.get(id) {
            Some(ev) => Some(ev.clone()),
            None => env.get(id).map(|&v| {
                let c = if v.is_finite()
                    && v >= 0.0
                    && (v - v.round()).abs() < 1e-9
                    && v <= (u128::MAX as f64)
                {
                    Some(ConstBits::from_u128(v.round() as u128))
                } else {
                    None
                };
                match c {
                    Some(cv) => zero_const_entropy(cv, Some(id.clone()), None),
                    None => zero_entropy(Some(id.clone()), None),
                }
            }),
        },
        Expr::Bits { raw, width } => match ConstBits::parse_str(raw) {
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
                    ConstBits::from_u128(*n as u128),
                    Some(canonical_expr_key(expr)),
                    None,
                ))
            } else {
                Some(zero_entropy(Some(canonical_expr_key(expr)), None))
            }
        }
        Expr::BigInt(s) => match ConstBits::parse_str(s) {
            Some(cv) => Some(zero_const_entropy(cv, Some(canonical_expr_key(expr)), None)),
            None => Some(zero_entropy(Some(canonical_expr_key(expr)), None)),
        },
        Expr::HexBytes(bs) => match ConstBits::from_be_bytes(bs) {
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
                .map(|x| expr_entropy_val(&x.node, entropy, env, aliases, fn_defs, depth))
                .collect();
            let elems = elems?;
            let mut sources = SourceMap::new();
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
                bit_map: None,
                expr_key: Some(canonical_expr_key(expr)),
                max_width: width_sum,
                const_bits: None,
                neg_of: None,
                const_factor: None,
                tuple_elems: Some(elems),
                list_elems: None,
            })
        }
        Expr::List(xs) => {
            let elems: Option<Vec<EntropyVal>> = xs
                .iter()
                .map(|x| expr_entropy_val(&x.node, entropy, env, aliases, fn_defs, depth))
                .collect();
            let elems = elems?;
            let mut sources = SourceMap::new();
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
                bit_map: None,
                expr_key: Some(canonical_expr_key(expr)),
                max_width: width_sum,
                const_bits: None,
                neg_of: None,
                const_factor: None,
                tuple_elems: None,
                list_elems: Some(elems),
            })
        }
        Expr::Binary { op, lhs, rhs } => {
            let l_raw = canonical_expr_key(&lhs.node);
            let r_raw = canonical_expr_key(&rhs.node);
            let l_opt = expr_entropy_val(&lhs.node, entropy, env, aliases, fn_defs, depth);
            let r_opt = expr_entropy_val(&rhs.node, entropy, env, aliases, fn_defs, depth);
            eval_binary_entropy(
                expr,
                op,
                &rhs.node,
                l_raw,
                r_raw,
                l_opt,
                r_opt,
                env,
            )
        }
        Expr::Unary { op, expr: inner } => {
            let mut ev = expr_entropy_val(&inner.node, entropy, env, aliases, fn_defs, depth)?;
            if matches!(op, proofoven_syntax::UnaryOp::Neg) {
                ev.neg_of = ev
                    .expr_key
                    .clone()
                    .or_else(|| Some(canonical_expr_key(&inner.node)));
                ev.bit_map = None;
                if !ev.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                    ev.const_bits = None;
                }
                ev.const_factor = None;
            }
            ev.expr_key = Some(canonical_expr_key(expr));
            Some(ev)
        }
        Expr::Index { base, index } => {
            let base_ev = expr_entropy_val(&base.node, entropy, env, aliases, fn_defs, depth)?;
            let idx_opt = eval_expr_numeric(&index.node, env)
                .filter(|f| f.is_finite() && *f >= 0.0 && (*f - f.round()).abs() < 1e-9)
                .map(|f| f.round() as u64);
            if let Some(elems) = base_ev
                .list_elems
                .as_ref()
                .or(base_ev.tuple_elems.as_ref())
                && let Some(idx_u) = idx_opt
                && let Some(el) = elems.get(idx_u as usize)
            {
                return Some(el.clone());
            }
            if let Some(idx_u) = idx_opt {
                return Some(slice_entropy_val(
                    base_ev,
                    idx_u.saturating_mul(8),
                    8,
                    canonical_expr_key(expr),
                ));
            }
            let max_width = Some(base_ev.max_width.map_or(8.0, |w| w.min(8.0)));
            let sources = cap_sources_total(&base_ev.sources, 8.0);
            let bits_upper = base_ev.bits_upper.min(8.0);
            Some(EntropyVal {
                bits_upper,
                sources,
                bit_map: None,
                expr_key: Some(canonical_expr_key(expr)),
                max_width,
                const_bits: None,
                neg_of: None,
                const_factor: None,
                tuple_elems: None,
                list_elems: None,
            })
        }
        Expr::Slice {
            base,
            start,
            end,
            inclusive,
        } => {
            let base_ev = expr_entropy_val(&base.node, entropy, env, aliases, fn_defs, depth)?;
            let lo = match start {
                Some(s) => eval_expr_numeric(&s.node, env),
                None => Some(0.0),
            };
            let hi = match end {
                Some(e) => {
                    eval_expr_numeric(&e.node, env).map(|v| if *inclusive { v + 1.0 } else { v })
                }
                None => base_ev.max_width.map(|w| w / 8.0),
            };
            if let (Some(lo_v), Some(hi_v)) = (lo, hi)
                && lo_v.is_finite()
                && hi_v.is_finite()
            {
                let start_bits = (lo_v.max(0.0) * 8.0).round() as u64;
                let width_bits = ((hi_v - lo_v).max(0.0) * 8.0).round() as u64;
                Some(slice_entropy_val(
                    base_ev,
                    start_bits,
                    width_bits,
                    canonical_expr_key(expr),
                ))
            } else {
                Some(EntropyVal {
                    bits_upper: base_ev.bits_upper,
                    sources: base_ev.sources,
                    bit_map: None,
                    expr_key: Some(canonical_expr_key(expr)),
                    max_width: base_ev.max_width,
                    const_bits: None,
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
            // EVL-10: `a[i : w]` lowers to `__bit_slice(a, i, w)` where `i` is bit offset
            // and `w` is bit width.
            let base_ev =
                expr_entropy_val(&args[0].value.node, entropy, env, aliases, fn_defs, depth)?;
            let start_opt = eval_expr_numeric(&args[1].value.node, env)
                .filter(|s| s.is_finite() && *s >= 0.0)
                .map(|s| s.round() as u64);
            let width_opt = eval_expr_numeric(&args[2].value.node, env)
                .filter(|w| w.is_finite() && *w >= 0.0)
                .map(|w| w.round() as u64);
            if let (Some(start_bits), Some(width_bits)) = (start_opt, width_opt) {
                Some(slice_entropy_val(
                    base_ev,
                    start_bits,
                    width_bits,
                    canonical_expr_key(expr),
                ))
            } else if let Some(width_bits) = width_opt {
                let wf = width_bits as f64;
                let max_width = Some(base_ev.max_width.map_or(wf, |prev| prev.min(wf)));
                let sources = cap_sources_total(&base_ev.sources, wf);
                Some(EntropyVal {
                    bits_upper: cap_by_width(base_ev.bits_upper.min(wf), max_width),
                    sources,
                    bit_map: None,
                    expr_key: Some(canonical_expr_key(expr)),
                    max_width,
                    const_bits: None,
                    neg_of: None,
                    const_factor: None,
                    tuple_elems: None,
                    list_elems: None,
                })
            } else {
                Some(EntropyVal {
                    bits_upper: base_ev.bits_upper,
                    sources: base_ev.sources,
                    bit_map: None,
                    expr_key: Some(canonical_expr_key(expr)),
                    max_width: base_ev.max_width,
                    const_bits: None,
                    neg_of: None,
                    const_factor: None,
                    tuple_elems: None,
                    list_elems: None,
                })
            }
        }
        Expr::Call { callee, args, .. } => eval_conversion_builtin_entropy(
            &callee.node,
            args,
            entropy,
            env,
            aliases,
            fn_defs,
            depth,
            expr,
        )
        .or_else(|| {
            eval_fn_return_entropy(&callee.node, args, entropy, env, aliases, fn_defs, depth)
        }),
        _ => None,
    }
}
