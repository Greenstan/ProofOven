use num_bigint::BigUint;
use proofoven_syntax::{BinOp, Expr, UnaryOp};
use std::collections::BTreeMap;

use super::biterm::BiTerm;
use super::lower_api::{OvenLowerCtx, MAX_FOR_UNROLL};
use super::lower_proto::{
    flatten_qualified_ident, is_pure_no_diff_expr, is_typed_const_pub, oven_callee_name,
    parse_bool_term, parse_int_term,
};

pub(super) fn eval_const_int_expr(
    expr: &Expr,
    party: &str,
    fn_env: Option<&BTreeMap<String, BiTerm>>,
    ctx: &mut OvenLowerCtx,
) -> Option<i128> {
    match expr {
        Expr::Int(n) => Some(*n),
        Expr::BigInt(s) => s.replace('_', "").parse::<i128>().ok(),
        Expr::Ident(id) => {
            if let Some(env) = fn_env {
                if let Some(bt) = env.get(id) {
                    return if bt.left == bt.right {
                        parse_int_term(&bt.left)
                    } else {
                        None
                    };
                }
            } else {
                if ctx.party_bound.get(party).is_some_and(|b| b.contains(id)) {
                    return None;
                }
                if let Some(bt) = ctx.loop_bindings.get(id) {
                    return if bt.left == bt.right {
                        parse_int_term(&bt.left)
                    } else {
                        None
                    };
                }
            }
            let (qname, cexpr) = ctx.lookup_scoped_const(id)?;
            if ctx.const_stack.contains(&qname) {
                return None;
            }
            ctx.const_stack.push(qname);
            let res = eval_const_int_expr(&cexpr, party, None, ctx);
            ctx.const_stack.pop();
            res
        }
        Expr::Field { .. } => {
            let qname = flatten_qualified_ident(expr)?;
            let (key, cexpr) = ctx.lookup_scoped_const(&qname)?;
            if ctx.const_stack.contains(&key) {
                return None;
            }
            ctx.const_stack.push(key);
            let res = eval_const_int_expr(&cexpr, party, None, ctx);
            ctx.const_stack.pop();
            res
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => eval_const_int_expr(&inner.node, party, fn_env, ctx).and_then(|v| v.checked_neg()),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_int_expr(&lhs.node, party, fn_env, ctx)?;
            let r = eval_const_int_expr(&rhs.node, party, fn_env, ctx)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::Div => (r != 0).then(|| l.checked_div(r)).flatten(),
                BinOp::Mod => (r != 0).then(|| l.checked_rem(r)).flatten(),
                BinOp::BitAnd => Some(l & r),
                BinOp::BitOr => Some(l | r),
                BinOp::Xor => Some(l ^ r),
                BinOp::Shl => u32::try_from(r)
                    .ok()
                    .filter(|&sh| sh < 128)
                    .and_then(|sh| l.checked_shl(sh)),
                BinOp::Shr => u32::try_from(r)
                    .ok()
                    .filter(|&sh| sh < 128)
                    .and_then(|sh| l.checked_shr(sh)),
                _ => None,
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => match eval_decidable_cond(&cond.node, party, fn_env, ctx)? {
            true => eval_const_int_expr(&then_expr.node, party, fn_env, ctx),
            false => eval_const_int_expr(&else_expr.node, party, fn_env, ctx),
        },
        _ => None,
    }
}

fn eval_const_bool_expr(
    expr: &Expr,
    party: &str,
    fn_env: Option<&BTreeMap<String, BiTerm>>,
    ctx: &mut OvenLowerCtx,
) -> Option<bool> {
    match expr {
        Expr::Bool(b) => Some(*b),
        Expr::Ident(id) => {
            if let Some(env) = fn_env {
                if let Some(bt) = env.get(id) {
                    return if bt.left == bt.right {
                        parse_bool_term(&bt.left)
                    } else {
                        None
                    };
                }
            } else {
                if ctx.party_bound.get(party).is_some_and(|b| b.contains(id)) {
                    return None;
                }
                if let Some(bt) = ctx.loop_bindings.get(id) {
                    return if bt.left == bt.right {
                        parse_bool_term(&bt.left)
                    } else {
                        None
                    };
                }
            }
            let (qname, cexpr) = ctx.lookup_scoped_const(id)?;
            if ctx.const_stack.contains(&qname) {
                return None;
            }
            ctx.const_stack.push(qname);
            let res = eval_const_bool_expr(&cexpr, party, None, ctx);
            ctx.const_stack.pop();
            res
        }
        Expr::Field { .. } => {
            let qname = flatten_qualified_ident(expr)?;
            let (key, cexpr) = ctx.lookup_scoped_const(&qname)?;
            if ctx.const_stack.contains(&key) {
                return None;
            }
            ctx.const_stack.push(key);
            let res = eval_const_bool_expr(&cexpr, party, None, ctx);
            ctx.const_stack.pop();
            res
        }
        _ => None,
    }
}

fn try_lower_pure_atom_const(
    expr: &Expr,
    party: &str,
    fn_env: Option<&BTreeMap<String, BiTerm>>,
    ctx: &mut OvenLowerCtx,
) -> Option<BiTerm> {
    if let Some(n) = eval_const_int_expr(expr, party, fn_env, ctx) {
        return Some(BiTerm::pub_const(format!("int:{n}")));
    }
    if let Some(b) = eval_const_bool_expr(expr, party, fn_env, ctx) {
        return Some(BiTerm::pub_const(format!("bool:{b}")));
    }
    match expr {
        Expr::Str(s) => Some(BiTerm::pub_const(format!("str:{s}"))),
        Expr::Bits { raw, width } => Some(BiTerm::pub_const(canonical_bits_const(raw, *width))),
        Expr::HexBytes(bs) => Some(BiTerm::pub_const(format!("hex:{}", hex_encode_bytes(bs)))),
        Expr::Float(f) => {
            let norm = if *f == 0.0 { 0.0 } else { *f };
            Some(BiTerm::pub_const(format!("float:{norm}")))
        }
        Expr::Ident(id) => {
            if let Some(env) = fn_env {
                if let Some(bt) = env.get(id) {
                    return (bt.left == bt.right).then(|| bt.clone());
                }
            } else {
                if ctx.party_bound.get(party).is_some_and(|b| b.contains(id)) {
                    return None;
                }
                if let Some(bt) = ctx.loop_bindings.get(id) {
                    return (bt.left == bt.right).then(|| bt.clone());
                }
            }
            if ctx.lookup_scoped_const(id).is_some() {
                return None;
            }
            Some(BiTerm::pub_const(format!("ident:{id}")))
        }
        Expr::Binary {
            op: BinOp::Sub | BinOp::Xor,
            lhs,
            rhs,
        } if is_pure_no_diff_expr(&lhs.node) && lhs.node == rhs.node => {
            Some(BiTerm::pub_const("int:0"))
        }
        _ => None,
    }
}

pub(super) fn eval_decidable_cond(
    cond: &Expr,
    party: &str,
    fn_env: Option<&BTreeMap<String, BiTerm>>,
    ctx: &mut OvenLowerCtx,
) -> Option<bool> {
    if let Some(b) = eval_const_bool_expr(cond, party, fn_env, ctx) {
        return Some(b);
    }
    match cond {
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => eval_decidable_cond(&inner.node, party, fn_env, ctx).map(|b| !b),
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            let a = eval_decidable_cond(&lhs.node, party, fn_env, ctx)?;
            let b = eval_decidable_cond(&rhs.node, party, fn_env, ctx)?;
            Some(a && b)
        }
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => {
            let a = eval_decidable_cond(&lhs.node, party, fn_env, ctx)?;
            let b = eval_decidable_cond(&rhs.node, party, fn_env, ctx)?;
            Some(a || b)
        }
        Expr::Binary {
            op: BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge,
            lhs,
            rhs,
        } => {
            let op = match cond {
                Expr::Binary { op, .. } => *op,
                _ => unreachable!(),
            };
            if let (Some(l), Some(r)) = (
                eval_const_int_expr(&lhs.node, party, fn_env, ctx),
                eval_const_int_expr(&rhs.node, party, fn_env, ctx),
            ) {
                return Some(match op {
                    BinOp::Eq => l == r,
                    BinOp::Ne => l != r,
                    BinOp::Lt => l < r,
                    BinOp::Le => l <= r,
                    BinOp::Gt => l > r,
                    BinOp::Ge => l >= r,
                    _ => unreachable!(),
                });
            }
            if is_pure_no_diff_expr(&lhs.node) && lhs.node == rhs.node {
                return Some(matches!(op, BinOp::Eq | BinOp::Le | BinOp::Ge));
            }
            if matches!(op, BinOp::Eq | BinOp::Ne) {
                if let (Some(lt), Some(rt)) = (
                    try_lower_pure_atom_const(&lhs.node, party, fn_env, ctx),
                    try_lower_pure_atom_const(&rhs.node, party, fn_env, ctx),
                ) {
                    if lt.left == lt.right
                        && rt.left == rt.right
                        && is_typed_const_pub(&lt.left)
                        && is_typed_const_pub(&rt.left)
                    {
                        let eq = lt.left == rt.left;
                        return Some(if op == BinOp::Eq { eq } else { !eq });
                    }
                }
            }
            None
        }
        Expr::IfExpr {
            cond: c,
            then_expr,
            else_expr,
        } => match eval_decidable_cond(&c.node, party, fn_env, ctx)? {
            true => eval_decidable_cond(&then_expr.node, party, fn_env, ctx),
            false => eval_decidable_cond(&else_expr.node, party, fn_env, ctx),
        },
        _ => None,
    }
}

pub(super) fn eval_concrete_for_iter(iter: &Expr, ctx: &mut OvenLowerCtx) -> Result<Vec<Expr>, String> {
    match iter {
        Expr::List(elems) => {
            if elems.len() > MAX_FOR_UNROLL {
                return Err(format!(
                    "for-loop list length ({}) exceeds unroll cap ({MAX_FOR_UNROLL})",
                    elems.len()
                ));
            }
            Ok(elems.iter().map(|e| e.node.clone()).collect())
        }
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            let s = eval_const_int_expr(&start.node, "", None, ctx)
                .ok_or_else(|| "for-loop range start is not a constant integer".to_string())?;
            let e = eval_const_int_expr(&end.node, "", None, ctx)
                .ok_or_else(|| "for-loop range end is not a constant integer".to_string())?;
            let span = if *inclusive {
                e.checked_sub(s).and_then(|d| d.checked_add(1))
            } else {
                e.checked_sub(s)
            }
            .ok_or_else(|| "for-loop range overflows integer bounds".to_string())?;
            if span <= 0 {
                return Ok(Vec::new());
            }
            if span > MAX_FOR_UNROLL as i128 {
                return Err(format!(
                    "for-loop range length ({span}) exceeds unroll cap ({MAX_FOR_UNROLL})"
                ));
            }
            Ok((0..span).map(|offset| Expr::Int(s + offset)).collect())
        }
        _ => Err("for-loop iterator is not a concrete finite list or constant range".to_string()),
    }
}

pub(super) fn extract_singleton_dist_expr(
    dist: &Expr,
    party: &str,
    ctx: &mut OvenLowerCtx,
) -> Option<Expr> {
    match dist {
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            if let (Some(s), Some(e)) = (
                eval_const_int_expr(&start.node, party, None, ctx),
                eval_const_int_expr(&end.node, party, None, ctx),
            ) {
                if (*inclusive && s == e) || (!*inclusive && e.checked_sub(s) == Some(1)) {
                    return Some(Expr::Int(s));
                }
            } else if *inclusive && is_pure_no_diff_expr(&start.node) && start.node == end.node {
                return Some(start.node.clone());
            }
            None
        }
        Expr::List(elems) | Expr::Set(elems) if elems.len() == 1 => Some(elems[0].node.clone()),
        Expr::Call { callee, args, .. } => {
            let tail_lc = oven_callee_name(&callee.node)
                .rsplit('.')
                .next()
                .unwrap_or("")
                .to_ascii_lowercase();
            if matches!(
                tail_lc.as_str(),
                "uniform" | "sample_uniform" | "rand_range" | "choose"
            ) && args.iter().all(|a| a.name.is_none())
            {
                match args.as_slice() {
                    [single] => extract_singleton_dist_expr(&single.value.node, party, ctx),
                    [lo, hi] => {
                        if let (Some(s), Some(e)) = (
                            eval_const_int_expr(&lo.value.node, party, None, ctx),
                            eval_const_int_expr(&hi.value.node, party, None, ctx),
                        ) {
                            if s == e {
                                return Some(Expr::Int(s));
                            }
                        } else if is_pure_no_diff_expr(&lo.value.node)
                            && lo.value.node == hi.value.node
                        {
                            return Some(lo.value.node.clone());
                        }
                        None
                    }
                    _ => None,
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn canonical_bits_const(raw: &str, width: Option<usize>) -> String {
    let cleaned = raw.trim().replace('_', "");
    let parsed = if let Some(hex) = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
    {
        BigUint::parse_bytes(hex.as_bytes(), 16)
    } else if let Some(bin) = cleaned
        .strip_prefix("0b")
        .or_else(|| cleaned.strip_prefix("0B"))
    {
        BigUint::parse_bytes(bin.as_bytes(), 2)
    } else if let Some(oct) = cleaned
        .strip_prefix("0o")
        .or_else(|| cleaned.strip_prefix("0O"))
    {
        BigUint::parse_bytes(oct.as_bytes(), 8)
    } else {
        BigUint::parse_bytes(cleaned.as_bytes(), 10)
    };
    let width_str = width.map_or_else(|| "none".to_string(), |w| w.to_string());
    match parsed {
        Some(mut val) => {
            if let Some(w) = width {
                if w == 0 {
                    val = BigUint::from(0u8);
                } else if w <= 4096 {
                    let mask = (BigUint::from(1u8) << w) - BigUint::from(1u8);
                    val &= mask;
                }
            }
            format!("bits:{width_str}:{val:x}")
        }
        None => format!("bits:{width_str}:{cleaned}"),
    }
}

pub(super) fn hex_encode_bytes(bs: &[u8]) -> String {
    let mut out = String::with_capacity(bs.len() * 2);
    for b in bs {
        use std::fmt::Write;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}
