use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{BinOp, Expr, UnaryOp};

use super::eval::eval_const_exact_with_consts;
use super::exact_rat::ExactRat;
use super::format::format_expr_compact;
use super::sym_coeff::{format_mono, SymCoeff};

pub(super) fn expr_as_sym_coeff(expr: &Expr) -> Option<SymCoeff> {
    let empty = BTreeMap::new();
    let mut visiting = BTreeSet::new();
    let mut cycle_hit = None;
    expr_as_sym_coeff_with_consts(expr, &empty, &mut visiting, &mut cycle_hit)
}

pub(super) fn expr_as_sym_coeff_with_consts(
    expr: &Expr,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
    cycle_hit: &mut Option<String>,
) -> Option<SymCoeff> {
    if let Some(v) = eval_const_exact_with_consts(expr, consts, visiting, cycle_hit) {
        return Some(SymCoeff::constant_exact(v));
    }
    if cycle_hit.is_some() {
        return None;
    }
    match expr {
        Expr::Ident(id) => {
            if let Some(rhs) = consts.get(id) {
                if !visiting.insert(id.clone()) {
                    if cycle_hit.is_none() {
                        *cycle_hit = Some(id.clone());
                    }
                    return None;
                }
                let res = expr_as_sym_coeff_with_consts(rhs, consts, visiting, cycle_hit);
                visiting.remove(id);
                return res;
            }
            Some(SymCoeff::var(id.clone()))
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => Some(
            expr_as_sym_coeff_with_consts(&inner.node, consts, visiting, cycle_hit)?
                .scale_exact(&ExactRat::from_i64(-1)),
        ),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => Some(
            expr_as_sym_coeff_with_consts(&lhs.node, consts, visiting, cycle_hit)?
                .mul(&expr_as_sym_coeff_with_consts(&rhs.node, consts, visiting, cycle_hit)?),
        ),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let mut l = expr_as_sym_coeff_with_consts(&lhs.node, consts, visiting, cycle_hit)?;
            l.add_assign(&expr_as_sym_coeff_with_consts(&rhs.node, consts, visiting, cycle_hit)?);
            Some(l)
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            let mut l = expr_as_sym_coeff_with_consts(&lhs.node, consts, visiting, cycle_hit)?;
            let r = expr_as_sym_coeff_with_consts(&rhs.node, consts, visiting, cycle_hit)?
                .scale_exact(&ExactRat::from_i64(-1));
            l.add_assign(&r);
            Some(l)
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            if let Some(p) = eval_const_exact_with_consts(&rhs.node, consts, visiting, cycle_hit) {
                if let Some(pi) = p.to_i64_if_int() {
                    if pi >= 0 && pi <= 32 {
                        let base =
                            expr_as_sym_coeff_with_consts(&lhs.node, consts, visiting, cycle_hit)?;
                        return base.pow_u32(pi as u32);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

pub(super) fn parse_pow2_expr_with_consts(
    expr: &Expr,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
    cycle_hit: &mut Option<String>,
) -> Option<(String, i32)> {
    // Recognize any pure constant expression equal to 2^k for k >= 16,
    // e.g. `2^(64 + 64)`, `2^64 * 2^64`, or `2^L` where `const L = 128`.
    if let Some(val) = eval_const_exact_with_consts(expr, consts, visiting, cycle_hit) {
        if !val.is_neg() && val.den.is_one() {
            if let Some(k) = val.num.exact_pow2_exp() {
                if k >= 16 {
                    return Some((format!("{k}"), 0));
                }
            }
        }
    }
    if cycle_hit.is_some() {
        return None;
    }
    let Expr::Binary {
        op: BinOp::Pow,
        lhs,
        rhs,
    } = expr
    else {
        return None;
    };
    let base = eval_const_exact_with_consts(&lhs.node, consts, visiting, cycle_hit)?;
    if base != ExactRat::from_i64(2) {
        return None;
    }
    match &rhs.node {
        Expr::Ident(sym) => {
            if cycle_hit.is_some() {
                return None;
            }
            Some((sym.clone(), 0))
        }
        Expr::Int(n) if *n >= 16 => Some((format!("{n}"), 0)),
        Expr::Binary {
            op: BinOp::Add,
            lhs: rl,
            rhs: rr,
        } => {
            if let (Expr::Ident(sym), Some(off)) = (
                &rl.node,
                eval_const_exact_with_consts(&rr.node, consts, visiting, cycle_hit),
            ) {
                if cycle_hit.is_none() && !consts.contains_key(sym) {
                    let off_i = off.to_i64_if_int().and_then(|v| i32::try_from(v).ok())?;
                    return Some((sym.clone(), off_i));
                }
            }
            if cycle_hit.is_some() {
                return None;
            }
            if let (Some(off), Expr::Ident(sym)) = (
                eval_const_exact_with_consts(&rl.node, consts, visiting, cycle_hit),
                &rr.node,
            ) {
                if cycle_hit.is_none() && !consts.contains_key(sym) {
                    let off_i = off.to_i64_if_int().and_then(|v| i32::try_from(v).ok())?;
                    return Some((sym.clone(), off_i));
                }
            }
            None
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs: rl,
            rhs: rr,
        } => {
            if let (Expr::Ident(sym), Some(off)) = (
                &rl.node,
                eval_const_exact_with_consts(&rr.node, consts, visiting, cycle_hit),
            ) {
                if cycle_hit.is_none() && !consts.contains_key(sym) {
                    let off_i = off.to_i64_if_int().and_then(|v| i32::try_from(v).ok())?;
                    return Some((sym.clone(), off_i.checked_neg()?));
                }
            }
            None
        }
        _ => None,
    }
}

pub(super) fn split_pow2_and_den_poly(
    expr: &Expr,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
    cycle_hit: &mut Option<String>,
) -> Option<((String, i32), SymCoeff)> {
    fn collect_mul<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
        if let Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } = e
        {
            collect_mul(&lhs.node, out);
            collect_mul(&rhs.node, out);
        } else {
            out.push(e);
        }
    }
    let mut factors = Vec::new();
    collect_mul(expr, &mut factors);
    if factors.len() < 2 {
        return None;
    }
    let mut pow2_bits: u32 = 0;
    let mut sym_pow2: Option<(String, i32)> = None;
    let mut den_poly = SymCoeff::constant_exact(ExactRat::one());
    let mut has_non_pow2 = false;

    for f in factors {
        if let Some(val) = eval_const_exact_with_consts(f, consts, visiting, cycle_hit) {
            if cycle_hit.is_some() {
                return None;
            }
            if !val.is_neg() && val.den.is_one() {
                if let Some(k) = val.num.exact_pow2_exp().filter(|&k| k > 0) {
                    pow2_bits = pow2_bits.checked_add(k)?;
                    continue;
                }
            }
            den_poly = den_poly.mul(&SymCoeff::constant_exact(val));
            has_non_pow2 = true;
            continue;
        }
        if cycle_hit.is_some() {
            return None;
        }
        if sym_pow2.is_none() {
            if let Some((sym, off)) = parse_pow2_expr_with_consts(f, consts, visiting, cycle_hit) {
                if cycle_hit.is_some() {
                    return None;
                }
                if let Ok(b) = sym.parse::<u32>() {
                    let eff = i32::try_from(b).ok()?.checked_add(off)?;
                    if eff > 0 {
                        pow2_bits = pow2_bits.checked_add(eff as u32)?;
                        continue;
                    }
                } else {
                    sym_pow2 = Some((sym, off));
                    continue;
                }
            }
            if cycle_hit.is_some() {
                return None;
            }
        }
        let fp = expr_as_sym_coeff_with_consts(f, consts, visiting, cycle_hit)?;
        if cycle_hit.is_some() {
            return None;
        }
        den_poly = den_poly.mul(&fp);
        has_non_pow2 = true;
    }

    if !has_non_pow2 || den_poly.is_zero() {
        return None;
    }
    if let Some((sym, off)) = sym_pow2 {
        let off_total = off.checked_add(i32::try_from(pow2_bits).ok()?)?;
        Some(((sym, off_total), den_poly))
    } else if pow2_bits >= 16 && pow2_bits <= 16_384 {
        Some(((pow2_bits.to_string(), 0), den_poly))
    } else {
        None
    }
}

pub(super) fn exact_div_by_monomial(num_poly: &SymCoeff, den_poly: &SymCoeff) -> Option<SymCoeff> {
    if num_poly.exact_terms.is_empty() || den_poly.exact_terms.len() != 1 {
        return None;
    }
    let (d_mono, d_coeff) = den_poly.exact_terms.iter().next()?;
    if !d_coeff.is_pos() {
        return None;
    }
    let mut out = SymCoeff::default();
    for (n_mono, n_coeff) in &num_poly.exact_terms {
        let mut q_mono = n_mono.clone();
        for (var, &dp) in d_mono {
            let cur = q_mono.get(var).copied().unwrap_or(0);
            if cur < dp {
                return None;
            }
            if cur == dp {
                q_mono.remove(var);
            } else {
                q_mono.insert(var.clone(), cur - dp);
            }
        }
        let q_coeff = n_coeff.div(d_coeff)?;
        if !q_coeff.is_zero() {
            out.exact_terms.insert(q_mono, q_coeff);
        }
    }
    out.sync_f64_cache();
    Some(out)
}

pub(super) fn poly_to_coeff_and_numer(poly: &SymCoeff) -> (ExactRat, String) {
    if poly.is_zero() {
        return (ExactRat::zero(), "0".to_string());
    }
    if poly.exact_terms.len() == 1 {
        if let Some((mono, val)) = poly.exact_terms.iter().next() {
            let mstr = format_mono(mono);
            if mstr.is_empty() {
                return (val.clone(), "1".to_string());
            }
            return (val.clone(), mstr);
        }
    }
    (ExactRat::one(), poly.format_inline())
}

pub(super) fn parse_numer_as_poly(s: &str) -> Option<SymCoeff> {
    let parsed = proofoven_syntax::parse_expr(s.trim()).ok()?;
    expr_as_sym_coeff(&parsed.node)
}

pub(super) fn normalize_numer_expr_with_consts(
    expr: &Expr,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
    cycle_hit: &mut Option<String>,
) -> (ExactRat, String) {
    match expr {
        // Preserve compact `(delta + q_H)^2` and `(q * delta)^2` forms so `estimator.rs`
        // recognizes squared collision terms, while `numer_poly_consume` still expands
        // both sides to exact `SymCoeff` polynomials during `check_le` (`AUD-PRV-4`).
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            let mut terms = Vec::new();
            collect_add_terms_with_consts(&lhs.node, consts, visiting, cycle_hit, &mut terms);
            if cycle_hit.is_some() {
                return (ExactRat::one(), format_expr_compact(expr));
            }
            terms.sort();
            let base_str = if terms.len() == 1 {
                if matches!(lhs.node, Expr::Binary { .. } | Expr::Unary { .. }) {
                    format!("({})", terms[0])
                } else {
                    terms[0].clone()
                }
            } else {
                format!("({})", terms.join(" + "))
            };
            let exp_str = if let Some(e) =
                eval_const_exact_with_consts(&rhs.node, consts, visiting, cycle_hit)
            {
                let formatted = e.format_exact();
                if e.is_neg() || !e.is_integer() {
                    format!("({formatted})")
                } else {
                    formatted
                }
            } else {
                if cycle_hit.is_some() {
                    return (ExactRat::one(), format_expr_compact(expr));
                }
                let raw = format_expr_compact(&rhs.node);
                if matches!(rhs.node, Expr::Binary { .. } | Expr::Unary { .. }) {
                    format!("({raw})")
                } else {
                    raw
                }
            };
            (ExactRat::one(), format!("{base_str}^{exp_str}"))
        }
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            if let Some(c) = eval_const_exact_with_consts(&lhs.node, consts, visiting, cycle_hit) {
                if cycle_hit.is_some() {
                    return (ExactRat::one(), format_expr_compact(expr));
                }
                let (rc, rn) =
                    normalize_numer_expr_with_consts(&rhs.node, consts, visiting, cycle_hit);
                return (c.mul(&rc), rn);
            }
            if cycle_hit.is_some() {
                return (ExactRat::one(), format_expr_compact(expr));
            }
            if let Some(c) = eval_const_exact_with_consts(&rhs.node, consts, visiting, cycle_hit) {
                if cycle_hit.is_some() {
                    return (ExactRat::one(), format_expr_compact(expr));
                }
                let (lc, ln) =
                    normalize_numer_expr_with_consts(&lhs.node, consts, visiting, cycle_hit);
                return (c.mul(&lc), ln);
            }
            if cycle_hit.is_some() {
                return (ExactRat::one(), format_expr_compact(expr));
            }
            if let Some(poly) =
                expr_as_sym_coeff_with_consts(expr, consts, visiting, cycle_hit)
            {
                if cycle_hit.is_some() {
                    return (ExactRat::one(), format_expr_compact(expr));
                }
                return poly_to_coeff_and_numer(&poly);
            }
            (ExactRat::one(), format_expr_compact(expr))
        }
        _ => {
            // Normalize linear sums like `q_H + q_H -> (2, "q_H")` (`AUD-PRV-01`, `AUD-BOUND-02`).
            if let Some(poly) = expr_as_sym_coeff_with_consts(expr, consts, visiting, cycle_hit) {
                if cycle_hit.is_some() {
                    return (ExactRat::one(), format_expr_compact(expr));
                }
                return poly_to_coeff_and_numer(&poly);
            }
            (ExactRat::one(), format_expr_compact(expr))
        }
    }
}

fn collect_add_terms_with_consts(
    expr: &Expr,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
    cycle_hit: &mut Option<String>,
    out: &mut Vec<String>,
) {
    match expr {
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            collect_add_terms_with_consts(&lhs.node, consts, visiting, cycle_hit, out);
            collect_add_terms_with_consts(&rhs.node, consts, visiting, cycle_hit, out);
        }
        Expr::Ident(id) => {
            if let Some(val) = eval_const_exact_with_consts(expr, consts, visiting, cycle_hit) {
                out.push(val.format_exact());
            } else {
                out.push(id.clone());
            }
        }
        _ => {
            if let Some(poly) = expr_as_sym_coeff_with_consts(expr, consts, visiting, cycle_hit) {
                out.push(poly.format_inline());
            } else {
                out.push(format_expr_compact(expr));
            }
        }
    }
}

