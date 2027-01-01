use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{BinOp, Expr};

use super::bound_expr::{BoundExpr, StatTerm};
use super::eval::{apply_sqrt, eval_const_exact_with_consts};
use super::exact_rat::ExactRat;
use super::format::format_expr_compact;
use super::normalize::{
    exact_div_by_monomial, expr_as_sym_coeff_with_consts, normalize_numer_expr_with_consts,
    parse_numer_as_poly, parse_pow2_expr_with_consts, poly_to_coeff_and_numer,
    split_pow2_and_den_poly,
};
use super::parse::{invalid_cyclic_const_bound, parse_bound_ast_polarity};
use super::sym_coeff::SymCoeff;

pub(super) fn parse_bound_mul(
    lhs: &Expr,
    rhs: &Expr,
    upper: bool,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
) -> BoundExpr {
    let mut cycle_hit = None;
    if let (Some(lv), Some(rv)) = (
        eval_const_exact_with_consts(lhs, consts, visiting, &mut cycle_hit),
        eval_const_exact_with_consts(rhs, consts, visiting, &mut cycle_hit),
    ) {
        if let Some(cyc) = cycle_hit {
            return invalid_cyclic_const_bound(&cyc);
        }
        return BoundExpr::constant_exact(lv.mul(&rv));
    }
    if let Some(cyc) = cycle_hit {
        return invalid_cyclic_const_bound(&cyc);
    }
    // Normalize `(k / 2^n) * poly` and `poly * (k / 2^n)` (`n >= 16`) directly into
    // `Pow2Ratio` without splitting mixed-sign polynomials like `q_V * (q_V - 1)`
    // (`Opus:RT-7-2`).
    if let Some(lv) =
        eval_const_exact_with_consts(lhs, consts, visiting, &mut cycle_hit)
    {
        if cycle_hit.is_none() && lv.den.exact_pow2_exp().is_some_and(|k| k >= 16) {
            if let Some(poly) =
                expr_as_sym_coeff_with_consts(rhs, consts, visiting, &mut cycle_hit)
            {
                if let Some(cyc) = cycle_hit {
                    return invalid_cyclic_const_bound(&cyc);
                }
                return BoundExpr::constant_exact(lv).mul_by_coeff(&poly);
            }
        }
    }
    if let Some(cyc) = cycle_hit {
        return invalid_cyclic_const_bound(&cyc);
    }
    if let Some(rv) =
        eval_const_exact_with_consts(rhs, consts, visiting, &mut cycle_hit)
    {
        if cycle_hit.is_none() && rv.den.exact_pow2_exp().is_some_and(|k| k >= 16) {
            if let Some(poly) =
                expr_as_sym_coeff_with_consts(lhs, consts, visiting, &mut cycle_hit)
            {
                if let Some(cyc) = cycle_hit {
                    return invalid_cyclic_const_bound(&cyc);
                }
                return BoundExpr::constant_exact(rv).mul_by_coeff(&poly);
            }
        }
    }
    if let Some(cyc) = cycle_hit {
        return invalid_cyclic_const_bound(&cyc);
    }
    // RT3-W1-01 + RT4-W1-04: Sound polarity-aware multiplication by a symbolic coefficient.
    // Split mixed-sign coefficients `c = c_pos + c_neg` so positive terms keep `upper`
    // polarity while negative terms flip to `!upper` (prevents `(q - 1) * max(A, B)` from
    // inflating `max(A, B)` to `A + B` on RHS, while preserving negative terms for `W1-P2-19`).
    let mul_with_sym_polarity =
        |c: &SymCoeff, other: &Expr, visiting: &mut BTreeSet<String>| -> BoundExpr {
            if !c.has_negative_term() {
                return parse_bound_ast_polarity(other, upper, consts, visiting)
                    .mul_by_coeff(c);
            }
            let all_neg = !c.exact_terms.is_empty()
                && c.exact_terms.values().all(ExactRat::is_neg);
            if all_neg {
                return parse_bound_ast_polarity(other, !upper, consts, visiting)
                    .mul_by_coeff(c);
            }
            let mut c_pos = SymCoeff::default();
            let mut c_neg = SymCoeff::default();
            for (mono, val) in &c.exact_terms {
                if val.is_neg() {
                    c_neg.exact_terms.insert(mono.clone(), val.clone());
                } else if !val.is_zero() {
                    c_pos.exact_terms.insert(mono.clone(), val.clone());
                }
            }
            c_pos.sync_f64_cache();
            c_neg.sync_f64_cache();
            let pos_part = parse_bound_ast_polarity(other, upper, consts, visiting)
                .mul_by_coeff(&c_pos);
            let neg_part = parse_bound_ast_polarity(other, !upper, consts, visiting)
                .mul_by_coeff(&c_neg);
            pos_part.add(&neg_part)
        };
    if let Some(c) =
        expr_as_sym_coeff_with_consts(lhs, consts, visiting, &mut cycle_hit)
    {
        if let Some(cyc) = cycle_hit {
            return invalid_cyclic_const_bound(&cyc);
        }
        return mul_with_sym_polarity(&c, rhs, visiting);
    }
    if let Some(cyc) = cycle_hit {
        return invalid_cyclic_const_bound(&cyc);
    }
    if let Some(c) =
        expr_as_sym_coeff_with_consts(rhs, consts, visiting, &mut cycle_hit)
    {
        if let Some(cyc) = cycle_hit {
            return invalid_cyclic_const_bound(&cyc);
        }
        return mul_with_sym_polarity(&c, lhs, visiting);
    }
    if let Some(cyc) = cycle_hit {
        return invalid_cyclic_const_bound(&cyc);
    }
    let raw = format!(
        "({}) * ({})",
        format_expr_compact(lhs),
        format_expr_compact(rhs)
    );
    let mut out = BoundExpr::zero();
    out.insert_stat_term(StatTerm::Raw(raw), ExactRat::one());
    out
}

pub(super) fn parse_bound_div(
    expr: &Expr,
    lhs: &Expr,
    rhs: &Expr,
    upper: bool,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
) -> BoundExpr {
    let mut cycle_hit = None;
    // Pure exact rational constants (including `1/4`, `1/2`, `1 / 2^256`, `3 / 2^512`)!
    if let Some(d) =
        eval_const_exact_with_consts(rhs, consts, visiting, &mut cycle_hit)
    {
        if let Some(cyc) = cycle_hit {
            return invalid_cyclic_const_bound(&cyc);
        }
        if d.is_zero() {
            let mut out = BoundExpr::zero();
            out.insert_stat_term(
                StatTerm::Raw("invalid_div_by_zero".to_string()),
                ExactRat::one(),
            );
            return out;
        }
        if let Some(n) =
            eval_const_exact_with_consts(lhs, consts, visiting, &mut cycle_hit)
        {
            if let Some(cyc) = cycle_hit {
                return invalid_cyclic_const_bound(&cyc);
            }
            if let Some(q) = n.div(&d) {
                return BoundExpr::constant_exact(q);
            }
        }
    }
    if let Some(cyc) = cycle_hit {
        return invalid_cyclic_const_bound(&cyc);
    }
    // Exact cancellation `2^(sym + o1) / 2^(sym + o2) = 2^(o1 - o2)` (e.g. `2^lambda / 2^lambda = 1`).
    if let (Some((lsym, loff)), Some((rsym, roff))) = (
        parse_pow2_expr_with_consts(lhs, consts, visiting, &mut cycle_hit),
        parse_pow2_expr_with_consts(rhs, consts, visiting, &mut cycle_hit),
    ) {
        if let Some(cyc) = cycle_hit {
            return invalid_cyclic_const_bound(&cyc);
        }
        if lsym == rsym {
            let Some(diff) = loff.checked_sub(roff) else {
                return invalid_cyclic_const_bound("pow2_offset_overflow");
            };
            if !(-1_000_000..=1_000_000).contains(&diff) {
                return invalid_cyclic_const_bound("pow2_offset_overflow");
            }
            return BoundExpr::constant_exact(ExactRat::pow2_i32(diff));
        }
    }
    if let Some(cyc) = cycle_hit {
        return invalid_cyclic_const_bound(&cyc);
    }
    // Fold nested division by powers of 2 such as `q_V^2 / 2^64 / 2^64 -> q_V^2 / 2^128`
    // without disturbing compound inner divisors (`RT-W14-29`, `Opus:RT-7-2`).
    if let Expr::Binary {
        op: BinOp::Div,
        rhs: inner_rhs,
        ..
    } = lhs
    {
        if parse_pow2_expr_with_consts(&inner_rhs.node, consts, visiting, &mut cycle_hit)
            .is_some()
        {
            if let Some(cyc) = cycle_hit {
                return invalid_cyclic_const_bound(&cyc);
            }
            if let Some(d) =
                eval_const_exact_with_consts(rhs, consts, visiting, &mut cycle_hit)
            {
                if let Some(cyc) = cycle_hit {
                    return invalid_cyclic_const_bound(&cyc);
                }
                if d.is_zero() {
                    let mut out = BoundExpr::zero();
                    out.insert_stat_term(
                        StatTerm::Raw("invalid_div_by_zero".to_string()),
                        ExactRat::one(),
                    );
                    return out;
                }
                if let Some(inv) = ExactRat::one().div(&d) {
                    let eff_upper = if d.is_neg() { !upper } else { upper };
                    return parse_bound_ast_polarity(lhs, eff_upper, consts, visiting)
                        .mul_by_coeff(&SymCoeff::constant_exact(inv));
                }
            }
        }
    }
    if let Some(cyc) = cycle_hit {
        return invalid_cyclic_const_bound(&cyc);
    }
    // Ratio over `2^(sym + offset)` or `2^k` (k >= 16) with symbolic numerator,
    // e.g. `(q_H + delta)^2 / 2^(lambda + 1)`, `q^2 / 2^256`, `q_V^2 / 2^(64 + 64)`,
    // `q_V^2 / (2^64 * 2^64)`.
    if let Some((pow2_sym, pow2_offset)) =
        parse_pow2_expr_with_consts(rhs, consts, visiting, &mut cycle_hit)
    {
        if let Some(cyc) = cycle_hit {
            return invalid_cyclic_const_bound(&cyc);
        }
        let (ncoeff, numer) =
            normalize_numer_expr_with_consts(lhs, consts, visiting, &mut cycle_hit);
        if let Some(cyc) = cycle_hit {
            return invalid_cyclic_const_bound(&cyc);
        }
        let coeff = ncoeff.mul(&ExactRat::pow2_i32(-pow2_offset));
        let mut out = BoundExpr::zero();
        out.insert_stat_term(StatTerm::Pow2Ratio { numer, pow2_sym }, coeff);
        return out;
    }
    if let Some(cyc) = cycle_hit {
        return invalid_cyclic_const_bound(&cyc);
    }
    // Exact monomial cancellation for `num / (den_mono * 2^k)` (e.g. `q_V^3 / (q_V * 2^128)`)
    // under the standard `var >= 1` invariant (`Opus:RT-7-2`).
    if let Some(((pow2_sym, pow2_offset), den_poly)) =
        split_pow2_and_den_poly(rhs, consts, visiting, &mut cycle_hit)
    {
        if let Some(cyc) = cycle_hit {
            return invalid_cyclic_const_bound(&cyc);
        }
        if let Some(num_poly) =
            expr_as_sym_coeff_with_consts(lhs, consts, visiting, &mut cycle_hit)
        {
            if let Some(cyc) = cycle_hit {
                return invalid_cyclic_const_bound(&cyc);
            }
            if let Some(quot) = exact_div_by_monomial(&num_poly, &den_poly) {
                let (ncoeff, numer) = poly_to_coeff_and_numer(&quot);
                let coeff = ncoeff.mul(&ExactRat::pow2_i32(-pow2_offset));
                let mut out = BoundExpr::zero();
                out.insert_stat_term(StatTerm::Pow2Ratio { numer, pow2_sym }, coeff);
                return out;
            }
        }
    }
    if let Some(cyc) = cycle_hit {
        return invalid_cyclic_const_bound(&cyc);
    }
    // Fallback division by exact constant
    if let Some(d) =
        eval_const_exact_with_consts(rhs, consts, visiting, &mut cycle_hit)
    {
        if let Some(cyc) = cycle_hit {
            return invalid_cyclic_const_bound(&cyc);
        }
        if let Some(inv) = ExactRat::one().div(&d) {
            let eff_upper = if d.is_neg() { !upper } else { upper };
            return parse_bound_ast_polarity(lhs, eff_upper, consts, visiting)
                .mul_by_coeff(&SymCoeff::constant_exact(inv));
        }
    }
    if let Some(cyc) = cycle_hit {
        return invalid_cyclic_const_bound(&cyc);
    }
    let raw = format_expr_compact(expr);
    let mut out = BoundExpr::zero();
    out.insert_stat_term(StatTerm::Raw(raw), ExactRat::one());
    out
}

pub(super) fn parse_bound_pow(
    expr: &Expr,
    lhs: &Expr,
    rhs: &Expr,
    upper: bool,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
) -> BoundExpr {
    let mut cycle_hit = None;
    // `X^(1/2)` — uses the same sound `apply_sqrt` as `sqrt(X)` (`DEEP-LAT-04`, `AUD-PRV-46`).
    if let Some(exp_r) =
        eval_const_exact_with_consts(rhs, consts, visiting, &mut cycle_hit)
    {
        if let Some(cyc) = cycle_hit {
            return invalid_cyclic_const_bound(&cyc);
        }
        if ExactRat::from_ratio(1, 2).is_some_and(|half| exp_r == half) {
            return apply_sqrt(
                parse_bound_ast_polarity(lhs, upper, consts, visiting),
                upper,
            );
        }
        if let Some(exp_i) = exp_r.to_i64_if_int().and_then(|e| i32::try_from(e).ok()) {
            if let Some(base) =
                eval_const_exact_with_consts(lhs, consts, visiting, &mut cycle_hit)
            {
                if let Some(cyc) = cycle_hit {
                    return invalid_cyclic_const_bound(&cyc);
                }
                if let Some(p) = base.pow_i32(exp_i) {
                    return BoundExpr::constant_exact(p);
                }
            }
            if let Some(cyc) = cycle_hit {
                return invalid_cyclic_const_bound(&cyc);
            }
            // Normalize `(poly / 2^k)^n` (e.g. `(q_V / 2^64)^2 -> q_V^2 / 2^128`) (`Opus:RT-7-2`).
            if (1..=32).contains(&exp_i) {
                let exp_u = exp_i as u32;
                let base_b = parse_bound_ast_polarity(lhs, upper, consts, visiting);
                if base_b.exact_constant.is_zero()
                    && base_b.adv_terms.is_empty()
                    && base_b.exact_stat_terms.len() == 1
                {
                    if let Some((st, c)) = base_b.exact_stat_terms.iter().next() {
                        if !c.is_neg() {
                            if let StatTerm::Pow2Ratio { numer, pow2_sym } = st {
                                if let Some(new_b) = pow2_sym
                                    .parse::<u32>()
                                    .ok()
                                    .and_then(|b| b.checked_mul(exp_u))
                                    .filter(|&nb| nb <= 16_384)
                                {
                                    if let (Some(np), Some(new_c)) = (
                                        parse_numer_as_poly(numer)
                                            .and_then(|p| p.pow_u32(exp_u)),
                                        c.pow_i32(exp_i),
                                    ) {
                                        let (nf, n_str) = poly_to_coeff_and_numer(&np);
                                        let mut out = BoundExpr::zero();
                                        out.insert_stat_term(
                                            StatTerm::Pow2Ratio {
                                                numer: n_str,
                                                pow2_sym: new_b.to_string(),
                                            },
                                            new_c.mul(&nf),
                                        );
                                        return out;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if let Some(cyc) = cycle_hit {
        return invalid_cyclic_const_bound(&cyc);
    }
    let raw = format_expr_compact(expr);
    let mut out = BoundExpr::zero();
    out.insert_stat_term(StatTerm::Raw(raw), ExactRat::one());
    out
}
