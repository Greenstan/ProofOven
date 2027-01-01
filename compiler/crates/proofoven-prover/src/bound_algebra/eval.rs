use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{BinOp, Expr, UnaryOp};

use super::big_nat::BigNat;
use super::bound_expr::{BoundExpr, StatTerm};
use super::exact_rat::ExactRat;
use super::normalize::{parse_numer_as_poly, poly_to_coeff_and_numer};
use super::sym_coeff::AdvKey;

pub(super) fn canonicalize_pow2_ratio_term(term: StatTerm, coeff: ExactRat) -> (StatTerm, ExactRat) {
    let StatTerm::Pow2Ratio { numer, pow2_sym } = term else {
        return (term, coeff);
    };
    let Ok(b) = pow2_sym.parse::<u32>() else {
        return (StatTerm::Pow2Ratio { numer, pow2_sym }, coeff);
    };
    if b < 16 || coeff.is_zero() {
        return (StatTerm::Pow2Ratio { numer, pow2_sym }, coeff);
    }
    // Fold pure power-of-2 denominators (e.g. `1/2^64` from `q_V^2 / 2^64 / 2^64`) into `2^b`.
    if let Some(k) = coeff.den.exact_pow2_exp().filter(|&k| k > 0) {
        if let Some(nb) = b.checked_add(k).filter(|&nb| nb <= 16_384) {
            let new_coeff = ExactRat::from_bignat_ratio(coeff.neg, coeff.num, BigNat::one())
                .unwrap_or_else(ExactRat::zero);
            return (
                StatTerm::Pow2Ratio {
                    numer,
                    pow2_sym: nb.to_string(),
                },
                new_coeff,
            );
        }
    }
    // Fold power-of-2 factors in the numerator coefficient (e.g. `2 * q_V^2 / 2^129`,
    // `q_V^2 / 2^256 * 2^128`) down into `2^b` while keeping `b >= 16`.
    let tz = coeff.num.trailing_zeros();
    if tz > 0 && b > 16 {
        let shift = tz.min((b - 16) as usize);
        if shift > 0 {
            let new_num = coeff.num.shr_bits(shift);
            let new_b = b - shift as u32;
            let new_coeff = ExactRat::from_bignat_ratio(coeff.neg, new_num, coeff.den)
                .unwrap_or_else(ExactRat::zero);
            return (
                StatTerm::Pow2Ratio {
                    numer,
                    pow2_sym: new_b.to_string(),
                },
                new_coeff,
            );
        }
    }
    (StatTerm::Pow2Ratio { numer, pow2_sym }, coeff)
}

pub(super) fn eval_const_exact(expr: &Expr) -> Option<ExactRat> {
    let empty = BTreeMap::new();
    let mut visiting = BTreeSet::new();
    let mut cycle_hit = None;
    eval_const_exact_with_consts(expr, &empty, &mut visiting, &mut cycle_hit)
}

pub(super) fn eval_const_exact_with_consts(
    expr: &Expr,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
    cycle_hit: &mut Option<String>,
) -> Option<ExactRat> {
    let mut memo: BTreeMap<String, Option<ExactRat>> = BTreeMap::new();
    eval_const_exact_with_consts_memo(expr, consts, visiting, cycle_hit, &mut memo)
}

fn eval_const_exact_with_consts_memo(
    expr: &Expr,
    consts: &BTreeMap<String, Expr>,
    visiting: &mut BTreeSet<String>,
    cycle_hit: &mut Option<String>,
    memo: &mut BTreeMap<String, Option<ExactRat>>,
) -> Option<ExactRat> {
    match expr {
        Expr::Int(n) => Some(ExactRat::from_i128(*n)),
        Expr::BigInt(s) => {
            let cleaned: String = s.chars().filter(|&c| c != '_').collect();
            ExactRat::from_decimal_str(&cleaned)
        }
        Expr::Float(x) if x.is_finite() => Some(ExactRat::from_f64(*x)),
        Expr::Ident(id) => {
            if let Some(cached) = memo.get(id) {
                return cached.clone();
            }
            let rhs = consts.get(id)?;
            if !visiting.insert(id.clone()) {
                if cycle_hit.is_none() {
                    *cycle_hit = Some(id.clone());
                }
                return None;
            }
            let res = eval_const_exact_with_consts_memo(rhs, consts, visiting, cycle_hit, memo);
            visiting.remove(id);
            memo.insert(id.clone(), res.clone());
            res
        }
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => eval_const_exact_with_consts_memo(&expr.node, consts, visiting, cycle_hit, memo)
            .map(|v| v.neg()),
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => Some(
            eval_const_exact_with_consts_memo(&lhs.node, consts, visiting, cycle_hit, memo)?
                .add(&eval_const_exact_with_consts_memo(
                    &rhs.node, consts, visiting, cycle_hit, memo,
                )?),
        ),
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => Some(
            eval_const_exact_with_consts_memo(&lhs.node, consts, visiting, cycle_hit, memo)?.sub(
                &eval_const_exact_with_consts_memo(&rhs.node, consts, visiting, cycle_hit, memo)?,
            ),
        ),
        Expr::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => Some(
            eval_const_exact_with_consts_memo(&lhs.node, consts, visiting, cycle_hit, memo)?.mul(
                &eval_const_exact_with_consts_memo(&rhs.node, consts, visiting, cycle_hit, memo)?,
            ),
        ),
        Expr::Binary {
            op: BinOp::Div,
            lhs,
            rhs,
        } => {
            let n =
                eval_const_exact_with_consts_memo(&lhs.node, consts, visiting, cycle_hit, memo)?;
            let d =
                eval_const_exact_with_consts_memo(&rhs.node, consts, visiting, cycle_hit, memo)?;
            n.div(&d)
        }
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            rhs,
        } => {
            let base =
                eval_const_exact_with_consts_memo(&lhs.node, consts, visiting, cycle_hit, memo)?;
            let exp_r =
                eval_const_exact_with_consts_memo(&rhs.node, consts, visiting, cycle_hit, memo)?;
            let exp_i = exp_r.to_i64_if_int().and_then(|e| i32::try_from(e).ok())?;
            base.pow_i32(exp_i)
        }
        _ => None,
    }
}

pub(super) fn apply_sqrt(inner: BoundExpr, upper: bool) -> BoundExpr {
    if inner.is_zero() {
        return BoundExpr::zero();
    }
    if inner.has_negative_term() {
        let mut out = BoundExpr::zero();
        out.insert_stat_term(
            StatTerm::Raw("invalid_sqrt_negative".to_string()),
            ExactRat::one(),
        );
        return out;
    }
    // RT-W1-5: On lower-bound polarity (RHS claimed bound), `sqrt(a + b)` MUST NOT be
    // split subadditively into `sqrt(a) + sqrt(b)` (which strictly inflates the RHS!).
    let term_count = usize::from(inner.exact_constant.is_pos())
        + inner.adv_terms.values().filter(|c| !c.is_zero()).count()
        + inner.exact_stat_terms.values().filter(|v| v.is_pos()).count();
    if !upper && term_count > 1 {
        let mut out = BoundExpr::zero();
        out.insert_stat_term(
            StatTerm::Raw(format!("sqrt({})", inner.format_canonical())),
            ExactRat::one(),
        );
        return out;
    }
    let mut out = BoundExpr::zero();
    // 1. Constant part: NEVER dropped, NEVER underflows `1/2^2000` to 0 (`DEEP-LAT-04`).
    if inner.exact_constant.is_pos() {
        let r_opt = if upper {
            inner.exact_constant.sqrt_exact_or_upper()
        } else {
            inner.exact_constant.sqrt_exact_or_lower()
        };
        if let Some(r) = r_opt {
            out.exact_constant = r;
        }
    }
    // 2. Advantage terms: halve exponent AND take exact/polarity-sound square root of coefficient.
    for (k, c) in inner.adv_terms {
        if c.is_zero() {
            continue;
        }
        let c_sqrt = match c.sqrt_with_polarity(upper) {
            Some(s) => s,
            None => {
                out.insert_stat_term(
                    StatTerm::Raw(format!("sqrt({} * Adv({}))", c.format_inline(), k.name)),
                    ExactRat::one(),
                );
                return out;
            }
        };
        let new_key = AdvKey {
            name: k.name,
            exp_num: k.exp_num,
            exp_den: k.exp_den.saturating_mul(2),
        };
        out.adv_terms.entry(new_key).or_default().add_assign(&c_sqrt);
    }
    // 3. Statistical terms: NEVER dropped when taking sqrt (`DEEP-LAT-04`).
    for (st, v) in inner.exact_stat_terms {
        if !v.is_pos() {
            continue;
        }
        let v_sqrt = if upper {
            v.sqrt_exact_or_upper().unwrap_or_else(ExactRat::one)
        } else {
            v.sqrt_exact_or_lower().unwrap_or_else(ExactRat::zero)
        };
        match st {
            StatTerm::Pow2Ratio { numer, pow2_sym } => {
                if let Some(bits) = pow2_sym.parse::<u32>().ok().filter(|b| b % 2 == 0) {
                    if let Some(np) = parse_numer_as_poly(&numer)
                        .and_then(|p| p.sqrt_with_polarity(upper))
                    {
                        let (cf, n_str) = poly_to_coeff_and_numer(&np);
                        out.insert_stat_term(
                            StatTerm::Pow2Ratio {
                                numer: n_str,
                                pow2_sym: (bits / 2).to_string(),
                            },
                            v_sqrt.mul(&cf),
                        );
                        continue;
                    }
                }
                out.insert_stat_term(
                    StatTerm::Raw(format!("sqrt({numer} / 2^{pow2_sym})")),
                    v_sqrt,
                );
            }
            StatTerm::Negl(p) => {
                out.insert_stat_term(StatTerm::Negl(p), v_sqrt);
            }
            StatTerm::Raw(r) => {
                out.insert_stat_term(StatTerm::Raw(format!("sqrt({r})")), v_sqrt);
            }
        }
    }
    out.sync_f64_cache();
    out
}
