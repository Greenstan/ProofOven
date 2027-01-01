//! Arithmetic, concatenation, and fallback binary-operator entropy transfer functions.

use proofoven_syntax::{BinOp, Expr};

use super::binary_bitwise::eval_bitwise_binary_entropy;
use super::bit_intervals::{combine_sources, shift_left_bit_map, sum_sources, union_disjoint_bit_maps};
use super::const_bits::ConstBits;
use super::entropy_val::{
    canonical_expr_key, cap_by_width, same_expr_key, zero_const_entropy, EntropyVal,
};
use super::expr_entropy::eval_const_bits_opt;
use super::{NumericEnv, MAX_CONST_BITS};

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_binary_entropy(
    expr: &Expr,
    op: &BinOp,
    rhs: &Expr,
    l_raw: String,
    r_raw: String,
    l_opt: Option<EntropyVal>,
    r_opt: Option<EntropyVal>,
    env: &NumericEnv,
) -> Option<EntropyVal> {
    let combined_w_max = match (
        l_opt.as_ref().and_then(|v| v.max_width),
        r_opt.as_ref().and_then(|v| v.max_width),
    ) {
        (Some(lw), Some(rw)) => Some(lw.max(rw)),
        (Some(_), None) | (None, Some(_)) | (None, None) => None,
    };
    match op {
        BinOp::Xor | BinOp::BitAnd | BinOp::BitOr | BinOp::Shr | BinOp::Shl => {
            eval_bitwise_binary_entropy(
                expr,
                op,
                rhs,
                l_raw,
                r_raw,
                l_opt,
                r_opt,
                combined_w_max,
                env,
            )
        }
        BinOp::Concat => {
            let l = l_opt?;
            let r = r_opt?;
            let max_width = match (l.max_width, r.max_width) {
                (Some(lw), Some(rw)) => Some(lw + rw),
                _ => None,
            };
            let bit_map = match (l.bit_map.as_deref(), r.bit_map.as_deref(), r.max_width) {
                (Some(lb), Some(rb), Some(rw))
                    if rw.is_finite()
                        && rw >= 0.0
                        && (rw - rw.round()).abs() < 1e-9 =>
                {
                    let rwu = rw.round() as u64;
                    shift_left_bit_map(lb, rwu, None)
                        .and_then(|shifted| union_disjoint_bit_maps(&shifted, rb))
                }
                _ => None,
            };
            let const_bits = match (&l.const_bits, &r.const_bits, r.max_width) {
                (Some(a), Some(b), Some(rw))
                    if rw.is_finite()
                        && rw >= 0.0
                        && rw <= (MAX_CONST_BITS as f64)
                        && (rw - rw.round()).abs() < 1e-9 =>
                {
                    let rwu = rw.round() as usize;
                    a.shl_checked(rwu).map(|s| s.bit_or(b))
                }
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
                bit_map,
                expr_key: Some(canonical_expr_key(expr)),
                max_width,
                const_bits,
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
                if r.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                    return Some(l.clone());
                }
                if l.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                    let mut neg = r.clone();
                    neg.neg_of = r.expr_key.clone().or_else(|| Some(r_raw.clone()));
                    neg.expr_key = Some(canonical_expr_key(expr));
                    neg.bit_map = None;
                    neg.const_bits = if r.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                        Some(ConstBits::zero())
                    } else {
                        None
                    };
                    return Some(neg);
                }
            }
            if same_expr_key(&l_raw, &r_raw, l_opt.as_ref(), r_opt.as_ref()) {
                return Some(zero_const_entropy(
                    ConstBits::zero(),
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
                bit_map: None,
                expr_key: Some(canonical_expr_key(expr)),
                max_width,
                const_bits: match (&l.const_bits, &r.const_bits) {
                    (Some(a), Some(b)) => a.sub_checked(b),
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
                if r.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                    return Some(l.clone());
                }
                if l.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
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
                        ConstBits::zero(),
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
                bit_map: None,
                expr_key: Some(canonical_expr_key(expr)),
                max_width,
                const_bits: match (&l.const_bits, &r.const_bits) {
                    (Some(a), Some(b)) => a.add(b),
                    _ => None,
                },
                neg_of: None,
                const_factor: None,
                tuple_elems: None,
                list_elems: None,
            })
        }
        BinOp::Mul => {
            let l = l_opt?;
            let r = r_opt?;
            if l.const_bits.as_ref().is_some_and(ConstBits::is_zero)
                || r.const_bits.as_ref().is_some_and(ConstBits::is_zero)
            {
                return Some(zero_const_entropy(
                    ConstBits::zero(),
                    Some("0".to_string()),
                    combined_w_max,
                ));
            }
            if r.const_bits.as_ref().is_some_and(ConstBits::is_one) {
                return Some(l);
            }
            if l.const_bits.as_ref().is_some_and(ConstBits::is_one) {
                return Some(r);
            }
            let const_bits = match (&l.const_bits, &r.const_bits) {
                (Some(a), Some(b)) => a.mul_checked(b),
                _ => None,
            };
            let const_factor = match (&l.const_bits, &r.const_bits) {
                (Some(c), _) if !c.is_zero() => r
                    .const_factor
                    .clone()
                    .unwrap_or_else(ConstBits::one)
                    .mul_checked(c),
                (_, Some(c)) if !c.is_zero() => l
                    .const_factor
                    .clone()
                    .unwrap_or_else(ConstBits::one)
                    .mul_checked(c),
                _ => match (&l.const_factor, &r.const_factor) {
                    (Some(a), Some(b)) => a.mul_checked(b),
                    (Some(a), None) | (None, Some(a)) => Some(a.clone()),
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
                bit_map: None,
                expr_key: Some(canonical_expr_key(expr)),
                max_width,
                const_bits,
                neg_of: None,
                const_factor,
                tuple_elems: None,
                list_elems: None,
            })
        }
        BinOp::Div => {
            if same_expr_key(&l_raw, &r_raw, l_opt.as_ref(), r_opt.as_ref()) {
                return Some(zero_const_entropy(
                    ConstBits::one(),
                    Some("1".to_string()),
                    combined_w_max,
                ));
            }
            let l = l_opt?;
            let r = r_opt?;
            if r.const_bits.as_ref().is_some_and(ConstBits::is_one) {
                return Some(l);
            }
            if l.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                return Some(zero_const_entropy(
                    ConstBits::zero(),
                    Some("0".to_string()),
                    l.max_width,
                ));
            }
            if let (Some(a), Some(b)) = (&l.const_bits, &r.const_bits)
                && !b.is_zero()
                && let Some((q, _)) = a.div_rem(b)
            {
                return Some(zero_const_entropy(
                    q,
                    Some(canonical_expr_key(expr)),
                    l.max_width,
                ));
            }
            let sources = combine_sources(&l.sources, &r.sources);
            let mut max_width = l.max_width;
            let mut bits_upper = l.bits_upper.min(sum_sources(&sources));
            if let (Some(w), Some(d)) = (l.max_width, &r.const_bits)
                && let Some(log2_d) = d.log2_approx()
                && log2_d > 0.0
            {
                let capped = (w - log2_d).max(0.0);
                max_width = Some(capped);
                bits_upper = bits_upper.min(capped);
            }
            bits_upper = cap_by_width(bits_upper, max_width);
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
        BinOp::Pow => {
            let r = r_opt?;
            if r.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                return Some(zero_const_entropy(
                    ConstBits::one(),
                    Some("1".to_string()),
                    combined_w_max,
                ));
            }
            let l = l_opt?;
            if r.const_bits.as_ref().is_some_and(ConstBits::is_one) {
                return Some(l);
            }
            if l.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                return Some(zero_const_entropy(
                    ConstBits::zero(),
                    Some("0".to_string()),
                    l.max_width,
                ));
            }
            if l.const_bits.as_ref().is_some_and(ConstBits::is_one) {
                return Some(zero_const_entropy(
                    ConstBits::one(),
                    Some("1".to_string()),
                    l.max_width,
                ));
            }
            let const_bits = match (&l.const_bits, &r.const_bits) {
                (Some(a), Some(b)) => b.to_usize().and_then(|e| a.pow_checked(e)),
                _ => None,
            };
            let sources = combine_sources(&l.sources, &r.sources);
            let bits_upper = if const_bits.is_some()
                || (l.const_bits.is_some() && r.const_bits.is_some())
            {
                0.0
            } else {
                sum_sources(&sources)
            };
            Some(EntropyVal {
                bits_upper,
                sources,
                bit_map: None,
                expr_key: Some(canonical_expr_key(expr)),
                max_width: None,
                const_bits,
                neg_of: None,
                const_factor: None,
                tuple_elems: None,
                list_elems: None,
            })
        }
        BinOp::Mod => {
            // DS:EXT-GW5-132 / Kimi:RT-7-2: `k % k == 0` identically.
            if same_expr_key(&l_raw, &r_raw, l_opt.as_ref(), r_opt.as_ref()) {
                return Some(zero_const_entropy(
                    ConstBits::zero(),
                    Some("0".to_string()),
                    combined_w_max,
                ));
            }
            let l = l_opt?;
            let r = r_opt?;
            if l.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                return Some(zero_const_entropy(
                    ConstBits::zero(),
                    Some("0".to_string()),
                    Some(0.0),
                ));
            }
            let mod_val = r
                .const_bits
                .clone()
                .or_else(|| eval_const_bits_opt(rhs, env));
            if let Some(m) = mod_val {
                if m.is_zero() || m.is_one() {
                    return Some(zero_const_entropy(
                        ConstBits::zero(),
                        Some("0".to_string()),
                        Some(0.0),
                    ));
                }
                let factor = l.const_factor.clone().unwrap_or_else(ConstBits::one);
                let g = ConstBits::gcd(factor, m.clone());
                let eff_m = m.div_rem(&g).map(|(q, _)| q).unwrap_or_else(|| m.clone());
                if eff_m.is_zero() || eff_m.is_one() {
                    return Some(zero_const_entropy(
                        ConstBits::zero(),
                        Some("0".to_string()),
                        Some(0.0),
                    ));
                }
                let cap_bits = eff_m.log2_approx().unwrap_or(0.0);
                let sources = combine_sources(&l.sources, &r.sources);
                let max_width = Some(l.max_width.map_or(cap_bits, |w| w.min(cap_bits)));
                let bits_upper = l.bits_upper.min(cap_bits);
                return Some(EntropyVal {
                    bits_upper: cap_by_width(bits_upper, max_width),
                    sources,
                    bit_map: None,
                    expr_key: Some(canonical_expr_key(expr)),
                    max_width,
                    const_bits: l
                        .const_bits
                        .as_ref()
                        .and_then(|lv| lv.div_rem(&m).map(|(_, rem)| rem)),
                    neg_of: None,
                    const_factor: None,
                    tuple_elems: None,
                    list_elems: None,
                });
            }
            let sources = combine_sources(&l.sources, &r.sources);
            let max_width = match (l.max_width, r.max_width) {
                (Some(lw), Some(rw)) => Some(lw.min(rw)),
                (Some(lw), None) => Some(lw),
                (None, Some(rw)) => Some(rw),
                (None, None) => None,
            };
            let bits_upper = cap_by_width(sum_sources(&sources), max_width);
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
    }
}
