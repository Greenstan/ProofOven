//! Bitwise and shift binary-operator entropy transfer functions.

use proofoven_syntax::{BinOp, Expr};

use super::bit_intervals::{
    bit_map_to_sources, cap_sources_total, clear_mask_from_bit_map, combine_sources, mask_bit_map,
    shift_left_bit_map, shift_right_bit_map, sum_sources, union_disjoint_bit_maps,
    union_out_bit_width,
};
use super::const_bits::ConstBits;
use super::entropy_val::{
    canonical_expr_key, cap_by_width, same_expr_key, zero_const_entropy, EntropyVal,
};
use super::expr_entropy::eval_const_bits_opt;
use super::type_dist::eval_expr_numeric;
use super::{NumericEnv, MAX_BIT_INTERVALS, MAX_CONST_BITS};

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_bitwise_binary_entropy(
    expr: &Expr,
    op: &BinOp,
    rhs: &Expr,
    l_raw: String,
    r_raw: String,
    l_opt: Option<EntropyVal>,
    r_opt: Option<EntropyVal>,
    combined_w_max: Option<f64>,
    env: &NumericEnv,
) -> Option<EntropyVal> {
    match op {
        BinOp::Xor => {
            if let Some(l) = l_opt.as_ref()
                && let Some(r) = r_opt.as_ref()
            {
                if r.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                    return Some(l.clone());
                }
                if l.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                    return Some(r.clone());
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
            let bit_map = match (&l.const_bits, &r.const_bits) {
                (Some(_), Some(_)) => Some(Vec::new()),
                (None, Some(_)) => l.bit_map.clone(),
                (Some(_), None) => r.bit_map.clone(),
                (None, None) => match (l.bit_map.as_deref(), r.bit_map.as_deref()) {
                    (Some(lb), Some(rb)) => union_disjoint_bit_maps(lb, rb),
                    _ => None,
                },
            };
            let max_width = combined_w_max;
            let mut bits_upper = cap_by_width(sum_sources(&sources), max_width);
            if let (None, None) = (&l.const_bits, &r.const_bits)
                && let (Some(lb), Some(rb)) = (l.bit_map.as_deref(), r.bit_map.as_deref())
            {
                bits_upper = bits_upper.min(union_out_bit_width(lb, rb));
            }
            Some(EntropyVal {
                bits_upper,
                sources,
                bit_map,
                expr_key: Some(canonical_expr_key(expr)),
                max_width,
                const_bits: match (&l.const_bits, &r.const_bits) {
                    (Some(a), Some(b)) => Some(a.bit_xor(b)),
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
            if l.const_bits.as_ref().is_some_and(ConstBits::is_zero)
                || r.const_bits.as_ref().is_some_and(ConstBits::is_zero)
            {
                return Some(zero_const_entropy(
                    ConstBits::zero(),
                    Some("0".to_string()),
                    combined_w_max,
                ));
            }
            if let (Some(a), Some(b)) = (&l.const_bits, &r.const_bits) {
                return Some(zero_const_entropy(
                    a.bit_and(b),
                    Some(canonical_expr_key(expr)),
                    combined_w_max,
                ));
            }
            if same_expr_key(&l_raw, &r_raw, Some(&l), Some(&r)) {
                return Some(l);
            }
            // Kimi:RT-3-9: When one operand is a constant mask, intersect the other
            // operand's surviving bit provenance with the mask's set bits instead of
            // taking `min(x.bits_upper, mask.bits_upper = 0.0)`.
            let masked_pair = match (&l.const_bits, &r.const_bits) {
                (None, Some(m)) => Some((&l, m)),
                (Some(m), None) => Some((&r, m)),
                _ => None,
            };
            if let Some((val, mask)) = masked_pair {
                let mask_pop = mask.count_ones() as f64;
                let mask_bl = mask.bit_len() as f64;
                let max_width = Some(val.max_width.map_or(mask_bl, |w| w.min(mask_bl)));
                let (bit_map, sources) = match (
                    val.bit_map.as_deref(),
                    mask.set_bit_intervals(MAX_BIT_INTERVALS),
                ) {
                    (Some(segs), Some(mask_ivs)) => match mask_bit_map(segs, &mask_ivs) {
                        Some(ms) => {
                            let s = bit_map_to_sources(&ms);
                            (Some(ms), s)
                        }
                        None => (None, cap_sources_total(&val.sources, mask_pop)),
                    },
                    _ => (None, cap_sources_total(&val.sources, mask_pop)),
                };
                let bits_upper = cap_by_width(
                    val.bits_upper.min(sum_sources(&sources)).min(mask_pop),
                    max_width,
                );
                return Some(EntropyVal {
                    bits_upper,
                    sources,
                    bit_map,
                    expr_key: Some(canonical_expr_key(expr)),
                    max_width,
                    const_bits: None,
                    neg_of: None,
                    const_factor: None,
                    tuple_elems: None,
                    list_elems: None,
                });
            }
            let sources = combine_sources(&l.sources, &r.sources);
            let max_width = combined_w_max;
            let bits_upper = cap_by_width(
                l.bits_upper.min(r.bits_upper).min(sum_sources(&sources)),
                max_width,
            );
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
        BinOp::BitOr => {
            let l = l_opt?;
            let r = r_opt?;
            if r.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                return Some(l);
            }
            if l.const_bits.as_ref().is_some_and(ConstBits::is_zero) {
                return Some(r);
            }
            if let (Some(a), Some(b)) = (&l.const_bits, &r.const_bits) {
                return Some(zero_const_entropy(
                    a.bit_or(b),
                    Some(canonical_expr_key(expr)),
                    combined_w_max,
                ));
            }
            if same_expr_key(&l_raw, &r_raw, Some(&l), Some(&r)) {
                return Some(l);
            }
            let const_or_pair = match (&l.const_bits, &r.const_bits) {
                (Some(m), None) => Some((&r, m)),
                (None, Some(m)) => Some((&l, m)),
                _ => None,
            };
            if let Some((val, mask)) = const_or_pair {
                let max_width = combined_w_max;
                let (bit_map, sources) = match (
                    val.bit_map.as_deref(),
                    mask.set_bit_intervals(MAX_BIT_INTERVALS),
                ) {
                    (Some(segs), Some(mask_ivs)) => {
                        match clear_mask_from_bit_map(segs, &mask_ivs) {
                            Some(cleared) => {
                                let s = bit_map_to_sources(&cleared);
                                (Some(cleared), s)
                            }
                            None => (None, val.sources.clone()),
                        }
                    }
                    _ => (None, val.sources.clone()),
                };
                let mut bits_upper = cap_by_width(
                    val.bits_upper.min(sum_sources(&sources)),
                    max_width,
                );
                if let Some(w) = val.max_width
                    && w.is_finite()
                    && w >= 0.0
                    && w <= MAX_CONST_BITS as f64
                {
                    let wu = w.round() as usize;
                    let fixed_ones = mask.low_bits_ones_count(wu);
                    let free_bits = wu.saturating_sub(fixed_ones) as f64;
                    bits_upper = bits_upper.min(free_bits);
                }
                return Some(EntropyVal {
                    bits_upper,
                    sources,
                    bit_map,
                    expr_key: Some(canonical_expr_key(expr)),
                    max_width,
                    const_bits: None,
                    neg_of: None,
                    const_factor: None,
                    tuple_elems: None,
                    list_elems: None,
                });
            }
            let sources = combine_sources(&l.sources, &r.sources);
            let bit_map = match (l.bit_map.as_deref(), r.bit_map.as_deref()) {
                (Some(lb), Some(rb)) => union_disjoint_bit_maps(lb, rb),
                _ => None,
            };
            let max_width = combined_w_max;
            let mut bits_upper = cap_by_width(
                (l.bits_upper + r.bits_upper).min(sum_sources(&sources)),
                max_width,
            );
            if let (Some(lb), Some(rb)) = (l.bit_map.as_deref(), r.bit_map.as_deref()) {
                bits_upper = bits_upper.min(union_out_bit_width(lb, rb));
            }
            Some(EntropyVal {
                bits_upper,
                sources,
                bit_map,
                expr_key: Some(canonical_expr_key(expr)),
                max_width,
                const_bits: None,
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
                .const_bits
                .as_ref()
                .map(ConstBits::to_f64_lossy)
                .or_else(|| eval_expr_numeric(rhs, env));
            // Preserve the container width (matching `BinOp::Shl`): shifting right
            // clears the high bits of the value rather than narrowing its type width,
            // so `((k >> 64) << 64) | (k & 0xffffffffffffffff)` retains all 128 bits.
            let max_width = l.max_width;
            let (bit_map, sources) = match (l.bit_map.as_deref(), shift) {
                (Some(segs), Some(s))
                    if s.is_finite() && s >= 0.0 && (s - s.round()).abs() < 1e-9 =>
                {
                    let su = if s >= (MAX_CONST_BITS as f64) {
                        MAX_CONST_BITS as u64
                    } else {
                        s.round() as u64
                    };
                    match shift_right_bit_map(segs, su) {
                        Some(shifted) => {
                            let src = bit_map_to_sources(&shifted);
                            (Some(shifted), src)
                        }
                        None => (None, combine_sources(&l.sources, &r.sources)),
                    }
                }
                _ => (None, combine_sources(&l.sources, &r.sources)),
            };
            let bits_upper = match (l.max_width, shift) {
                (Some(w), Some(s)) if w.is_finite() && s.is_finite() && s >= 0.0 => {
                    cap_by_width(
                        l.bits_upper.min(sum_sources(&sources)).min((w - s).max(0.0)),
                        max_width,
                    )
                }
                _ => cap_by_width(sum_sources(&sources), max_width),
            };
            Some(EntropyVal {
                bits_upper,
                sources,
                bit_map,
                expr_key: Some(canonical_expr_key(expr)),
                max_width,
                const_bits: match (&l.const_bits, shift) {
                    (Some(lv), Some(s)) if s.is_finite() && s >= 0.0 => {
                        let su = if s >= MAX_CONST_BITS as f64 {
                            MAX_CONST_BITS
                        } else {
                            s.round() as usize
                        };
                        Some(lv.shr(su))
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
                .const_bits
                .clone()
                .or_else(|| eval_const_bits_opt(rhs, env));
            let shift_f = shift
                .as_ref()
                .map(ConstBits::to_f64_lossy)
                .or_else(|| eval_expr_numeric(rhs, env));
            if let (Some(w), Some(s)) = (l.max_width, shift_f)
                && w.is_finite()
                && s.is_finite()
                && s >= w
            {
                return Some(zero_const_entropy(
                    ConstBits::zero(),
                    Some("0".to_string()),
                    l.max_width,
                ));
            }
            let const_factor = match &shift {
                Some(cb) => cb.to_usize().and_then(|s| {
                    l.const_factor
                        .clone()
                        .unwrap_or_else(ConstBits::one)
                        .shl_checked(s)
                }),
                None => l.const_factor.clone(),
            };
            let (bit_map, sources) = match (l.bit_map.as_deref(), shift_f) {
                (Some(segs), Some(s))
                    if s.is_finite() && s >= 0.0 && (s - s.round()).abs() < 1e-9 =>
                {
                    let su = if s >= (MAX_CONST_BITS as f64) {
                        MAX_CONST_BITS as u64
                    } else {
                        s.round() as u64
                    };
                    let width_u = l.max_width.and_then(|w| {
                        (w.is_finite() && w >= 0.0 && w <= (MAX_CONST_BITS as f64))
                            .then_some(w.round() as u64)
                    });
                    match shift_left_bit_map(segs, su, width_u) {
                        Some(shifted) => {
                            let src = bit_map_to_sources(&shifted);
                            (Some(shifted), src)
                        }
                        None => (None, combine_sources(&l.sources, &r.sources)),
                    }
                }
                _ => (None, combine_sources(&l.sources, &r.sources)),
            };
            let mut bits_upper = cap_by_width(sum_sources(&sources), l.max_width);
            // In ProofOven fixed-width semantics (`eval_bin_shl`), `x << s` shifts out
            // the top `s` bits and fills the low `s` bits with zeros.
            if let (Some(w), Some(s)) = (l.max_width, shift_f)
                && w.is_finite()
                && s.is_finite()
                && s >= 0.0
            {
                bits_upper = bits_upper.min(l.bits_upper).min((w - s).max(0.0));
            }
            let const_bits = match (&l.const_bits, &shift) {
                (Some(lv), Some(cb)) => cb.to_usize().and_then(|s| {
                    let shifted = lv.shl_checked(s)?;
                    if let Some(w) = l.max_width
                        && w.is_finite()
                        && w >= 0.0
                        && w <= MAX_CONST_BITS as f64
                    {
                        Some(shifted.truncate_bits(w.round() as usize))
                    } else {
                        Some(shifted)
                    }
                }),
                _ => None,
            };
            Some(EntropyVal {
                bits_upper,
                sources,
                bit_map,
                expr_key: Some(canonical_expr_key(expr)),
                max_width: l.max_width,
                const_bits,
                neg_of: None,
                const_factor,
                tuple_elems: None,
                list_elems: None,
            })
        }
        _ => None,
    }
}
