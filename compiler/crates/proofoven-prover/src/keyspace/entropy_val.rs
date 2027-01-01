//! Abstract entropy values and lattice-join helpers.

use std::collections::BTreeMap;

use proofoven_syntax::Expr;

use crate::bound_algebra::format_expr_compact;

use super::bit_intervals::{
    bit_map_to_sources, cap_sources_total, slice_bit_map, sum_sources, BitSeg, SourceBits,
    SourceMap,
};
use super::const_bits::ConstBits;
use super::MAX_CONST_BITS;

#[derive(Debug, Clone)]
pub(super) struct EntropyVal {
    pub(super) bits_upper: f64,
    pub(super) sources: SourceMap,             // unique independent sampled/param source -> surviving bits
    pub(super) bit_map: Option<Vec<BitSeg>>,   // exact output-bit -> source-bit mapping when preserved
    pub(super) expr_key: Option<String>,       // canonical expression string for identical-operand checks
    pub(super) max_width: Option<f64>,         // static container width bound if known
    pub(super) const_bits: Option<ConstBits>,  // exact non-negative integer constant (up to MAX_CONST_BITS)
    pub(super) neg_of: Option<String>,         // expr_key negated by unary `-` or `0 - x`
    pub(super) const_factor: Option<ConstBits>, // known multiplicative integer factor on `x * c` / `x << s`
    pub(super) tuple_elems: Option<Vec<EntropyVal>>,
    pub(super) list_elems: Option<Vec<EntropyVal>>,
}

pub(super) type EntropyEnv = BTreeMap<String, EntropyVal>;


pub(super) fn make_source_entropy(
    src_key: String,
    bits: f64,
    expr_key: Option<String>,
) -> EntropyVal {
    let mut sources = SourceMap::new();
    let bit_map = if bits.is_finite() && bits > 0.0 {
        if (bits - bits.round()).abs() < 1e-9 && bits <= (MAX_CONST_BITS as f64) {
            let w = bits.round() as u64;
            sources.insert(src_key.clone(), SourceBits::Intervals(vec![(0, w)]));
            Some(vec![BitSeg {
                out_lo: 0,
                len: w,
                src: src_key,
                src_lo: 0,
            }])
        } else {
            sources.insert(src_key, SourceBits::Cap(bits));
            None
        }
    } else {
        Some(Vec::new())
    };
    EntropyVal {
        bits_upper: bits,
        sources,
        bit_map,
        expr_key,
        max_width: Some(bits),
        const_bits: None,
        neg_of: None,
        const_factor: None,
        tuple_elems: None,
        list_elems: None,
    }
}

pub(super) fn slice_entropy_val(base_ev: EntropyVal, start: u64, width: u64, expr_key: String) -> EntropyVal {
    let wf = width as f64;
    let max_width = Some(base_ev.max_width.map_or(wf, |prev| prev.min(wf)));
    let (bit_map, sources) = match base_ev.bit_map.as_deref() {
        Some(segs) => match slice_bit_map(segs, start, width) {
            Some(sliced) => {
                let s = bit_map_to_sources(&sliced);
                (Some(sliced), s)
            }
            None => (None, cap_sources_total(&base_ev.sources, wf)),
        },
        None => (None, cap_sources_total(&base_ev.sources, wf)),
    };
    let bits_upper = cap_by_width(base_ev.bits_upper.min(sum_sources(&sources)).min(wf), max_width);
    EntropyVal {
        bits_upper,
        sources,
        bit_map,
        expr_key: Some(expr_key),
        max_width,
        const_bits: base_ev.const_bits.as_ref().map(|cb| {
            let su = usize::try_from(start).unwrap_or(MAX_CONST_BITS);
            let wu = usize::try_from(width).unwrap_or(MAX_CONST_BITS);
            cb.shr(su).truncate_bits(wu)
        }),
        neg_of: None,
        const_factor: None,
        tuple_elems: None,
        list_elems: None,
    }
}

pub(super) fn cap_by_width(bits: f64, width: Option<f64>) -> f64 {
    match width {
        Some(w) if w.is_finite() => bits.min(w.max(0.0)),
        _ => bits,
    }
}

pub(super) fn zero_entropy(expr_key: Option<String>, max_width: Option<f64>) -> EntropyVal {
    EntropyVal {
        bits_upper: 0.0,
        sources: SourceMap::new(),
        bit_map: Some(Vec::new()),
        expr_key,
        max_width,
        const_bits: None,
        neg_of: None,
        const_factor: None,
        tuple_elems: None,
        list_elems: None,
    }
}

pub(super) fn cutoff_entropy(expr_key: Option<String>) -> EntropyVal {
    EntropyVal {
        bits_upper: 0.0,
        sources: SourceMap::new(),
        bit_map: None,
        expr_key,
        max_width: None,
        const_bits: None,
        neg_of: None,
        const_factor: None,
        tuple_elems: None,
        list_elems: None,
    }
}

pub(super) fn zero_const_entropy(
    val: ConstBits,
    expr_key: Option<String>,
    max_width: Option<f64>,
) -> EntropyVal {
    let mut ev = zero_entropy(expr_key, max_width);
    ev.const_bits = Some(val);
    ev
}

pub(super) fn canonical_expr_key(expr: &Expr) -> String {
    format_expr_compact(expr)
}

pub(super) fn same_expr_key(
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

pub(super) fn merge_entropy_val(a: &EntropyVal, b: &EntropyVal) -> EntropyVal {
    let expr_key = if a.expr_key.is_some() && a.expr_key == b.expr_key {
        a.expr_key.clone()
    } else {
        None
    };
    let max_width = match (a.max_width, b.max_width) {
        (Some(wa), Some(wb)) => Some(wa.min(wb)),
        _ => None,
    };
    let const_bits = if a.const_bits.is_some() && a.const_bits == b.const_bits {
        a.const_bits.clone()
    } else {
        None
    };
    let neg_of = if a.neg_of.is_some() && a.neg_of == b.neg_of {
        a.neg_of.clone()
    } else {
        None
    };
    let const_factor = if a.const_factor.is_some() && a.const_factor == b.const_factor {
        a.const_factor.clone()
    } else {
        None
    };
    let weaker = if a.bits_upper <= b.bits_upper { a } else { b };
    EntropyVal {
        bits_upper: weaker.bits_upper,
        sources: weaker.sources.clone(),
        bit_map: weaker.bit_map.clone(),
        expr_key,
        max_width,
        const_bits,
        neg_of,
        const_factor,
        tuple_elems: merge_entropy_vec(a.tuple_elems.as_deref(), b.tuple_elems.as_deref()),
        list_elems: merge_entropy_vec(a.list_elems.as_deref(), b.list_elems.as_deref()),
    }
}

pub(super) fn merge_entropy_envs(before: &EntropyEnv, branches: &[EntropyEnv]) -> EntropyEnv {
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
