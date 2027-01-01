//! Bit-interval sets and linear output-to-source bit mappings for entropy tracking.

use std::collections::BTreeMap;

use super::MAX_BIT_INTERVALS;

#[derive(Debug, Clone, PartialEq)]
pub(super) enum SourceBits {
    /// Sorted, merged, non-overlapping half-open bit intervals `[lo, hi)` of the original source.
    Intervals(Vec<(u64, u64)>),
    /// Unstructured upper bound when exact bit positions are destroyed (e.g., arithmetic/hash).
    Cap(f64),
}

/// Maps output bit positions `[out_lo, out_lo + len)` (LSB-0) linearly to
/// source bit positions `[src_lo, src_lo + len)` of source `src`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct BitSeg {
    pub(super) out_lo: u64,
    pub(super) len: u64,
    pub(super) src: String,
    pub(super) src_lo: u64,
}

pub(super) type SourceMap = BTreeMap<String, SourceBits>;

fn merge_intervals(mut vs: Vec<(u64, u64)>) -> Vec<(u64, u64)> {
    vs.retain(|(lo, hi)| lo < hi);
    if vs.len() <= 1 {
        return vs;
    }
    vs.sort_unstable();
    let mut out: Vec<(u64, u64)> = Vec::with_capacity(vs.len());
    for (lo, hi) in vs {
        if let Some(last) = out.last_mut()
            && lo <= last.1
        {
            last.1 = last.1.max(hi);
        } else {
            out.push((lo, hi));
        }
    }
    out
}

fn interval_bits(vs: &[(u64, u64)]) -> f64 {
    vs.iter()
        .map(|(lo, hi)| hi.saturating_sub(*lo) as f64)
        .sum()
}

fn source_bits_count(sb: &SourceBits) -> f64 {
    match sb {
        SourceBits::Intervals(vs) => interval_bits(vs),
        SourceBits::Cap(c) => {
            if c.is_finite() && *c > 0.0 {
                *c
            } else {
                0.0
            }
        }
    }
}

fn union_source_bits(a: &SourceBits, b: &SourceBits) -> SourceBits {
    match (a, b) {
        (SourceBits::Intervals(ia), SourceBits::Intervals(ib)) => {
            let mut combined = Vec::with_capacity(ia.len() + ib.len());
            combined.extend_from_slice(ia);
            combined.extend_from_slice(ib);
            let merged = merge_intervals(combined);
            if merged.len() <= MAX_BIT_INTERVALS {
                SourceBits::Intervals(merged)
            } else {
                SourceBits::Cap(interval_bits(&merged))
            }
        }
        _ => SourceBits::Cap(source_bits_count(a).max(source_bits_count(b))),
    }
}

pub(super) fn combine_sources(s1: &SourceMap, s2: &SourceMap) -> SourceMap {
    let mut out = s1.clone();
    for (k, v) in s2 {
        out.entry(k.clone())
            .and_modify(|prev| *prev = union_source_bits(prev, v))
            .or_insert_with(|| v.clone());
    }
    out
}

pub(super) fn sum_sources(s: &SourceMap) -> f64 {
    s.values()
        .map(source_bits_count)
        .filter(|v| v.is_finite() && *v > 0.0)
        .sum()
}

pub(super) fn bit_map_to_sources(segs: &[BitSeg]) -> SourceMap {
    let mut raw: BTreeMap<String, Vec<(u64, u64)>> = BTreeMap::new();
    for seg in segs {
        if seg.len == 0 {
            continue;
        }
        let src_hi = seg.src_lo.saturating_add(seg.len);
        raw.entry(seg.src.clone())
            .or_default()
            .push((seg.src_lo, src_hi));
    }
    let mut out = SourceMap::new();
    for (k, ivs) in raw {
        let merged = merge_intervals(ivs);
        if merged.len() <= MAX_BIT_INTERVALS {
            out.insert(k, SourceBits::Intervals(merged));
        } else {
            out.insert(k, SourceBits::Cap(interval_bits(&merged)));
        }
    }
    out
}

fn intersect_intervals(a: &[(u64, u64)], b: &[(u64, u64)]) -> Vec<(u64, u64)> {
    let mut out = Vec::new();
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        let lo = a[i].0.max(b[j].0);
        let hi = a[i].1.min(b[j].1);
        if lo < hi {
            out.push((lo, hi));
        }
        if a[i].1 < b[j].1 {
            i += 1;
        } else {
            j += 1;
        }
    }
    out
}

fn subtract_intervals(seg: (u64, u64), cut: &[(u64, u64)]) -> Vec<(u64, u64)> {
    let (mut cur, end) = seg;
    let mut out = Vec::new();
    for &(cl, ch) in cut {
        if ch <= cur {
            continue;
        }
        if cl >= end {
            break;
        }
        if cl > cur {
            out.push((cur, cl));
        }
        cur = cur.max(ch);
        if cur >= end {
            break;
        }
    }
    if cur < end {
        out.push((cur, end));
    }
    out
}

pub(super) fn mask_bit_map(segs: &[BitSeg], mask_ivs: &[(u64, u64)]) -> Option<Vec<BitSeg>> {
    let mut out = Vec::new();
    for seg in segs {
        let seg_hi = seg.out_lo.saturating_add(seg.len);
        for (ol, oh) in intersect_intervals(&[(seg.out_lo, seg_hi)], mask_ivs) {
            out.push(BitSeg {
                out_lo: ol,
                len: oh - ol,
                src: seg.src.clone(),
                src_lo: seg.src_lo.saturating_add(ol - seg.out_lo),
            });
            if out.len() > MAX_BIT_INTERVALS {
                return None;
            }
        }
    }
    out.sort_by_key(|s| s.out_lo);
    Some(out)
}

pub(super) fn clear_mask_from_bit_map(segs: &[BitSeg], mask_ivs: &[(u64, u64)]) -> Option<Vec<BitSeg>> {
    let mut out = Vec::new();
    for seg in segs {
        let seg_hi = seg.out_lo.saturating_add(seg.len);
        for (ol, oh) in subtract_intervals((seg.out_lo, seg_hi), mask_ivs) {
            out.push(BitSeg {
                out_lo: ol,
                len: oh - ol,
                src: seg.src.clone(),
                src_lo: seg.src_lo.saturating_add(ol - seg.out_lo),
            });
            if out.len() > MAX_BIT_INTERVALS {
                return None;
            }
        }
    }
    out.sort_by_key(|s| s.out_lo);
    Some(out)
}

pub(super) fn shift_left_bit_map(segs: &[BitSeg], shift: u64, width: Option<u64>) -> Option<Vec<BitSeg>> {
    let mut out = Vec::new();
    for seg in segs {
        let new_lo = seg.out_lo.checked_add(shift)?;
        let new_hi = new_lo.checked_add(seg.len)?;
        let (cl, ch) = match width {
            Some(w) => (new_lo.min(w), new_hi.min(w)),
            None => (new_lo, new_hi),
        };
        if cl < ch {
            out.push(BitSeg {
                out_lo: cl,
                len: ch - cl,
                src: seg.src.clone(),
                src_lo: seg.src_lo.saturating_add(cl - new_lo),
            });
            if out.len() > MAX_BIT_INTERVALS {
                return None;
            }
        }
    }
    out.sort_by_key(|s| s.out_lo);
    Some(out)
}

pub(super) fn shift_right_bit_map(segs: &[BitSeg], shift: u64) -> Option<Vec<BitSeg>> {
    let mut out = Vec::new();
    for seg in segs {
        let seg_hi = seg.out_lo.saturating_add(seg.len);
        if seg_hi <= shift {
            continue;
        }
        let cl = seg.out_lo.max(shift);
        out.push(BitSeg {
            out_lo: cl - shift,
            len: seg_hi - cl,
            src: seg.src.clone(),
            src_lo: seg.src_lo.saturating_add(cl - seg.out_lo),
        });
        if out.len() > MAX_BIT_INTERVALS {
            return None;
        }
    }
    out.sort_by_key(|s| s.out_lo);
    Some(out)
}

pub(super) fn slice_bit_map(segs: &[BitSeg], start: u64, width: u64) -> Option<Vec<BitSeg>> {
    if width == 0 {
        return Some(Vec::new());
    }
    let end = start.saturating_add(width);
    let masked = mask_bit_map(segs, &[(start, end)])?;
    shift_right_bit_map(&masked, start)
}

pub(super) fn union_disjoint_bit_maps(a: &[BitSeg], b: &[BitSeg]) -> Option<Vec<BitSeg>> {
    let mut all = Vec::with_capacity(a.len() + b.len());
    all.extend_from_slice(a);
    all.extend_from_slice(b);
    all.sort_by_key(|s| (s.out_lo, s.len));
    let mut out: Vec<BitSeg> = Vec::with_capacity(all.len());
    for seg in all {
        if seg.len == 0 {
            continue;
        }
        if let Some(prev) = out.last_mut() {
            let prev_hi = prev.out_lo.saturating_add(prev.len);
            if seg.out_lo < prev_hi {
                // Overlapping output bits: keep only if exact duplicate segment.
                if *prev == seg {
                    continue;
                }
                return None;
            }
            if seg.out_lo == prev_hi
                && prev.src == seg.src
                && prev.src_lo.saturating_add(prev.len) == seg.src_lo
            {
                prev.len = prev.len.saturating_add(seg.len);
                continue;
            }
        }
        out.push(seg);
        if out.len() > MAX_BIT_INTERVALS {
            return None;
        }
    }
    Some(out)
}

pub(super) fn union_out_bit_width(a: &[BitSeg], b: &[BitSeg]) -> f64 {
    let mut ivs = Vec::with_capacity(a.len() + b.len());
    for seg in a.iter().chain(b.iter()) {
        if seg.len > 0 {
            ivs.push((seg.out_lo, seg.out_lo.saturating_add(seg.len)));
        }
    }
    let merged = merge_intervals(ivs);
    interval_bits(&merged)
}

pub(super) fn cap_sources_total(sources: &SourceMap, cap: f64) -> SourceMap {
    let mut out = SourceMap::new();
    for (k, v) in sources {
        let cur = source_bits_count(v);
        if cur > cap {
            out.insert(k.clone(), SourceBits::Cap(cap.max(0.0)));
        } else {
            out.insert(k.clone(), v.clone());
        }
    }
    out
}
