use crate::witness::AttackWitness;
use num_bigint::BigInt;
use proofoven_eval::Value;
use proofoven_ir::type_canon::{CanonType, ModSpec, eval_const_u64};
use proofoven_syntax::{Spanned, TopDecl};
use std::time::Duration;

use super::driver::CandidateFn;

// ---------------------------------------------------------------------------
// 5f. Qualified Scheme Dispatch Helpers + Keyspace / Generic Attack Detectors
// ---------------------------------------------------------------------------

/// Wall-clock cap for the generic brute-force detector (Spec 16 D3).
pub(super) const BRK22_WALL_CLOCK_CAP: Duration = Duration::from_secs(20);
/// Maximum evaluator operations spent inside a single bounded brute-force search.
pub(super) const BRK22_MAX_EVAL_OPS: u64 = 25_000_000;

pub(super) fn tag_scheme_witness(cand: &CandidateFn<'_>, w: &mut AttackWitness) {
    let Some(sc) = &cand.scheme else {
        return;
    };
    let kind_desc = sc
        .kind
        .map(|k| format!(", kind {k:?}"))
        .unwrap_or_default();
    if !w.summary.contains(&sc.qualified_name) {
        w.summary.push_str(&format!(
            " Target scheme: `{}`{}; dispatched via canonical qualified method `{}`.",
            sc.qualified_name, kind_desc, cand.dispatch_name
        ));
    }
    if !w.diagnostic.message.contains(&sc.qualified_name) {
        w.diagnostic
            .message
            .push_str(&format!(" [scheme `{}`]", sc.qualified_name));
    }
    if !w
        .trace_steps
        .iter()
        .any(|s| s.contains(&cand.dispatch_name))
    {
        w.trace_steps.push(format!(
            "Resolved canonical qualified scheme method `{}` (scheme `{}`) in proofoven-eval -> VERIFIED",
            cand.dispatch_name, sc.qualified_name
        ));
    }
}

pub(super) fn find_lambda_bits(items: &[Spanned<TopDecl>]) -> Option<u64> {
    for item in items {
        match &item.node {
            TopDecl::SecParam { name, default } if name == "lambda" => {
                return Some(
                    default
                        .as_ref()
                        .and_then(|e| eval_const_u64(&e.node))
                        .unwrap_or(128),
                );
            }
            TopDecl::Module { params, body, .. } | TopDecl::Scheme { params, body, .. } => {
                for p in params {
                    if p.name == "lambda" || p.is_secparam {
                        return Some(
                            p.default
                                .as_ref()
                                .and_then(|e| eval_const_u64(&e.node))
                                .unwrap_or(128),
                        );
                    }
                }
                if let Some(v) = find_lambda_bits(body) {
                    return Some(v);
                }
            }
            TopDecl::Algebra { body, .. } | TopDecl::Impl { body, .. } => {
                if let Some(v) = find_lambda_bits(body) {
                    return Some(v);
                }
            }
            _ => {}
        }
    }
    None
}

#[derive(Clone, Debug)]
pub(super) struct KeySpaceInfo {
    pub(super) canon: CanonType,
    pub(super) log2: f64,
    pub(super) total_u128: Option<u128>,
    pub(super) exact_pow2_bits: Option<u64>,
}

pub(super) fn keyspace_from_canon(canon: &CanonType) -> Option<KeySpaceInfo> {
    match canon {
        CanonType::Bits(Some(w)) => {
            let w = *w;
            if w == 0 {
                return Some(KeySpaceInfo {
                    canon: canon.clone(),
                    log2: 0.0,
                    total_u128: Some(1),
                    exact_pow2_bits: Some(0),
                });
            }
            let total = if w < 128 { Some(1u128 << w) } else { None };
            Some(KeySpaceInfo {
                canon: canon.clone(),
                log2: w as f64,
                total_u128: total,
                exact_pow2_bits: Some(w),
            })
        }
        CanonType::Word(Some(w)) => {
            let w = *w;
            if w == 0 {
                return None;
            }
            let total = if w < 128 { Some(1u128 << w) } else { None };
            Some(KeySpaceInfo {
                canon: canon.clone(),
                log2: w as f64,
                total_u128: total,
                exact_pow2_bits: Some(w),
            })
        }
        CanonType::Byte => Some(KeySpaceInfo {
            canon: canon.clone(),
            log2: 8.0,
            total_u128: Some(256),
            exact_pow2_bits: Some(8),
        }),
        CanonType::Bool => Some(KeySpaceInfo {
            canon: canon.clone(),
            log2: 1.0,
            total_u128: Some(2),
            exact_pow2_bits: Some(1),
        }),
        CanonType::ZMod(ModSpec::Const(q)) | CanonType::Field(ModSpec::Const(q)) => {
            let q = *q;
            if q == 0 {
                return None;
            }
            Some(KeySpaceInfo {
                canon: canon.clone(),
                log2: (q as f64).log2(),
                total_u128: Some(q),
                exact_pow2_bits: if q.is_power_of_two() {
                    Some(q.trailing_zeros() as u64)
                } else {
                    None
                },
            })
        }
        CanonType::Array(elem, Some(len)) => {
            let len = *len as u128;
            if len == 0 {
                return None;
            }
            let sub = keyspace_from_canon(elem)?;
            let len_u32 = u32::try_from(len).ok()?;
            let total_u128 = sub.total_u128.and_then(|t| t.checked_pow(len_u32));
            let exact_pow2_bits = sub
                .exact_pow2_bits
                .and_then(|b| b.checked_mul(len as u64));
            Some(KeySpaceInfo {
                canon: canon.clone(),
                log2: sub.log2 * (len as f64),
                total_u128,
                exact_pow2_bits,
            })
        }
        CanonType::Tuple(elems) if !elems.is_empty() => {
            let mut log2 = 0.0;
            let mut total: Option<u128> = Some(1);
            let mut pow2: Option<u64> = Some(0);
            for e in elems {
                let sub = keyspace_from_canon(e)?;
                log2 += sub.log2;
                total = total.and_then(|t| sub.total_u128.and_then(|s| t.checked_mul(s)));
                pow2 = match (pow2, sub.exact_pow2_bits) {
                    (Some(a), Some(b)) => a.checked_add(b),
                    _ => None,
                };
            }
            Some(KeySpaceInfo {
                canon: canon.clone(),
                log2,
                total_u128: total,
                exact_pow2_bits: pow2,
            })
        }
        _ => None,
    }
}

pub(super) fn fmt_log2(ks: &KeySpaceInfo) -> String {
    if let Some(b) = ks.exact_pow2_bits {
        return b.to_string();
    }
    let s = format!("{:.4}", ks.log2);
    s.trim_end_matches('0').trim_end_matches('.').to_string()
}

pub(super) fn format_key_value(v: &Value) -> String {
    match v {
        Value::Bytes(bs) => {
            let mut s = String::from("0x");
            for b in bs {
                s.push_str(&format!("{b:02x}"));
            }
            s
        }
        Value::List(xs) => {
            let parts: Vec<String> = xs.iter().map(format_key_value).collect();
            format!("[{}]", parts.join(","))
        }
        Value::Tuple(xs) => {
            let parts: Vec<String> = xs.iter().map(format_key_value).collect();
            format!("({})", parts.join(","))
        }
        Value::Str(s) => format!("\"{s}\""),
        other => other.to_display_string(),
    }
}

fn big_endian_bytes_u128(idx: u128, len: usize) -> Vec<u8> {
    let mut out = vec![0u8; len];
    let mut x = idx;
    for i in (0..len).rev() {
        out[i] = (x & 0xff) as u8;
        x >>= 8;
        if x == 0 {
            break;
        }
    }
    out
}

pub(super) fn key_value_from_index(canon: &CanonType, idx: u128) -> Option<Value> {
    match canon {
        CanonType::Bits(Some(w)) => {
            let w = *w;
            if w == 0 {
                return Some(Value::Int(0));
            }
            if w == 8 {
                return Some(Value::Byte((idx & 0xff) as u8));
            }
            if w < 8 {
                return Some(Value::Int((idx & ((1u128 << w) - 1)) as i128));
            }
            let nbytes = ((w as usize) + 7) / 8;
            let mut bs = big_endian_bytes_u128(idx, nbytes);
            let rem = w % 8;
            if rem != 0 && !bs.is_empty() {
                bs[0] &= (1u8 << rem) - 1;
            }
            Some(Value::Bytes(bs))
        }
        CanonType::Word(Some(_)) | CanonType::Int | CanonType::Nat => {
            if idx <= i128::MAX as u128 {
                Some(Value::Int(idx as i128))
            } else {
                Some(Value::BigInt(BigInt::from(idx)))
            }
        }
        CanonType::Byte => Some(Value::Byte((idx & 0xff) as u8)),
        CanonType::Bool => Some(Value::Bool(idx % 2 == 1)),
        CanonType::ZMod(ModSpec::Const(q)) | CanonType::Field(ModSpec::Const(q)) => {
            let q = *q;
            if q == 0 {
                return None;
            }
            let v = idx % q;
            if v <= i128::MAX as u128 {
                Some(Value::Int(v as i128))
            } else {
                Some(Value::ModInt {
                    val: BigInt::from(v),
                    modulus: BigInt::from(q),
                })
            }
        }
        CanonType::Array(elem, Some(len)) => {
            let len = *len as usize;
            if matches!(
                elem.as_ref(),
                CanonType::Byte | CanonType::Bits(Some(8))
            ) {
                return Some(Value::Bytes(big_endian_bytes_u128(idx, len)));
            }
            let sub = keyspace_from_canon(elem)?.total_u128?;
            if sub == 0 {
                return None;
            }
            let mut digits = vec![0u128; len];
            let mut rem = idx;
            for i in (0..len).rev() {
                digits[i] = rem % sub;
                rem /= sub;
            }
            let mut out = Vec::with_capacity(len);
            for d in digits {
                out.push(key_value_from_index(elem, d)?);
            }
            Some(Value::List(out))
        }
        CanonType::Tuple(elems) => {
            let mut totals = Vec::with_capacity(elems.len());
            for e in elems {
                totals.push(keyspace_from_canon(e)?.total_u128?);
            }
            let mut rem = idx;
            let mut digits = vec![0u128; elems.len()];
            for i in (0..elems.len()).rev() {
                let t = totals[i];
                if t == 0 {
                    return None;
                }
                digits[i] = rem % t;
                rem /= t;
            }
            let mut out = Vec::with_capacity(elems.len());
            for (e, d) in elems.iter().zip(digits) {
                out.push(key_value_from_index(e, d)?);
            }
            Some(Value::Tuple(out))
        }
        _ => None,
    }
}

pub(super) fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = x;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

pub(super) fn sample_probe_value(canon: &CanonType, seed: u64, len_hint: Option<usize>) -> Option<Value> {
    let mut st = seed;
    match canon {
        CanonType::Byte => Some(Value::Byte((splitmix64(st) & 0xff) as u8)),
        CanonType::Bits(Some(w)) => {
            let w = *w;
            if w == 8 {
                return Some(Value::Byte((splitmix64(st) & 0xff) as u8));
            }
            if w < 8 {
                return Some(Value::Int(
                    (splitmix64(st) & ((1u64 << w) - 1)) as i128,
                ));
            }
            let nbytes = ((w as usize) + 7) / 8;
            let mut bs = Vec::with_capacity(nbytes);
            for _ in 0..nbytes {
                st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
                bs.push((splitmix64(st) & 0xff) as u8);
            }
            let rem = w % 8;
            if rem != 0 && !bs.is_empty() {
                bs[0] &= (1u8 << rem) - 1;
            }
            Some(Value::Bytes(bs))
        }
        CanonType::Bits(None) => {
            let mut bs = vec![0u8; len_hint.unwrap_or(16)];
            for b in &mut bs {
                st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
                *b = (splitmix64(st) & 0xff) as u8;
            }
            Some(Value::Bytes(bs))
        }
        CanonType::Word(Some(w)) => {
            let w = *w;
            let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
            Some(Value::Int((splitmix64(st) & mask) as i128))
        }
        CanonType::Word(None) | CanonType::Int | CanonType::Nat => {
            Some(Value::Int((splitmix64(st) & 0xffff_ffff) as i128))
        }
        CanonType::Bool => Some(Value::Bool((splitmix64(st) & 1) == 1)),
        CanonType::ZMod(ModSpec::Const(q)) | CanonType::Field(ModSpec::Const(q)) => {
            let q = *q;
            if q == 0 {
                return None;
            }
            let v = ((splitmix64(st) as u128) % q) as i128;
            Some(Value::Int(v))
        }
        CanonType::Bytes => {
            let mut bs = vec![0u8; len_hint.unwrap_or(16)];
            for b in &mut bs {
                st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
                *b = (splitmix64(st) & 0xff) as u8;
            }
            Some(Value::Bytes(bs))
        }
        CanonType::Str => {
            let n = len_hint.unwrap_or(16);
            let mut s = String::with_capacity(n);
            for _ in 0..n {
                st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
                s.push((b'A' + (splitmix64(st) % 26) as u8) as char);
            }
            Some(Value::Str(s))
        }
        CanonType::Array(elem, Some(len)) => {
            let len = *len as usize;
            if matches!(
                elem.as_ref(),
                CanonType::Byte | CanonType::Bits(Some(8))
            ) {
                let mut bs = vec![0u8; len];
                for b in &mut bs {
                    st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
                    *b = (splitmix64(st) & 0xff) as u8;
                }
                return Some(Value::Bytes(bs));
            }
            let mut out = Vec::with_capacity(len);
            for i in 0..len {
                out.push(sample_probe_value(
                    elem,
                    st.wrapping_add((i as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15)),
                    None,
                )?);
            }
            Some(Value::List(out))
        }
        CanonType::Array(elem, None) => {
            let len = len_hint.unwrap_or(16);
            if matches!(
                elem.as_ref(),
                CanonType::Byte | CanonType::Bits(Some(8))
            ) {
                let mut bs = vec![0u8; len];
                for b in &mut bs {
                    st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
                    *b = (splitmix64(st) & 0xff) as u8;
                }
                return Some(Value::Bytes(bs));
            }
            let mut out = Vec::with_capacity(len);
            for i in 0..len {
                out.push(sample_probe_value(
                    elem,
                    st.wrapping_add((i as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15)),
                    None,
                )?);
            }
            Some(Value::List(out))
        }
        CanonType::Tuple(elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for (i, e) in elems.iter().enumerate() {
                out.push(sample_probe_value(
                    e,
                    st.wrapping_add((i as u64 + 1).wrapping_mul(0x517C_C1B7_2722_0A95)),
                    None,
                )?);
            }
            Some(Value::Tuple(out))
        }
        _ => None,
    }
}

