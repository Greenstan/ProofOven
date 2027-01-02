use super::ops_bits::{rot_bytes_left, rot_bytes_right};
use super::types::ControlFlow;
use crate::stdlib::{
    bigint_to_be_bytes_fixed, bigint_to_value, math, value_key_string, value_to_bigint,
    value_to_bytes_compact, values_equal,
};
use crate::value::Value;
use num_bigint::{BigInt, Sign};
use num_traits::{Signed, ToPrimitive};
use std::collections::BTreeSet;

fn shift_rotate_count(rv: &Value, op: &str) -> Result<BigInt, ControlFlow> {
    let b = value_to_bigint(rv).map_err(ControlFlow::Error)?;
    if b.is_negative() {
        return Err(ControlFlow::Error(format!(
            "E_SHIFT_INVALID_COUNT: `{op}` count must be non-negative, got {b}"
        )));
    }
    Ok(b)
}

fn bounded_shift_count(b: &BigInt, width: usize, op: &str) -> Result<usize, ControlFlow> {
    if *b > BigInt::from(width) {
        return Err(ControlFlow::Error(format!(
            "E_SHIFT_INVALID_COUNT: `{op}` count {b} must be in 0..={width} (width-bounded)"
        )));
    }
    Ok(b.to_usize().unwrap_or(width))
}

fn bigint_shift_count(b: &BigInt, op: &str) -> Result<usize, ControlFlow> {
    const MAX_BIGINT_SHIFT: usize = 1_000_000;
    if *b > BigInt::from(MAX_BIGINT_SHIFT) {
        return Err(ControlFlow::Error(format!(
            "E_SHIFT_INVALID_COUNT: `{op}` count {b} exceeds limit {MAX_BIGINT_SHIFT}"
        )));
    }
    Ok(b.to_usize().unwrap_or(MAX_BIGINT_SHIFT))
}

#[inline(never)]
pub(crate) fn eval_bin_shl(lv: Value, rv: Value) -> Result<Value, ControlFlow> {
    let cb = shift_rotate_count(&rv, "<<")?;
    match lv {
        Value::Byte(a) => {
            let s = bounded_shift_count(&cb, 8, "<<")?;
            Ok(Value::Byte(if s >= 8 { 0 } else { a << s }))
        }
        Value::Bits { width, bytes } => {
            let s = bounded_shift_count(&cb, width, "<<")?;
            if s >= width {
                return Value::new_bits(width, vec![0u8; bytes.len()]).map_err(ControlFlow::Error);
            }
            let v = Value::bits_to_bigint(&bytes) << s;
            Value::new_bits_from_bigint(width, &v).map_err(ControlFlow::Error)
        }
        Value::GfElem { val, deg, poly } => {
            let s = bounded_shift_count(&cb, deg as usize, "<<")?;
            let r = if s >= deg as usize {
                0
            } else {
                (val << s) & math::gf_mask(deg)
            };
            Ok(Value::GfElem { val: r, deg, poly })
        }
        Value::Bytes(bs) => {
            let width = bs.len() * 8;
            let s = bounded_shift_count(&cb, width, "<<")?;
            if s >= width {
                return Ok(Value::Bytes(vec![0u8; bs.len()]));
            }
            let mask = (BigInt::from(1u8) << width) - 1;
            let v = (BigInt::from_bytes_be(Sign::Plus, &bs) << s) & mask;
            Ok(Value::Bytes(bigint_to_be_bytes_fixed(&v, bs.len())))
        }
        Value::Int(a) => {
            let s = bounded_shift_count(&cb, 128, "<<")?;
            if s >= 128 {
                Ok(Value::Int(0))
            } else {
                Ok(Value::Int(((a as u128) << s) as i128))
            }
        }
        Value::BigInt(b) => {
            let s = bigint_shift_count(&cb, "<<")?;
            Ok(bigint_to_value(b << s))
        }
        other => Err(ControlFlow::Error(format!("'<<' unsupported for {}", other.type_name()))),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_shr(lv: Value, rv: Value) -> Result<Value, ControlFlow> {
    let cb = shift_rotate_count(&rv, ">>")?;
    match lv {
        Value::Byte(a) => {
            let s = bounded_shift_count(&cb, 8, ">>")?;
            Ok(Value::Byte(if s >= 8 { 0 } else { a >> s }))
        }
        Value::Bits { width, bytes } => {
            let s = bounded_shift_count(&cb, width, ">>")?;
            if s >= width {
                return Value::new_bits(width, vec![0u8; bytes.len()]).map_err(ControlFlow::Error);
            }
            let v = Value::bits_to_bigint(&bytes) >> s;
            Value::new_bits_from_bigint(width, &v).map_err(ControlFlow::Error)
        }
        Value::GfElem { val, deg, poly } => {
            let s = bounded_shift_count(&cb, deg as usize, ">>")?;
            let r = if s >= deg as usize {
                0
            } else {
                (val >> s) & math::gf_mask(deg)
            };
            Ok(Value::GfElem { val: r, deg, poly })
        }
        Value::Bytes(bs) => {
            let width = bs.len() * 8;
            let s = bounded_shift_count(&cb, width, ">>")?;
            if s >= width {
                return Ok(Value::Bytes(vec![0u8; bs.len()]));
            }
            let v = BigInt::from_bytes_be(Sign::Plus, &bs) >> s;
            Ok(Value::Bytes(bigint_to_be_bytes_fixed(&v, bs.len())))
        }
        Value::Int(a) => {
            let s = bounded_shift_count(&cb, 128, ">>")?;
            if s >= 128 {
                Ok(Value::Int(if a < 0 { -1 } else { 0 }))
            } else {
                Ok(Value::Int(a >> s))
            }
        }
        Value::BigInt(b) => {
            let s = bigint_shift_count(&cb, ">>")?;
            Ok(bigint_to_value(b >> s))
        }
        other => Err(ControlFlow::Error(format!("'>>' unsupported for {}", other.type_name()))),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_rotl(lv: Value, rv: Value) -> Result<Value, ControlFlow> {
    let cb = shift_rotate_count(&rv, "<<<")?;
    match lv {
        Value::Byte(a) => {
            let s = bounded_shift_count(&cb, 8, "<<<")?;
            Ok(Value::Byte(a.rotate_left((s % 8) as u32)))
        }
        Value::Bits { width, bytes } => {
            let s = bounded_shift_count(&cb, width, "<<<")?;
            if width == 0 {
                return Ok(Value::Bits {
                    width: 0,
                    bytes: Vec::new(),
                });
            }
            let rot = s % width;
            if rot == 0 {
                return Value::new_bits(width, bytes).map_err(ControlFlow::Error);
            }
            let v = Value::bits_to_bigint(&bytes);
            let mask = (BigInt::from(1u8) << width) - BigInt::from(1u8);
            let out = ((&v << rot) | (&v >> (width - rot))) & mask;
            Value::new_bits_from_bigint(width, &out).map_err(ControlFlow::Error)
        }
        Value::GfElem { val, deg, poly } => {
            let s = bounded_shift_count(&cb, deg as usize, "<<<")?;
            Ok(Value::GfElem {
                val: math::gf_rotl(val, deg, s as i128),
                deg,
                poly,
            })
        }
        Value::Bytes(bs) => {
            let width = bs.len() * 8;
            let s = bounded_shift_count(&cb, width, "<<<")?;
            Ok(Value::Bytes(rot_bytes_left(&bs, s % width.max(1))))
        }
        Value::Int(a) => {
            let s = bounded_shift_count(&cb, 128, "<<<")?;
            Ok(Value::Int(((a as u128).rotate_left((s % 128) as u32)) as i128))
        }
        other => Err(ControlFlow::Error(format!("'<<<' unsupported for {}", other.type_name()))),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_rotr(lv: Value, rv: Value) -> Result<Value, ControlFlow> {
    let cb = shift_rotate_count(&rv, ">>>")?;
    match lv {
        Value::Byte(a) => {
            let s = bounded_shift_count(&cb, 8, ">>>")?;
            Ok(Value::Byte(a.rotate_right((s % 8) as u32)))
        }
        Value::Bits { width, bytes } => {
            let s = bounded_shift_count(&cb, width, ">>>")?;
            if width == 0 {
                return Ok(Value::Bits {
                    width: 0,
                    bytes: Vec::new(),
                });
            }
            let rot = s % width;
            if rot == 0 {
                return Value::new_bits(width, bytes).map_err(ControlFlow::Error);
            }
            let v = Value::bits_to_bigint(&bytes);
            let mask = (BigInt::from(1u8) << width) - BigInt::from(1u8);
            let out = ((&v >> rot) | (&v << (width - rot))) & mask;
            Value::new_bits_from_bigint(width, &out).map_err(ControlFlow::Error)
        }
        Value::GfElem { val, deg, poly } => {
            let s = bounded_shift_count(&cb, deg as usize, ">>>")?;
            Ok(Value::GfElem {
                val: math::gf_rotr(val, deg, s as i128),
                deg,
                poly,
            })
        }
        Value::Bytes(bs) => {
            let width = bs.len() * 8;
            let s = bounded_shift_count(&cb, width, ">>>")?;
            Ok(Value::Bytes(rot_bytes_right(&bs, s % width.max(1))))
        }
        Value::Int(a) => {
            let s = bounded_shift_count(&cb, 128, ">>>")?;
            Ok(Value::Int(((a as u128).rotate_right((s % 128) as u32)) as i128))
        }
        other => Err(ControlFlow::Error(format!("'>>>' unsupported for {}", other.type_name()))),
    }
}

fn try_flatten_byte_list(xs: &[Value]) -> Result<Option<Vec<u8>>, ControlFlow> {
    if xs.is_empty() {
        return Ok(Some(Vec::new()));
    }
    if !xs
        .iter()
        .all(|x| matches!(x, Value::Byte(_) | Value::Int(_) | Value::BigInt(_)))
    {
        return Ok(None);
    }
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        match x {
            Value::Byte(b) => out.push(*b),
            Value::Int(n) if (0..=255).contains(n) => out.push(*n as u8),
            other => {
                return Err(ControlFlow::Error(format!(
                    "byte list element {} is out of range (expected 0..=255)",
                    other.to_display_string()
                )));
            }
        }
    }
    Ok(Some(out))
}

#[inline(never)]
pub(crate) fn eval_bin_concat(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    match (lv, rv) {
        (Value::List(a), Value::List(b)) => {
            let mut out = a.clone();
            out.extend_from_slice(b);
            Ok(Value::List(out))
        }
        (Value::Str(a), Value::Str(b)) => Ok(Value::Str(format!("{a}{b}"))),
        (Value::Bits { width: w1, bytes: b1 }, Value::Bits { width: w2, bytes: b2 }) => {
            let total = w1
                .checked_add(*w2)
                .ok_or_else(|| ControlFlow::Error("Bits concat width overflow".to_string()))?;
            let _ = Value::checked_bits_byte_len(total).map_err(ControlFlow::Error)?;
            if *w1 % 8 == 0 && *w2 % 8 == 0 {
                let mut out = b1.clone();
                out.extend_from_slice(b2);
                Value::new_bits(total, out).map_err(ControlFlow::Error)
            } else {
                let hi = Value::bits_to_bigint(b1) << *w2;
                let lo = Value::bits_to_bigint(b2);
                Value::new_bits_from_bigint(total, &(hi | lo)).map_err(ControlFlow::Error)
            }
        }
        (Value::Bytes(b1) | Value::Bits { bytes: b1, .. }, Value::List(xs)) => {
            if let Some(b2) = try_flatten_byte_list(xs)? {
                let mut out = Vec::with_capacity(b1.len() + b2.len());
                out.extend_from_slice(b1);
                out.extend_from_slice(&b2);
                return Ok(Value::Bytes(out));
            }
            let mut out = b1.clone();
            out.extend_from_slice(&value_to_bytes_compact(rv).map_err(ControlFlow::Error)?);
            Ok(Value::Bytes(out))
        }
        (Value::List(xs), Value::Bytes(b2) | Value::Bits { bytes: b2, .. }) => {
            if let Some(b1) = try_flatten_byte_list(xs)? {
                let mut out = Vec::with_capacity(b1.len() + b2.len());
                out.extend_from_slice(&b1);
                out.extend_from_slice(b2);
                return Ok(Value::Bytes(out));
            }
            let mut out = value_to_bytes_compact(lv).map_err(ControlFlow::Error)?;
            out.extend_from_slice(b2);
            Ok(Value::Bytes(out))
        }
        (Value::Bits { bytes: b1, .. }, rv_other) => {
            let mut out = b1.clone();
            let rhs_bytes = match rv_other.as_bytes_slice() {
                Some(bs) => bs.to_vec(),
                None => value_to_bytes_compact(rv_other).map_err(ControlFlow::Error)?,
            };
            out.extend_from_slice(&rhs_bytes);
            Ok(Value::Bytes(out))
        }
        (lv_other, Value::Bits { bytes: b2, .. }) => {
            let mut out = match lv_other.as_bytes_slice() {
                Some(bs) => bs.to_vec(),
                None => value_to_bytes_compact(lv_other).map_err(ControlFlow::Error)?,
            };
            out.extend_from_slice(b2);
            Ok(Value::Bytes(out))
        }
        _ => {
            let mut out = value_to_bytes_compact(lv).map_err(ControlFlow::Error)?;
            out.extend_from_slice(&value_to_bytes_compact(rv).map_err(ControlFlow::Error)?);
            Ok(Value::Bytes(out))
        }
    }
}

#[inline(never)]
pub(crate) fn eval_bin_inter(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    let (Value::Set(a) | Value::List(a), Value::Set(b) | Value::List(b)) = (lv, rv) else {
        return Err(ControlFlow::Error("inter expects sets/lists".to_string()));
    };
    let both_lists = matches!(lv, Value::List(_)) && matches!(rv, Value::List(_));
    let b_keys: BTreeSet<String> = b.iter().map(value_key_string).collect();
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(a.len().min(b_keys.len()));
    for x in a {
        let k = value_key_string(x);
        if b_keys.contains(&k) && seen.insert(k) {
            out.push(x.clone());
        }
    }
    Ok(if both_lists { Value::List(out) } else { Value::Set(out) })
}

#[inline(never)]
pub(crate) fn eval_bin_union(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    let (Value::Set(a) | Value::List(a), Value::Set(b) | Value::List(b)) = (lv, rv) else {
        return Err(ControlFlow::Error("union expects sets/lists".to_string()));
    };
    let both_lists = matches!(lv, Value::List(_)) && matches!(rv, Value::List(_));
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(a.len() + b.len());
    for x in a.iter().chain(b.iter()) {
        if seen.insert(value_key_string(x)) {
            out.push(x.clone());
        }
    }
    Ok(if both_lists { Value::List(out) } else { Value::Set(out) })
}

#[inline(never)]
pub(crate) fn eval_bin_in(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    match rv {
        Value::Struct { name, .. } => Err(ControlFlow::Error(format!(
            "'in' unsupported for Struct '{name}'"
        ))),
        Value::Range {
            start,
            end,
            inclusive,
            step,
        } => {
            let x = lv.as_i128().map_err(ControlFlow::Error)?;
            if *step == 0 {
                return Ok(Value::Bool(false));
            }
            let in_bounds = if *inclusive {
                x >= *start && x <= *end
            } else {
                x >= *start && x < *end
            };
            if !in_bounds {
                return Ok(Value::Bool(false));
            }
            let mag = step.unsigned_abs();
            if mag == 1 {
                return Ok(Value::Bool(true));
            }
            if *step > 0 {
                let offset = (x as u128).wrapping_sub(*start as u128);
                Ok(Value::Bool(offset % mag == 0))
            } else {
                let top = if *inclusive {
                    *end
                } else {
                    match end.checked_sub(1) {
                        Some(v) => v,
                        None => return Ok(Value::Bool(false)),
                    }
                };
                let offset = (top as u128).wrapping_sub(x as u128);
                Ok(Value::Bool(offset % mag == 0))
            }
        }
        Value::Set(xs) | Value::List(xs) | Value::Tuple(xs) => {
            Ok(Value::Bool(xs.iter().any(|x| values_equal(lv, x))))
        }
        Value::Map(m) => {
            let k = match lv {
                Value::Str(s) => s.clone(),
                other => other.to_display_string(),
            };
            Ok(Value::Bool(m.contains_key(&k)))
        }
        Value::Str(hay) => Ok(Value::Bool(hay.contains(lv.as_str().map_err(ControlFlow::Error)?))),
        Value::Lattice(lat) => {
            let elems = match lv {
                Value::List(xs) | Value::Tuple(xs) => xs,
                other => {
                    return Err(ControlFlow::Error(format!(
                        "'in' Lattice expects integer List/Tuple on LHS, got {}",
                        other.type_name()
                    )));
                }
            };
            if elems.len() != lat.dim {
                return Ok(Value::Bool(false));
            }
            let mut vec = Vec::with_capacity(elems.len());
            for x in elems {
                match value_to_bigint(x) {
                    Ok(bi) => vec.push(bi),
                    Err(_) => return Ok(Value::Bool(false)),
                }
            }
            Ok(Value::Bool(proofoven_lattice::contains(&lat.rows(), &vec)))
        }
        other => Err(ControlFlow::Error(format!("'in' unsupported for RHS {}", other.type_name()))),
    }
}
