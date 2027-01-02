use super::ops_arith::{coerce_gf_pair, reject_bool_arith, reject_non_numeric_arith};
use super::types::ControlFlow;
use crate::stdlib::{
    bigint_to_be_bytes_fixed, bigint_to_value, crypto, math, set_sym_diff_values, text_bytes,
    value_to_bigint,
};
use crate::value::Value;
use num_bigint::{BigInt, Sign};
use num_traits::Zero;

pub(crate) fn eval_unary_neg(v: Value) -> Result<Value, ControlFlow> {
    if crypto::is_ec_point(&v) {
        return crypto::ec_neg(&v).map_err(ControlFlow::Error);
    }
    match v {
        Value::Int(n) => match n.checked_neg() {
            Some(neg) => Ok(Value::Int(neg)),
            None => Ok(bigint_to_value(-BigInt::from(n))),
        },
        Value::Byte(b) => Ok(Value::Int(-(b as i128))),
        Value::BigInt(b) => Ok(bigint_to_value(-b)),
        Value::Float(x) => Ok(Value::Float(-x)),
        Value::GfElem { .. } => Ok(v), // characteristic 2: -a == a
        Value::ModInt { val, modulus } => Ok(Value::ModInt {
            val: math::mod_norm(&(-val), &modulus),
            modulus,
        }),
        Value::Matrix {
            field,
            rows,
            cols,
            data,
        } => {
            let mut out = Vec::with_capacity(data.len());
            for cell in data {
                out.push(eval_unary_neg(cell)?);
            }
            Ok(Value::Matrix {
                field,
                rows,
                cols,
                data: out,
            })
        }
        other => Err(ControlFlow::Error(format!(
            "unary '-' unsupported for {}",
            other.type_name()
        ))),
    }
}

pub(crate) fn eval_unary_bitnot(v: Value) -> Result<Value, ControlFlow> {
    match v {
        Value::Int(n) => Ok(Value::Int(!n)),
        Value::Byte(b) => Ok(Value::Byte(!b)),
        Value::GfElem { val, deg, poly } => Ok(Value::GfElem {
            val: (!val) & math::gf_mask(deg),
            deg,
            poly,
        }),
        Value::BigInt(b) => Ok(bigint_to_value(!b)),
        Value::Bytes(bs) => Ok(Value::Bytes(bs.into_iter().map(|b| !b).collect())),
        Value::Bits { width, bytes } => {
            let mut out: Vec<u8> = bytes.into_iter().map(|b| !b).collect();
            Value::mask_bits_msb(width, &mut out);
            Ok(Value::Bits { width, bytes: out })
        }
        other => Err(ControlFlow::Error(format!(
            "unary '~' unsupported for {}",
            other.type_name()
        ))),
    }
}

fn eval_bits_binop(
    op_name: &str,
    w1: usize,
    a: &[u8],
    b: &[u8],
    f: fn(u8, u8) -> u8,
) -> Result<Value, ControlFlow> {
    if a.len() != b.len() {
        return Err(ControlFlow::Error(format!(
            "{op_name} byte length mismatch: {} vs {}",
            a.len(),
            b.len()
        )));
    }
    let mut out: Vec<u8> = a.iter().zip(b.iter()).map(|(&x, &y)| f(x, y)).collect();
    Value::mask_bits_msb(w1, &mut out);
    Ok(Value::Bits {
        width: w1,
        bytes: out,
    })
}

fn eval_bits_with_int(
    width: usize,
    bytes: &[u8],
    other: &Value,
    op_name: &str,
    f: fn(&BigInt, &BigInt) -> BigInt,
) -> Result<Value, ControlFlow> {
    let av = Value::bits_to_bigint(bytes);
    let bv = match other {
        Value::Bits { bytes: ob, .. } => Value::bits_to_bigint(ob),
        Value::Int(_) | Value::BigInt(_) | Value::Byte(_) => {
            value_to_bigint(other).map_err(ControlFlow::Error)?
        }
        _ => {
            return Err(ControlFlow::Error(format!(
                "operator '{op_name}' unsupported for Bits({width}) and {}",
                other.type_name()
            )));
        }
    };
    Value::new_bits_from_bigint(width, &f(&av, &bv)).map_err(ControlFlow::Error)
}

pub(super) fn rot_bytes_left(bs: &[u8], shift: usize) -> Vec<u8> {
    if bs.is_empty() {
        return Vec::new();
    }
    let total_bits = bs.len() * 8;
    let s = shift % total_bits;
    if s == 0 {
        return bs.to_vec();
    }
    let mask = (BigInt::from(1u8) << total_bits) - 1;
    let v = BigInt::from_bytes_be(Sign::Plus, bs);
    let r = ((&v << s) | (&v >> (total_bits - s))) & mask;
    bigint_to_be_bytes_fixed(&r, bs.len())
}

pub(super) fn rot_bytes_right(bs: &[u8], shift: usize) -> Vec<u8> {
    if bs.is_empty() {
        return Vec::new();
    }
    let total_bits = bs.len() * 8;
    let s = shift % total_bits;
    rot_bytes_left(bs, (total_bits - s) % total_bits)
}

#[inline(never)]
pub(crate) fn eval_bin_clmul(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_non_numeric_arith("clmul", lv, rv)?;
    let mut x = value_to_bigint(lv).map_err(ControlFlow::Error)?;
    let mut y = value_to_bigint(rv).map_err(ControlFlow::Error)?;
    let mut res = BigInt::zero();
    while !y.is_zero() {
        if (&y & BigInt::from(1)) == BigInt::from(1) {
            res ^= &x;
        }
        x <<= 1;
        y >>= 1;
    }
    Ok(bigint_to_value(res))
}

#[inline(never)]
pub(crate) fn eval_bin_xor(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    if let (Value::Bool(a), Value::Bool(b)) = (lv, rv) {
        return Ok(Value::Bool(a ^ b));
    }
    reject_bool_arith("xor", lv, rv)?;
    match (lv, rv) {
        (Value::Set(a), Value::Set(b)) => Ok(Value::Set(set_sym_diff_values(a, b))),
        (Value::List(a), Value::List(b)) => {
            if a.len() != b.len() {
                return Err(ControlFlow::Error(format!(
                    "xor list length mismatch: {} vs {}",
                    a.len(),
                    b.len()
                )));
            }
            let mut out = Vec::with_capacity(a.len());
            for (x, y) in a.iter().zip(b.iter()) {
                out.push(eval_bin_xor(x, y)?);
            }
            Ok(Value::List(out))
        }
        (Value::List(a), Value::Bytes(b)) => {
            if a.len() != b.len() {
                return Err(ControlFlow::Error(format!(
                    "xor length mismatch: list({}) vs bytes({})",
                    a.len(),
                    b.len()
                )));
            }
            let mut out = Vec::with_capacity(a.len());
            for (x, &byte) in a.iter().zip(b.iter()) {
                out.push(eval_bin_xor(x, &Value::Byte(byte))?);
            }
            Ok(Value::List(out))
        }
        (Value::Bytes(a), Value::List(b)) => {
            if a.len() != b.len() {
                return Err(ControlFlow::Error(format!(
                    "xor length mismatch: bytes({}) vs list({})",
                    a.len(),
                    b.len()
                )));
            }
            let mut out = Vec::with_capacity(a.len());
            for (&byte, y) in a.iter().zip(b.iter()) {
                out.push(eval_bin_xor(&Value::Byte(byte), y)?);
            }
            Ok(Value::List(out))
        }
        (
            Value::Matrix {
                field: f1,
                rows: r1,
                cols: c1,
                data: d1,
            },
            Value::Matrix {
                field: f2,
                rows: r2,
                cols: c2,
                data: d2,
            },
        ) => {
            if r1 != r2 || c1 != c2 {
                return Err(ControlFlow::Error(format!(
                    "matrix xor shape mismatch: {r1}x{c1} xor {r2}x{c2}"
                )));
            }
            let mut data = Vec::with_capacity(d1.len());
            for (x, y) in d1.iter().zip(d2.iter()) {
                data.push(eval_bin_xor(x, y)?);
            }
            Ok(Value::Matrix {
                field: f1.clone().or_else(|| f2.clone()),
                rows: *r1,
                cols: *c1,
                data,
            })
        }
        (Value::Bits { width: w1, bytes: a }, Value::Bits { width: w2, bytes: b }) => {
            if w1 != w2 {
                return Err(ControlFlow::Error(format!(
                    "xor bit width mismatch: Bits({w1}) vs Bits({w2})"
                )));
            }
            eval_bits_binop("xor", *w1, a, b, |x, y| x ^ y)
        }
        (Value::Bits { width, bytes: a }, Value::Bytes(b))
        | (Value::Bytes(b), Value::Bits { width, bytes: a }) => {
            eval_bits_binop("xor", *width, a, b, |x, y| x ^ y)
        }
        (Value::Bits { width, bytes }, other) | (other, Value::Bits { width, bytes }) => {
            eval_bits_with_int(*width, bytes, other, "xor", |a, b| a ^ b)
        }
        (Value::Bytes(a), Value::Bytes(b)) => text_bytes::xor_bytes_slice(a, b)
            .map(Value::Bytes)
            .map_err(ControlFlow::Error),
        (Value::Bytes(a), _) => {
            let b = bigint_to_be_bytes_fixed(&value_to_bigint(rv).map_err(ControlFlow::Error)?, a.len());
            text_bytes::xor_bytes_slice(a, &b)
                .map(Value::Bytes)
                .map_err(ControlFlow::Error)
        }
        (_, Value::Bytes(b)) => {
            let a = bigint_to_be_bytes_fixed(&value_to_bigint(lv).map_err(ControlFlow::Error)?, b.len());
            text_bytes::xor_bytes_slice(&a, b)
                .map(Value::Bytes)
                .map_err(ControlFlow::Error)
        }
        (Value::GfElem { .. }, _) | (_, Value::GfElem { .. }) => {
            let (a, b, deg, poly) = coerce_gf_pair(lv, rv)?;
            Ok(Value::GfElem {
                val: (a ^ b) & math::gf_mask(deg),
                deg,
                poly,
            })
        }
        (Value::Byte(a), Value::Byte(b)) => Ok(Value::Byte(a ^ b)),
        (Value::Byte(a), other) => {
            let b = other.as_u8().map_err(ControlFlow::Error)?;
            Ok(Value::Byte(a ^ b))
        }
        (other, Value::Byte(b)) => {
            let a = other.as_u8().map_err(ControlFlow::Error)?;
            Ok(Value::Byte(a ^ b))
        }
        (Value::Int(a), Value::Int(b)) => Ok(Value::Int(a ^ b)),
        _ => Ok(bigint_to_value(
            value_to_bigint(lv).map_err(ControlFlow::Error)?
                ^ value_to_bigint(rv).map_err(ControlFlow::Error)?,
        )),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_bitand(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_bool_arith("&", lv, rv)?;
    match (lv, rv) {
        (Value::Bits { width: w1, bytes: a }, Value::Bits { width: w2, bytes: b }) => {
            if w1 != w2 {
                return Err(ControlFlow::Error(format!(
                    "& bit width mismatch: Bits({w1}) vs Bits({w2})"
                )));
            }
            eval_bits_binop("&", *w1, a, b, |x, y| x & y)
        }
        (Value::Bits { width, bytes: a }, Value::Bytes(b))
        | (Value::Bytes(b), Value::Bits { width, bytes: a }) => {
            eval_bits_binop("&", *width, a, b, |x, y| x & y)
        }
        (Value::Bits { width, bytes }, other) | (other, Value::Bits { width, bytes }) => {
            eval_bits_with_int(*width, bytes, other, "&", |a, b| a & b)
        }
        (Value::Bytes(a), Value::Bytes(b)) => {
            let len = a.len().max(b.len());
            let mut out = vec![0u8; len];
            for i in 0..len {
                let av = if i >= len - a.len() { a[i - (len - a.len())] } else { 0 };
                let bv = if i >= len - b.len() { b[i - (len - b.len())] } else { 0 };
                out[i] = av & bv;
            }
            Ok(Value::Bytes(out))
        }
        (Value::GfElem { .. }, _) | (_, Value::GfElem { .. }) => {
            let (a, b, deg, poly) = coerce_gf_pair(lv, rv)?;
            Ok(Value::GfElem {
                val: (a & b) & math::gf_mask(deg),
                deg,
                poly,
            })
        }
        (Value::Byte(a), Value::Byte(b)) => Ok(Value::Byte(a & b)),
        (Value::Byte(a), other) => {
            let b = other.as_u8().map_err(ControlFlow::Error)?;
            Ok(Value::Byte(a & b))
        }
        (other, Value::Byte(b)) => {
            let a = other.as_u8().map_err(ControlFlow::Error)?;
            Ok(Value::Byte(a & b))
        }
        (Value::Int(a), Value::Int(b)) => Ok(Value::Int(a & b)),
        _ => Ok(bigint_to_value(
            value_to_bigint(lv).map_err(ControlFlow::Error)?
                & value_to_bigint(rv).map_err(ControlFlow::Error)?,
        )),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_bitor(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_bool_arith("|", lv, rv)?;
    match (lv, rv) {
        (Value::Bits { width: w1, bytes: a }, Value::Bits { width: w2, bytes: b }) => {
            if w1 != w2 {
                return Err(ControlFlow::Error(format!(
                    "| bit width mismatch: Bits({w1}) vs Bits({w2})"
                )));
            }
            eval_bits_binop("|", *w1, a, b, |x, y| x | y)
        }
        (Value::Bits { width, bytes: a }, Value::Bytes(b))
        | (Value::Bytes(b), Value::Bits { width, bytes: a }) => {
            eval_bits_binop("|", *width, a, b, |x, y| x | y)
        }
        (Value::Bits { width, bytes }, other) | (other, Value::Bits { width, bytes }) => {
            eval_bits_with_int(*width, bytes, other, "|", |a, b| a | b)
        }
        (Value::Bytes(a), Value::Bytes(b)) => {
            let len = a.len().max(b.len());
            let mut out = vec![0u8; len];
            for i in 0..len {
                let av = if i >= len - a.len() { a[i - (len - a.len())] } else { 0 };
                let bv = if i >= len - b.len() { b[i - (len - b.len())] } else { 0 };
                out[i] = av | bv;
            }
            Ok(Value::Bytes(out))
        }
        (Value::GfElem { .. }, _) | (_, Value::GfElem { .. }) => {
            let (a, b, deg, poly) = coerce_gf_pair(lv, rv)?;
            Ok(Value::GfElem {
                val: (a | b) & math::gf_mask(deg),
                deg,
                poly,
            })
        }
        (Value::Byte(a), Value::Byte(b)) => Ok(Value::Byte(a | b)),
        (Value::Byte(a), other) => {
            let b = other.as_u8().map_err(ControlFlow::Error)?;
            Ok(Value::Byte(a | b))
        }
        (other, Value::Byte(b)) => {
            let a = other.as_u8().map_err(ControlFlow::Error)?;
            Ok(Value::Byte(a | b))
        }
        (Value::Int(a), Value::Int(b)) => Ok(Value::Int(a | b)),
        _ => Ok(bigint_to_value(
            value_to_bigint(lv).map_err(ControlFlow::Error)?
                | value_to_bigint(rv).map_err(ControlFlow::Error)?,
        )),
    }
}
