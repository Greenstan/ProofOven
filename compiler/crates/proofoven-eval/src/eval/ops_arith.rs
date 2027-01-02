use super::types::ControlFlow;
use crate::stdlib::{bigint_to_value, crypto, math, set_diff_values, value_to_bigint, value_to_f64};
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::Zero;

pub(super) fn coerce_gf_pair(lv: &Value, rv: &Value) -> Result<(u64, u64, u8, u64), ControlFlow> {
    match (lv, rv) {
        (
            Value::GfElem {
                val: a,
                deg: d1,
                poly: p1,
            },
            Value::GfElem {
                val: b,
                deg: d2,
                poly: p2,
            },
        ) => {
            if d1 != d2 || p1 != p2 {
                return Err(ControlFlow::Error(format!(
                    "incompatible GF fields: GF(2^{d1}, 0x{p1:x}) vs GF(2^{d2}, 0x{p2:x})"
                )));
            }
            Ok((*a, *b, *d1, *p1))
        }
        (Value::GfElem { val: a, deg, poly }, other) => {
            let Value::GfElem { val: b, .. } =
                math::coerce_to_gf(other, *deg, *poly).map_err(ControlFlow::Error)?
            else {
                unreachable!()
            };
            Ok((*a, b, *deg, *poly))
        }
        (other, Value::GfElem { val: b, deg, poly }) => {
            let Value::GfElem { val: a, .. } =
                math::coerce_to_gf(other, *deg, *poly).map_err(ControlFlow::Error)?
            else {
                unreachable!()
            };
            Ok((a, *b, *deg, *poly))
        }
        _ => unreachable!(),
    }
}

pub(super) fn coerce_mod_pair(lv: &Value, rv: &Value) -> Result<(BigInt, BigInt, BigInt), ControlFlow> {
    match (lv, rv) {
        (
            Value::ModInt {
                val: a,
                modulus: m1,
            },
            Value::ModInt {
                val: b,
                modulus: m2,
            },
        ) => {
            if m1 != m2 {
                return Err(ControlFlow::Error(format!(
                    "incompatible Z(n) moduli: Z({m1}) vs Z({m2})"
                )));
            }
            Ok((a.clone(), b.clone(), m1.clone()))
        }
        (Value::ModInt { val: a, modulus }, other) => {
            let b = math::mod_norm(&value_to_bigint(other).map_err(ControlFlow::Error)?, modulus);
            Ok((a.clone(), b, modulus.clone()))
        }
        (other, Value::ModInt { val: b, modulus }) => {
            let a = math::mod_norm(&value_to_bigint(other).map_err(ControlFlow::Error)?, modulus);
            Ok((a, b.clone(), modulus.clone()))
        }
        _ => unreachable!(),
    }
}

fn zero_for_field(field: &Option<Box<Value>>, sample: Option<&Value>) -> Value {
    if let Some(fd) = field {
        if let Some((deg, poly)) = math::extract_gf_desc(fd) {
            return Value::GfElem { val: 0, deg, poly };
        }
        if let Some(modulus) = math::extract_mod_ring_desc(fd) {
            return Value::ModInt {
                val: BigInt::zero(),
                modulus,
            };
        }
    }
    match sample {
        Some(Value::GfElem { deg, poly, .. }) => Value::GfElem {
            val: 0,
            deg: *deg,
            poly: *poly,
        },
        Some(Value::ModInt { modulus, .. }) => Value::ModInt {
            val: BigInt::zero(),
            modulus: modulus.clone(),
        },
        _ => Value::Int(0),
    }
}

#[inline]
pub(super) fn reject_bool_arith(op: &str, lv: &Value, rv: &Value) -> Result<(), ControlFlow> {
    if matches!(lv, Value::Bool(_)) || matches!(rv, Value::Bool(_)) {
        return Err(ControlFlow::Error(format!(
            "operator '{op}' unsupported for {} and {}",
            lv.type_name(),
            rv.type_name()
        )));
    }
    Ok(())
}

/// KI-03: Disallow implicit `Bytes`/`Bits`/`Range`/`Struct` arithmetic without explicit `int(...)`.
#[inline]
pub(super) fn reject_non_numeric_arith(op: &str, lv: &Value, rv: &Value) -> Result<(), ControlFlow> {
    reject_bool_arith(op, lv, rv)?;
    let bad = |v: &Value| {
        matches!(
            v,
            Value::Bytes(_) | Value::Bits { .. } | Value::Range { .. } | Value::Struct { .. }
        )
    };
    if bad(lv) || bad(rv) {
        return Err(ControlFlow::Error(format!(
            "operator '{op}' unsupported for {} and {} (convert explicitly with int(x) if numeric arithmetic is intended)",
            lv.type_name(),
            rv.type_name()
        )));
    }
    Ok(())
}

#[inline(never)]
pub(crate) fn eval_bin_add(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_non_numeric_arith("+", lv, rv)?;
    if crypto::is_ec_point(lv) && crypto::is_ec_point(rv) {
        return crypto::ec_add(lv, rv).map_err(ControlFlow::Error);
    }
    if let (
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
    ) = (lv, rv)
    {
        if r1 != r2 || c1 != c2 {
            return Err(ControlFlow::Error(format!(
                "matrix add shape mismatch: {r1}x{c1} + {r2}x{c2}"
            )));
        }
        let mut data = Vec::with_capacity(d1.len());
        for (x, y) in d1.iter().zip(d2.iter()) {
            data.push(eval_bin_add(x, y)?);
        }
        return Ok(Value::Matrix {
            field: f1.clone().or_else(|| f2.clone()),
            rows: *r1,
            cols: *c1,
            data,
        });
    }
    if matches!(lv, Value::GfElem { .. }) || matches!(rv, Value::GfElem { .. }) {
        let (a, b, deg, poly) = coerce_gf_pair(lv, rv)?;
        return Ok(Value::GfElem {
            val: (a ^ b) & math::gf_mask(deg),
            deg,
            poly,
        });
    }
    if matches!(lv, Value::ModInt { .. }) || matches!(rv, Value::ModInt { .. }) {
        let (a, b, m) = coerce_mod_pair(lv, rv)?;
        return Ok(Value::ModInt {
            val: math::mod_norm(&(a + b), &m),
            modulus: m,
        });
    }
    match (lv, rv) {
        (Value::Int(a), Value::Int(b)) => match a.checked_add(*b) {
            Some(s) => Ok(Value::Int(s)),
            None => Ok(bigint_to_value(BigInt::from(*a) + BigInt::from(*b))),
        },
        (Value::Byte(a), Value::Byte(b)) => Ok(Value::Int((*a as i128) + (*b as i128))),
        (Value::Byte(a), Value::Int(b)) => match (*a as i128).checked_add(*b) {
            Some(s) => Ok(Value::Int(s)),
            None => Ok(bigint_to_value(BigInt::from(*a) + BigInt::from(*b))),
        },
        (Value::Int(a), Value::Byte(b)) => match a.checked_add(*b as i128) {
            Some(s) => Ok(Value::Int(s)),
            None => Ok(bigint_to_value(BigInt::from(*a) + BigInt::from(*b))),
        },
        (Value::Float(_), _) | (_, Value::Float(_)) => Ok(Value::Float(
            value_to_f64(lv).map_err(ControlFlow::Error)?
                + value_to_f64(rv).map_err(ControlFlow::Error)?,
        )),
        (Value::Str(a), Value::Str(b)) => Ok(Value::Str(format!("{a}{b}"))),
        (Value::List(a), Value::List(b)) => {
            let mut out = a.clone();
            out.extend_from_slice(b);
            Ok(Value::List(out))
        }
        _ => Ok(bigint_to_value(
            value_to_bigint(lv).map_err(ControlFlow::Error)?
                + value_to_bigint(rv).map_err(ControlFlow::Error)?,
        )),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_sub(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_non_numeric_arith("-", lv, rv)?;
    if let (Value::Set(a), Value::Set(b)) = (lv, rv) {
        return Ok(Value::Set(set_diff_values(a, b)));
    }
    if crypto::is_ec_point(lv) && crypto::is_ec_point(rv) {
        let neg = crypto::ec_neg(rv).map_err(ControlFlow::Error)?;
        return crypto::ec_add(lv, &neg).map_err(ControlFlow::Error);
    }
    if let (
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
    ) = (lv, rv)
    {
        if r1 != r2 || c1 != c2 {
            return Err(ControlFlow::Error(format!(
                "matrix sub shape mismatch: {r1}x{c1} - {r2}x{c2}"
            )));
        }
        let mut data = Vec::with_capacity(d1.len());
        for (x, y) in d1.iter().zip(d2.iter()) {
            data.push(eval_bin_sub(x, y)?);
        }
        return Ok(Value::Matrix {
            field: f1.clone().or_else(|| f2.clone()),
            rows: *r1,
            cols: *c1,
            data,
        });
    }
    if matches!(lv, Value::GfElem { .. }) || matches!(rv, Value::GfElem { .. }) {
        let (a, b, deg, poly) = coerce_gf_pair(lv, rv)?;
        return Ok(Value::GfElem {
            val: (a ^ b) & math::gf_mask(deg),
            deg,
            poly,
        });
    }
    if matches!(lv, Value::ModInt { .. }) || matches!(rv, Value::ModInt { .. }) {
        let (a, b, m) = coerce_mod_pair(lv, rv)?;
        return Ok(Value::ModInt {
            val: math::mod_norm(&(a - b), &m),
            modulus: m,
        });
    }
    match (lv, rv) {
        (Value::Int(a), Value::Int(b)) => match a.checked_sub(*b) {
            Some(s) => Ok(Value::Int(s)),
            None => Ok(bigint_to_value(BigInt::from(*a) - BigInt::from(*b))),
        },
        (Value::Byte(a), Value::Byte(b)) => Ok(Value::Int((*a as i128) - (*b as i128))),
        (Value::Byte(a), Value::Int(b)) => match (*a as i128).checked_sub(*b) {
            Some(s) => Ok(Value::Int(s)),
            None => Ok(bigint_to_value(BigInt::from(*a) - BigInt::from(*b))),
        },
        (Value::Int(a), Value::Byte(b)) => match a.checked_sub(*b as i128) {
            Some(s) => Ok(Value::Int(s)),
            None => Ok(bigint_to_value(BigInt::from(*a) - BigInt::from(*b))),
        },
        (Value::Float(_), _) | (_, Value::Float(_)) => Ok(Value::Float(
            value_to_f64(lv).map_err(ControlFlow::Error)?
                - value_to_f64(rv).map_err(ControlFlow::Error)?,
        )),
        _ => Ok(bigint_to_value(
            value_to_bigint(lv).map_err(ControlFlow::Error)?
                - value_to_bigint(rv).map_err(ControlFlow::Error)?,
        )),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_mul(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    let is_mat_vec_mul = matches!(
        (lv, rv),
        (Value::Matrix { .. }, Value::Bytes(_) | Value::Bits { .. })
            | (Value::Bytes(_) | Value::Bits { .. }, Value::Matrix { .. })
    );
    if !is_mat_vec_mul {
        reject_non_numeric_arith("*", lv, rv)?;
    }
    if crypto::is_ec_point(lv) && crypto::is_ec_point(rv) {
        return crypto::ec_add(lv, rv).map_err(ControlFlow::Error);
    }
    if crypto::is_ec_point(lv) {
        let s = value_to_bigint(rv).map_err(ControlFlow::Error)?;
        return crypto::ec_scalar_mul(lv, &s).map_err(ControlFlow::Error);
    }
    if crypto::is_ec_point(rv) {
        let s = value_to_bigint(lv).map_err(ControlFlow::Error)?;
        return crypto::ec_scalar_mul(rv, &s).map_err(ControlFlow::Error);
    }
    // Matrix * Matrix
    if let (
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
    ) = (lv, rv)
    {
        if *c1 != *r2 {
            return Err(ControlFlow::Error(format!(
                "matrix mul shape mismatch: {r1}x{c1} * {r2}x{c2}"
            )));
        }
        const MAX_MATRIX_CELLS: usize = 16_777_216;
        let out_cells = r1
            .checked_mul(*c2)
            .ok_or_else(|| ControlFlow::Error(format!("matrix mul dimensions overflow: {r1}x{c2}")))?;
        if out_cells > MAX_MATRIX_CELLS {
            return Err(ControlFlow::Error(format!(
                "matrix mul result {r1}x{c2} ({out_cells} cells) exceeds limit ({MAX_MATRIX_CELLS})"
            )));
        }
        let res_field = f1.clone().or_else(|| f2.clone());
        let mut out = Vec::with_capacity(out_cells);
        for r in 0..*r1 {
            for c in 0..*c2 {
                if *c1 == 0 {
                    out.push(zero_for_field(&res_field, d1.first()));
                } else {
                    let mut acc = eval_bin_mul(&d1[r * *c1], &d2[c])?;
                    for k in 1..*c1 {
                        let prod = eval_bin_mul(&d1[r * *c1 + k], &d2[k * *c2 + c])?;
                        acc = eval_bin_add(&acc, &prod)?;
                    }
                    out.push(acc);
                }
            }
        }
        return Ok(Value::Matrix {
            field: res_field,
            rows: *r1,
            cols: *c2,
            data: out,
        });
    }
    // Matrix * Vector (List, Bytes, or Bits)
    if let Value::Matrix {
        field,
        rows,
        cols,
        data,
    } = lv
    {
        if let Value::List(_) | Value::Bytes(_) | Value::Bits { .. } = rv {
            let raw_vec: Vec<Value> = match rv {
                Value::List(xs) => xs.clone(),
                Value::Bytes(bs) | Value::Bits { bytes: bs, .. } => {
                    bs.iter().map(|b| Value::Byte(*b)).collect()
                }
                _ => unreachable!(),
            };
            if raw_vec.len() != *cols {
                return Err(ControlFlow::Error(format!(
                    "matrix-vector mul shape mismatch: {rows}x{cols} * vec({})",
                    raw_vec.len()
                )));
            }
            let coerced_vec: Vec<Value> = match field {
                Some(fd)
                    if math::extract_gf_desc(fd).is_some()
                        || math::extract_mod_ring_desc(fd).is_some() =>
                {
                    raw_vec
                        .iter()
                        .map(|v| math::coerce_into_field_desc(fd, v))
                        .collect::<Result<Vec<_>, _>>()
                        .map_err(ControlFlow::Error)?
                }
                _ => raw_vec,
            };
            let mut out = Vec::with_capacity(*rows);
            for r in 0..*rows {
                if *cols == 0 {
                    out.push(zero_for_field(field, data.first()));
                } else {
                    let mut acc = eval_bin_mul(&data[r * *cols], &coerced_vec[0])?;
                    for c in 1..*cols {
                        let prod = eval_bin_mul(&data[r * *cols + c], &coerced_vec[c])?;
                        acc = eval_bin_add(&acc, &prod)?;
                    }
                    out.push(acc);
                }
            }
            return Ok(Value::List(out));
        }
        // Matrix * scalar
        let mut out = Vec::with_capacity(data.len());
        for cell in data {
            out.push(eval_bin_mul(cell, rv)?);
        }
        return Ok(Value::Matrix {
            field: field.clone(),
            rows: *rows,
            cols: *cols,
            data: out,
        });
    }
    // scalar * Matrix
    if let Value::Matrix {
        field,
        rows,
        cols,
        data,
    } = rv
    {
        if matches!(lv, Value::Bytes(_) | Value::Bits { .. }) {
            return Err(ControlFlow::Error(format!(
                "operator '*' unsupported for {} and Matrix",
                lv.type_name()
            )));
        }
        let mut out = Vec::with_capacity(data.len());
        for cell in data {
            out.push(eval_bin_mul(lv, cell)?);
        }
        return Ok(Value::Matrix {
            field: field.clone(),
            rows: *rows,
            cols: *cols,
            data: out,
        });
    }
    if matches!(lv, Value::GfElem { .. }) || matches!(rv, Value::GfElem { .. }) {
        let (a, b, deg, poly) = coerce_gf_pair(lv, rv)?;
        return Ok(Value::GfElem {
            val: math::gf_mul_poly(a, b, deg, poly),
            deg,
            poly,
        });
    }
    if matches!(lv, Value::ModInt { .. }) || matches!(rv, Value::ModInt { .. }) {
        let (a, b, m) = coerce_mod_pair(lv, rv)?;
        return Ok(Value::ModInt {
            val: math::mod_norm(&(a * b), &m),
            modulus: m,
        });
    }
    match (lv, rv) {
        (Value::Int(a), Value::Int(b)) => match a.checked_mul(*b) {
            Some(p) => Ok(Value::Int(p)),
            None => Ok(bigint_to_value(BigInt::from(*a) * BigInt::from(*b))),
        },
        (Value::Byte(a), Value::Byte(b)) => Ok(Value::Int((*a as i128) * (*b as i128))),
        (Value::Byte(a), Value::Int(b)) => match (*a as i128).checked_mul(*b) {
            Some(p) => Ok(Value::Int(p)),
            None => Ok(bigint_to_value(BigInt::from(*a) * BigInt::from(*b))),
        },
        (Value::Int(a), Value::Byte(b)) => match a.checked_mul(*b as i128) {
            Some(p) => Ok(Value::Int(p)),
            None => Ok(bigint_to_value(BigInt::from(*a) * BigInt::from(*b))),
        },
        (Value::Float(_), _) | (_, Value::Float(_)) => Ok(Value::Float(
            value_to_f64(lv).map_err(ControlFlow::Error)?
                * value_to_f64(rv).map_err(ControlFlow::Error)?,
        )),
        _ => Ok(bigint_to_value(
            value_to_bigint(lv).map_err(ControlFlow::Error)?
                * value_to_bigint(rv).map_err(ControlFlow::Error)?,
        )),
    }
}
