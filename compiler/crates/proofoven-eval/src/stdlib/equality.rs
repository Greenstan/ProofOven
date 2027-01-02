use super::keys_sets::{strict_value_key_string, value_key_string};
use super::{crypto, math};
use crate::value::Value;
use num_bigint::{BigInt, Sign};
use std::collections::BTreeSet;

/// Structural value equality used by containers, hashing, and internal checks.
///
/// Runtime `==`/`!=` expressions use [`try_values_equal`] so cross-family comparisons raise an
/// error instead of silently returning `false` (CHK-07).
pub fn values_equal(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Unit, Value::Unit) => true,
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Byte(x), Value::Byte(y)) => x == y,
        (Value::Byte(x), Value::Int(y)) | (Value::Int(y), Value::Byte(x)) => (*x as i128) == *y,
        (Value::Byte(x), Value::BigInt(y)) | (Value::BigInt(y), Value::Byte(x)) => {
            &BigInt::from(*x) == y
        }
        (Value::Byte(x), Value::Float(y)) | (Value::Float(y), Value::Byte(x)) => (*x as f64) == *y,
        (Value::Int(x), Value::Int(y)) => x == y,
        (Value::BigInt(x), Value::BigInt(y)) => x == y,
        (Value::Int(x), Value::BigInt(y)) => &BigInt::from(*x) == y,
        (Value::BigInt(x), Value::Int(y)) => x == &BigInt::from(*y),
        (Value::Float(x), Value::Float(y)) => x == y,
        (Value::Int(x), Value::Float(y)) => (*x as f64) == *y,
        (Value::Float(x), Value::Int(y)) => *x == (*y as f64),
        (
            Value::GfElem {
                val: v1,
                deg: d1,
                poly: p1,
            },
            Value::GfElem {
                val: v2,
                deg: d2,
                poly: p2,
            },
        ) => v1 == v2 && d1 == d2 && p1 == p2,
        (Value::GfElem { val, .. }, Value::Int(n))
        | (Value::Int(n), Value::GfElem { val, .. }) => (*val as i128) == *n,
        (Value::GfElem { val, .. }, Value::BigInt(bi))
        | (Value::BigInt(bi), Value::GfElem { val, .. }) => &BigInt::from(*val) == bi,
        (Value::GfElem { val, .. }, Value::Byte(bv))
        | (Value::Byte(bv), Value::GfElem { val, .. }) => *val == (*bv as u64),
        (
            Value::ModInt {
                val: v1,
                modulus: m1,
            },
            Value::ModInt {
                val: v2,
                modulus: m2,
            },
        ) => m1 == m2 && v1 == v2,
        (Value::ModInt { val, modulus }, Value::Int(k))
        | (Value::Int(k), Value::ModInt { val, modulus }) => {
            val == &math::mod_norm(&BigInt::from(*k), modulus)
        }
        (Value::ModInt { val, modulus }, Value::BigInt(k))
        | (Value::BigInt(k), Value::ModInt { val, modulus }) => {
            val == &math::mod_norm(k, modulus)
        }
        (Value::ModInt { val, modulus }, Value::Byte(bv))
        | (Value::Byte(bv), Value::ModInt { val, modulus }) => {
            val == &math::mod_norm(&BigInt::from(*bv), modulus)
        }
        (Value::Str(x), Value::Str(y)) => x == y,
        (Value::Bytes(x), Value::Bytes(y)) => x == y,
        (Value::Bits { width: w1, bytes: b1 }, Value::Bits { width: w2, bytes: b2 }) => {
            w1 == w2 && b1 == b2
        }
        (Value::Bits { width, bytes }, Value::Bytes(bs))
        | (Value::Bytes(bs), Value::Bits { width, bytes }) => {
            *width == bs.len().saturating_mul(8) && bytes == bs
        }
        (Value::Struct { name: n1, fields: f1 }, Value::Struct { name: n2, fields: f2 }) => {
            n1 == n2
                && f1.len() == f2.len()
                && f1
                    .iter()
                    .all(|(k, v)| f2.get(k).is_some_and(|w| values_equal(v, w)))
        }
        (
            Value::Range {
                start: s1,
                end: e1,
                inclusive: i1,
                step: st1,
            },
            Value::Range {
                start: s2,
                end: e2,
                inclusive: i2,
                step: st2,
            },
        ) => s1 == s2 && e1 == e2 && i1 == i2 && st1 == st2,
        // Allow comparing byte lists (like AES state_to_bytes output) directly against Bytes (like Hex(...))
        (Value::Bytes(bs), Value::List(xs)) | (Value::List(xs), Value::Bytes(bs)) => {
            if bs.len() != xs.len() {
                return false;
            }
            bs.iter()
                .zip(xs.iter())
                .all(|(b, x)| values_equal(&Value::Byte(*b), x))
        }
        (
            Value::Matrix {
                rows: r1,
                cols: c1,
                data: d1,
                ..
            },
            Value::Matrix {
                rows: r2,
                cols: c2,
                data: d2,
                ..
            },
        ) => {
            r1 == r2
                && c1 == c2
                && d1.len() == d2.len()
                && d1.iter().zip(d2.iter()).all(|(u, v)| values_equal(u, v))
        }
        (Value::Lattice(a), Value::Lattice(b)) => {
            a.dim == b.dim
                && a.rank == b.rank
                && proofoven_lattice::lattices_equal(&a.rows(), &b.rows())
        }
        (
            Value::Matrix {
                rows, cols, data, ..
            },
            Value::List(lrows),
        )
        | (
            Value::List(lrows),
            Value::Matrix {
                rows, cols, data, ..
            },
        ) => {
            if lrows.len() != *rows {
                return false;
            }
            for r in 0..*rows {
                let Value::List(row) = &lrows[r] else {
                    return false;
                };
                if row.len() != *cols {
                    return false;
                }
                for c in 0..*cols {
                    if !values_equal(&data[r * cols + c], &row[c]) {
                        return false;
                    }
                }
            }
            true
        }
        (Value::List(x), Value::List(y)) | (Value::Tuple(x), Value::Tuple(y)) => {
            x.len() == y.len() && x.iter().zip(y.iter()).all(|(u, v)| values_equal(u, v))
        }
        (Value::Set(x), Value::Set(y)) => {
            let x_keys: BTreeSet<String> = x.iter().map(value_key_string).collect();
            let y_keys: BTreeSet<String> = y.iter().map(value_key_string).collect();
            x_keys == y_keys
        }
        (Value::Map(x), Value::Map(y)) => {
            if crypto::is_ec_point(a) && crypto::is_ec_point(b) {
                return crypto::ec_points_equal(a, b);
            }
            if x.len() != y.len() {
                return false;
            }
            x.iter()
                .all(|(k, v)| y.get(k).is_some_and(|w| values_equal(v, w)))
        }
        (Value::BuiltinFn(x), Value::BuiltinFn(y)) => x == y,
        (
            Value::Inverse {
                target: t1,
                wrt: w1,
                remap: r1,
                display: d1,
            },
            Value::Inverse {
                target: t2,
                wrt: w2,
                remap: r2,
                display: d2,
            },
        ) => t1 == t2 && w1 == w2 && r1 == r2 && d1 == d2,
        (Value::ProtocolRef(x), Value::ProtocolRef(y)) => x == y,
        (Value::PartyViewVal(x), Value::PartyViewVal(y)) => x == y,
        _ => false,
    }
}

/// Human-readable error for a cross-family equality/ordering comparison (CHK-07).
pub fn incomparable_values_error(a: &Value, b: &Value) -> String {
    fn is_dist(v: &Value) -> bool {
        matches!(v, Value::Map(m) if matches!(
            m.get("__type").and_then(|t| t.as_str().ok()),
            Some("Dist") | Some("Domain")
        ))
    }
    if is_dist(a) != is_dist(b) {
        return format!(
            "cannot compare a distribution with a {} value: sample it first, e.g. `(<-$ uniform(0..2)) == 0` or `x <-$ D; x == 0`",
            if is_dist(a) { b.type_name() } else { a.type_name() }
        );
    }
    format!(
        "cannot compare {} and {} (incomparable types; convert explicitly with int()/bits(), e.g. int(x) or bits(x, n))",
        a.type_name(),
        b.type_name()
    )
}

/// Fallible value equality for runtime `==` / `!=` expressions (CHK-07).
///
/// Comparable families behave exactly like [`values_equal`]; cross-family values that previously
/// fell through `_ => false` now return a clear error instead of silently reporting unequal.
/// Containers (`Set`, `Map`, and `in`) intentionally keep structural inequality via
/// [`values_equal`] / [`value_key_string`].
pub fn try_values_equal(a: &Value, b: &Value) -> Result<bool, String> {
    match (a, b) {
        (Value::Unit, Value::Unit) => Ok(true),
        (Value::Bool(x), Value::Bool(y)) => Ok(x == y),
        (Value::Byte(x), Value::Byte(y)) => Ok(x == y),
        (Value::Byte(x), Value::Int(y)) | (Value::Int(y), Value::Byte(x)) => {
            Ok((*x as i128) == *y)
        }
        (Value::Byte(x), Value::BigInt(y)) | (Value::BigInt(y), Value::Byte(x)) => {
            Ok(&BigInt::from(*x) == y)
        }
        (Value::Byte(x), Value::Float(y)) | (Value::Float(y), Value::Byte(x)) => {
            Ok((*x as f64) == *y)
        }
        (Value::Int(x), Value::Int(y)) => Ok(x == y),
        (Value::BigInt(x), Value::BigInt(y)) => Ok(x == y),
        (Value::Int(x), Value::BigInt(y)) => Ok(&BigInt::from(*x) == y),
        (Value::BigInt(x), Value::Int(y)) => Ok(x == &BigInt::from(*y)),
        (Value::Float(x), Value::Float(y)) => Ok(x == y),
        (Value::Int(x), Value::Float(y)) => Ok((*x as f64) == *y),
        (Value::Float(x), Value::Int(y)) => Ok(*x == (*y as f64)),
        (
            Value::GfElem {
                val: v1,
                deg: d1,
                poly: p1,
            },
            Value::GfElem {
                val: v2,
                deg: d2,
                poly: p2,
            },
        ) => Ok(v1 == v2 && d1 == d2 && p1 == p2),
        (Value::GfElem { val, .. }, Value::Int(n))
        | (Value::Int(n), Value::GfElem { val, .. }) => Ok((*val as i128) == *n),
        (Value::GfElem { val, .. }, Value::BigInt(bi))
        | (Value::BigInt(bi), Value::GfElem { val, .. }) => Ok(&BigInt::from(*val) == bi),
        (Value::GfElem { val, .. }, Value::Byte(bv))
        | (Value::Byte(bv), Value::GfElem { val, .. }) => Ok(*val == (*bv as u64)),
        (
            Value::ModInt {
                val: v1,
                modulus: m1,
            },
            Value::ModInt {
                val: v2,
                modulus: m2,
            },
        ) => Ok(m1 == m2 && v1 == v2),
        (Value::ModInt { val, modulus }, Value::Int(k))
        | (Value::Int(k), Value::ModInt { val, modulus }) => {
            Ok(val == &math::mod_norm(&BigInt::from(*k), modulus))
        }
        (Value::ModInt { val, modulus }, Value::BigInt(k))
        | (Value::BigInt(k), Value::ModInt { val, modulus }) => {
            Ok(val == &math::mod_norm(k, modulus))
        }
        (Value::ModInt { val, modulus }, Value::Byte(bv))
        | (Value::Byte(bv), Value::ModInt { val, modulus }) => {
            Ok(val == &math::mod_norm(&BigInt::from(*bv), modulus))
        }
        (Value::Str(x), Value::Str(y)) => Ok(x == y),
        (Value::Bytes(x), Value::Bytes(y)) => Ok(x == y),
        (Value::Bits { width: w1, bytes: b1 }, Value::Bits { width: w2, bytes: b2 }) => {
            Ok(w1 == w2 && b1 == b2)
        }
        (Value::Bits { width, bytes }, Value::Bytes(bs))
        | (Value::Bytes(bs), Value::Bits { width, bytes }) => {
            Ok(*width == bs.len().saturating_mul(8) && bytes == bs)
        }
        (Value::Struct { name: n1, fields: f1 }, Value::Struct { name: n2, fields: f2 }) => {
            if n1 != n2 || f1.len() != f2.len() {
                return Ok(false);
            }
            for (k, v) in f1 {
                let Some(w) = f2.get(k) else {
                    return Ok(false);
                };
                if !try_values_equal(v, w)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (
            Value::Range {
                start: s1,
                end: e1,
                inclusive: i1,
                step: st1,
            },
            Value::Range {
                start: s2,
                end: e2,
                inclusive: i2,
                step: st2,
            },
        ) => Ok(s1 == s2 && e1 == e2 && i1 == i2 && st1 == st2),
        (Value::Unit, other) | (other, Value::Unit)
            if !matches!(other, Value::Map(m) if matches!(
                m.get("__type").and_then(|t| t.as_str().ok()),
                Some("Dist") | Some("Domain")
            )) =>
        {
            Ok(false)
        }
        (Value::Bytes(bs), Value::List(xs)) | (Value::List(xs), Value::Bytes(bs)) => {
            if bs.len() != xs.len() {
                return Ok(false);
            }
            for (b, x) in bs.iter().zip(xs.iter()) {
                if !try_values_equal(&Value::Byte(*b), x)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (
            Value::Matrix {
                rows: r1,
                cols: c1,
                data: d1,
                ..
            },
            Value::Matrix {
                rows: r2,
                cols: c2,
                data: d2,
                ..
            },
        ) => {
            if r1 != r2 || c1 != c2 || d1.len() != d2.len() {
                return Ok(false);
            }
            for (u, v) in d1.iter().zip(d2.iter()) {
                if !try_values_equal(u, v)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Value::Lattice(a), Value::Lattice(b)) => Ok(a.dim == b.dim
            && a.rank == b.rank
            && proofoven_lattice::lattices_equal(&a.rows(), &b.rows())),
        (
            Value::Matrix {
                rows, cols, data, ..
            },
            Value::List(lrows),
        )
        | (
            Value::List(lrows),
            Value::Matrix {
                rows, cols, data, ..
            },
        ) => {
            if lrows.len() != *rows {
                return Ok(false);
            }
            for r in 0..*rows {
                let Value::List(row) = &lrows[r] else {
                    return Ok(false);
                };
                if row.len() != *cols {
                    return Ok(false);
                }
                for c in 0..*cols {
                    if !try_values_equal(&data[r * cols + c], &row[c])? {
                        return Ok(false);
                    }
                }
            }
            Ok(true)
        }
        (Value::List(x), Value::List(y)) | (Value::Tuple(x), Value::Tuple(y)) => {
            if x.len() != y.len() {
                return Ok(false);
            }
            for (u, v) in x.iter().zip(y.iter()) {
                if !try_values_equal(u, v)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        // Containers keep structural inequality across families (documented CHK-07 behavior).
        (Value::Set(_), Value::Set(_)) | (Value::Map(_), Value::Map(_)) => Ok(values_equal(a, b)),
        (Value::BuiltinFn(x), Value::BuiltinFn(y)) => Ok(x == y),
        (
            Value::Inverse {
                target: t1,
                wrt: w1,
                remap: r1,
                display: d1,
            },
            Value::Inverse {
                target: t2,
                wrt: w2,
                remap: r2,
                display: d2,
            },
        ) => Ok(t1 == t2 && w1 == w2 && r1 == r2 && d1 == d2),
        (Value::ProtocolRef(x), Value::ProtocolRef(y)) => Ok(x == y),
        (Value::PartyViewVal(x), Value::PartyViewVal(y)) => Ok(x == y),
        _ => Err(incomparable_values_error(a, b)),
    }
}

/// Equality with a comparison literal on one side (CHK-07): a `Bits(n)` runtime value (`Bytes`)
/// may be compared against an integer literal by interpreting the bytes as an unsigned
/// big-endian integer, matching `int(b)` and how hex literals print.
pub fn values_equal_with_literal(a: &Value, b: &Value) -> Result<bool, String> {
    match (a, b) {
        (Value::Bytes(bs), Value::Int(n)) | (Value::Int(n), Value::Bytes(bs)) => {
            Ok(BigInt::from_bytes_be(Sign::Plus, bs) == BigInt::from(*n))
        }
        (Value::Bytes(bs), Value::BigInt(n)) | (Value::BigInt(n), Value::Bytes(bs)) => {
            Ok(&BigInt::from_bytes_be(Sign::Plus, bs) == n)
        }
        (Value::Bits { bytes, .. }, Value::Int(n))
        | (Value::Int(n), Value::Bits { bytes, .. }) => {
            Ok(BigInt::from_bytes_be(Sign::Plus, bytes) == BigInt::from(*n))
        }
        (Value::Bits { bytes, .. }, Value::BigInt(n))
        | (Value::BigInt(n), Value::Bits { bytes, .. }) => {
            Ok(&BigInt::from_bytes_be(Sign::Plus, bytes) == n)
        }
        _ => try_values_equal(a, b),
    }
}

/// J.7-7 strict type-and-value equality:
/// - `Int(n) == BigInt(n)` is true (same mathematical integer domain)
/// - Cross-type comparisons (`Bytes` vs `Int`, `Bytes` vs `List`, `Bool` vs `Int`,
///   `GfElem` vs `Int`, `ModInt` vs `Int`, `Byte` vs `Int`, `Float` vs `Int`) are strictly false.
pub fn values_strict_equal(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Unit, Value::Unit) => true,
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Byte(x), Value::Byte(y)) => x == y,
        (Value::Int(x), Value::Int(y)) => x == y,
        (Value::BigInt(x), Value::BigInt(y)) => x == y,
        (Value::Int(x), Value::BigInt(y)) => &BigInt::from(*x) == y,
        (Value::BigInt(x), Value::Int(y)) => x == &BigInt::from(*y),
        (Value::Float(x), Value::Float(y)) => x == y,
        (Value::Str(x), Value::Str(y)) => x == y,
        (Value::Bytes(x), Value::Bytes(y)) => x == y,
        (Value::Bits { width: w1, bytes: b1 }, Value::Bits { width: w2, bytes: b2 }) => {
            w1 == w2 && b1 == b2
        }
        (Value::Struct { name: n1, fields: f1 }, Value::Struct { name: n2, fields: f2 }) => {
            n1 == n2
                && f1.len() == f2.len()
                && f1
                    .iter()
                    .all(|(k, v)| f2.get(k).is_some_and(|w| values_strict_equal(v, w)))
        }
        (
            Value::Range {
                start: s1,
                end: e1,
                inclusive: i1,
                step: st1,
            },
            Value::Range {
                start: s2,
                end: e2,
                inclusive: i2,
                step: st2,
            },
        ) => s1 == s2 && e1 == e2 && i1 == i2 && st1 == st2,
        (
            Value::GfElem {
                val: v1,
                deg: d1,
                poly: p1,
            },
            Value::GfElem {
                val: v2,
                deg: d2,
                poly: p2,
            },
        ) => v1 == v2 && d1 == d2 && p1 == p2,
        (
            Value::ModInt {
                val: v1,
                modulus: m1,
            },
            Value::ModInt {
                val: v2,
                modulus: m2,
            },
        ) => m1 == m2 && v1 == v2,
        (
            Value::Matrix {
                rows: r1,
                cols: c1,
                data: d1,
                ..
            },
            Value::Matrix {
                rows: r2,
                cols: c2,
                data: d2,
                ..
            },
        ) => {
            r1 == r2
                && c1 == c2
                && d1.len() == d2.len()
                && d1
                    .iter()
                    .zip(d2.iter())
                    .all(|(u, v)| values_strict_equal(u, v))
        }
        (Value::Lattice(a), Value::Lattice(b)) => {
            a.dim == b.dim
                && a.rank == b.rank
                && proofoven_lattice::lattices_equal(&a.rows(), &b.rows())
        }
        (Value::List(x), Value::List(y)) => {
            x.len() == y.len()
                && x.iter()
                    .zip(y.iter())
                    .all(|(u, v)| values_strict_equal(u, v))
        }
        (Value::Tuple(x), Value::Tuple(y)) => {
            x.len() == y.len()
                && x.iter()
                    .zip(y.iter())
                    .all(|(u, v)| values_strict_equal(u, v))
        }
        (Value::Set(x), Value::Set(y)) => {
            let x_keys: BTreeSet<String> = x.iter().map(strict_value_key_string).collect();
            let y_keys: BTreeSet<String> = y.iter().map(strict_value_key_string).collect();
            x_keys == y_keys
        }
        (Value::Map(x), Value::Map(y)) => {
            if crypto::is_ec_point(a) && crypto::is_ec_point(b) {
                return crypto::ec_points_equal(a, b);
            }
            if x.len() != y.len() {
                return false;
            }
            x.iter()
                .all(|(k, v)| y.get(k).is_some_and(|w| values_strict_equal(v, w)))
        }
        (Value::BuiltinFn(x), Value::BuiltinFn(y)) => x == y,
        (
            Value::Inverse {
                target: t1,
                wrt: w1,
                remap: r1,
                display: d1,
            },
            Value::Inverse {
                target: t2,
                wrt: w2,
                remap: r2,
                display: d2,
            },
        ) => t1 == t2 && w1 == w2 && r1 == r2 && d1 == d2,
        (Value::ProtocolRef(x), Value::ProtocolRef(y)) => x == y,
        (Value::PartyViewVal(x), Value::PartyViewVal(y)) => x == y,
        _ => false,
    }
}
