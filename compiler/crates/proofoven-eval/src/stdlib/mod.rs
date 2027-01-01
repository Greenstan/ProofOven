pub mod crypto;
pub mod dist;
pub mod frontier;
pub mod lattice;
pub mod legacy;
pub mod math;
pub mod meta;
pub mod pk_sym_extra;
pub mod self_hosted;
pub mod text_bytes;
pub mod trace_primitives;

use crate::eval::EvalSession;
use crate::value::Value;
use num_bigint::{BigInt, Sign};
use num_traits::{Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, HashSet};
use std::sync::OnceLock;

static STDLIB_GLOBALS: OnceLock<BTreeMap<String, Value>> = OnceLock::new();

/// Lazily initialized global stdlib table shared across all `EvalSession` instances.
pub fn stdlib_entries() -> &'static BTreeMap<String, Value> {
    STDLIB_GLOBALS.get_or_init(|| {
        let mut env = BTreeMap::new();
        install_stdlib(&mut env);
        env
    })
}

/// O(log N) zero-allocation lookup into the global lazy stdlib table.
#[inline]
pub fn lookup_stdlib(name: &str) -> Option<&'static Value> {
    stdlib_entries().get(name)
}

/// Default 256-bit prime used for generic `F_p` / Shamir / Poseidon2 when no explicit prime is passed.
/// This is the BN254 scalar field prime (widely used in ZK circuits).
pub fn default_field_prime() -> BigInt {
    static P: std::sync::OnceLock<BigInt> = std::sync::OnceLock::new();
    P.get_or_init(|| {
        parse_raw_bigint(
            "21888242871839275222246405745257275088548364400416034343698204186575808495617",
        )
        .unwrap()
    })
    .clone()
}

pub fn parse_raw_bigint(raw: &str) -> Result<BigInt, String> {
    let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
    if let Some(neg) = cleaned.strip_prefix('-') {
        return Ok(-parse_raw_bigint(neg)?);
    }
    if let Some(hex) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
        BigInt::parse_bytes(hex.as_bytes(), 16)
            .ok_or_else(|| format!("invalid hex integer: {raw}"))
    } else if let Some(bin) = cleaned.strip_prefix("0b").or_else(|| cleaned.strip_prefix("0B")) {
        BigInt::parse_bytes(bin.as_bytes(), 2)
            .ok_or_else(|| format!("invalid binary integer: {raw}"))
    } else if let Some(oct) = cleaned.strip_prefix("0o").or_else(|| cleaned.strip_prefix("0O")) {
        BigInt::parse_bytes(oct.as_bytes(), 8)
            .ok_or_else(|| format!("invalid octal integer: {raw}"))
    } else {
        BigInt::parse_bytes(cleaned.as_bytes(), 10)
            .ok_or_else(|| format!("invalid integer: {raw}"))
    }
}

pub fn value_to_bigint(v: &Value) -> Result<BigInt, String> {
    match v {
        Value::Int(n) => Ok(BigInt::from(*n)),
        Value::Byte(b) => Ok(BigInt::from(*b)),
        Value::BigInt(b) => Ok(b.clone()),
        Value::GfElem { val, .. } => Ok(BigInt::from(*val)),
        Value::ModInt { val, .. } => Ok(val.clone()),
        Value::Bool(b) => Ok(BigInt::from(if *b { 1 } else { 0 })),
        Value::Bytes(bs) => Ok(BigInt::from_bytes_be(Sign::Plus, bs)),
        other => Err(format!("expected integer/bytes, got {}", other.type_name())),
    }
}

pub fn bigint_to_value(b: BigInt) -> Value {
    if let Some(n) = b.to_i128() {
        Value::Int(n)
    } else {
        Value::BigInt(b)
    }
}

pub fn bigint_to_be_bytes_fixed(b: &BigInt, len: usize) -> Vec<u8> {
    let non_neg = if b.is_negative() { -b } else { b.clone() };
    let (_, raw) = non_neg.to_bytes_be();
    if raw.len() >= len {
        raw[raw.len() - len..].to_vec()
    } else {
        let mut out = vec![0u8; len - raw.len()];
        out.extend_from_slice(&raw);
        out
    }
}

pub fn bigint_to_le_bytes_fixed(b: &BigInt, len: usize) -> Vec<u8> {
    let non_neg = if b.is_negative() { -b } else { b.clone() };
    let (_, raw) = non_neg.to_bytes_le();
    if raw.len() >= len {
        raw[..len].to_vec()
    } else {
        let mut out = raw;
        out.resize(len, 0u8);
        out
    }
}

pub fn value_to_f64(v: &Value) -> Result<f64, String> {
    match v {
        Value::Float(x) => Ok(*x),
        Value::Int(n) => Ok(*n as f64),
        Value::Byte(b) => Ok(*b as f64),
        Value::GfElem { val, .. } => Ok(*val as f64),
        Value::ModInt { val, .. } => val
            .to_f64()
            .ok_or_else(|| format!("ModInt {val} cannot convert to Float")),
        Value::BigInt(b) => b
            .to_f64()
            .ok_or_else(|| format!("BigInt {b} cannot convert to Float")),
        other => Err(format!("expected numeric value, got {}", other.type_name())),
    }
}

pub fn value_to_bytes_compact(v: &Value) -> Result<Vec<u8>, String> {
    match v {
        Value::Bytes(bs) => Ok(bs.clone()),
        Value::Byte(b) => Ok(vec![*b]),
        Value::Str(s) => Ok(s.as_bytes().to_vec()),
        Value::GfElem { val, deg, .. } => {
            let len = ((*deg as usize) + 7) / 8;
            Ok(bigint_to_be_bytes_fixed(&BigInt::from(*val), len.max(1)))
        }
        Value::ModInt { val, .. } => {
            if val.is_zero() {
                Ok(vec![0])
            } else {
                let (_, bs) = val.abs().to_bytes_be();
                Ok(bs)
            }
        }
        Value::Matrix { data, .. } => {
            let mut out = Vec::new();
            for x in data {
                out.extend_from_slice(&value_to_bytes_compact(x)?);
            }
            Ok(out)
        }
        Value::Lattice(lat) => {
            let mut out = Vec::new();
            for x in &lat.basis {
                if x.is_zero() {
                    out.push(0);
                } else {
                    let (_, bs) = x.abs().to_bytes_be();
                    out.extend_from_slice(&bs);
                }
            }
            Ok(out)
        }
        Value::Int(n) => {
            if *n == 0 {
                Ok(vec![0])
            } else if *n >= 0 && *n <= 0xff {
                Ok(vec![*n as u8])
            } else {
                let (_, bs) = BigInt::from(*n).to_bytes_be();
                Ok(bs)
            }
        }
        Value::BigInt(b) => {
            if b.is_zero() {
                Ok(vec![0])
            } else {
                let (_, bs) = b.abs().to_bytes_be();
                Ok(bs)
            }
        }
        Value::Bool(b) => Ok(vec![if *b { 1 } else { 0 }]),
        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => {
            let mut out = Vec::new();
            for x in xs {
                out.extend_from_slice(&value_to_bytes_compact(x)?);
            }
            Ok(out)
        }
        Value::Map(m) => {
            if crypto::is_ec_point(v) {
                return crypto::ec_point_to_bytes(v);
            }
            let mut out = Vec::new();
            for (k, val) in m {
                if k.starts_with("__") {
                    continue;
                }
                out.extend_from_slice(k.as_bytes());
                out.push(b':');
                out.extend_from_slice(&value_to_bytes_compact(val)?);
                out.push(b';');
            }
            Ok(out)
        }
        Value::Unit => Ok(Vec::new()),
        other => Ok(other.to_display_string().into_bytes()),
    }
}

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
            let x_keys: HashSet<String> = x.iter().map(value_key_string).collect();
            let y_keys: HashSet<String> = y.iter().map(value_key_string).collect();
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
            let x_keys: HashSet<String> = x.iter().map(strict_value_key_string).collect();
            let y_keys: HashSet<String> = y.iter().map(strict_value_key_string).collect();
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

fn push_len_prefixed(out: &mut String, part: &str) {
    use std::fmt::Write;
    let _ = write!(out, "{}:{part}", part.len());
}

fn format_key_string(v: &Value, strict_byte: bool) -> String {
    match v {
        Value::Unit => "u:".to_string(),
        Value::Bool(b) => format!("b:{b}"),
        Value::Int(n) => format!("i:{n}"),
        Value::Byte(b) => {
            if strict_byte {
                format!("u8:{b}")
            } else {
                format!("i:{b}")
            }
        }
        Value::BigInt(b) => format!("i:{b}"),
        Value::Float(x) => {
            let bits = if *x == 0.0 {
                0.0f64.to_bits()
            } else {
                x.to_bits()
            };
            format!("f:{bits:016x}")
        }
        Value::Str(s) => format!("s:{}:{s}", s.len()),
        Value::Bytes(bs) => format!("x:{}", text_bytes::hex_encode(bs)),
        Value::GfElem { val, deg, poly } => format!("gf:{deg}:{poly}:{val}"),
        Value::ModInt { val, modulus } => format!("zm:{modulus}:{val}"),
        Value::Lattice(lat) => {
            let h = proofoven_lattice::hnf(&lat.rows());
            let mut s = format!("lat:{}:{}:", lat.rank, lat.dim);
            for (r, row) in h.iter().enumerate() {
                if r > 0 {
                    s.push(';');
                }
                for (c, x) in row.iter().enumerate() {
                    if c > 0 {
                        s.push(',');
                    }
                    s.push_str(&x.to_string());
                }
            }
            s
        }
        Value::Matrix {
            rows, cols, data, ..
        } => {
            let mut out = format!("mat:{rows}:{cols}:[");
            for (i, item) in data.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let k = format_key_string(item, strict_byte);
                push_len_prefixed(&mut out, &k);
            }
            out.push(']');
            out
        }
        Value::List(xs) => {
            let mut out = String::from("l:[");
            for (i, item) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let k = format_key_string(item, strict_byte);
                push_len_prefixed(&mut out, &k);
            }
            out.push(']');
            out
        }
        Value::Tuple(xs) => {
            let mut out = String::from("t:(");
            for (i, item) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let k = format_key_string(item, strict_byte);
                push_len_prefixed(&mut out, &k);
            }
            out.push(')');
            out
        }
        Value::Set(xs) => {
            let mut keys: Vec<String> = xs
                .iter()
                .map(|x| format_key_string(x, strict_byte))
                .collect();
            keys.sort();
            keys.dedup();
            let mut out = String::from("{");
            for (i, k) in keys.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_len_prefixed(&mut out, k);
            }
            out.push('}');
            out
        }
        Value::Map(m) => {
            if crypto::is_ec_point(v) {
                if let Ok(bs) = crypto::ec_point_to_bytes(v) {
                    return format!("ec:{}", text_bytes::hex_encode(&bs));
                }
            }
            let mut out = String::from("m:{");
            for (i, (k, val)) in m.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_len_prefixed(&mut out, k);
                out.push('=');
                let vk = format_key_string(val, strict_byte);
                push_len_prefixed(&mut out, &vk);
            }
            out.push('}');
            out
        }
        Value::Closure {
            params,
            body,
            captured,
        } => {
            let mut out = String::from("c:(");
            for (i, p) in params.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_len_prefixed(&mut out, &p.name);
            }
            out.push_str(")|");
            let body_dbg = format!("{body:?}");
            push_len_prefixed(&mut out, &body_dbg);
            out.push_str("|{");
            for (i, (k, val)) in captured.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_len_prefixed(&mut out, k);
                out.push('=');
                let vk = format_key_string(val, strict_byte);
                push_len_prefixed(&mut out, &vk);
            }
            out.push('}');
            out
        }
        Value::BuiltinFn(name) => format!("fn:{}:{name}", name.len()),
        Value::Inverse {
            target,
            wrt,
            remap,
            display,
        } => {
            let tk = format_key_string(target, strict_byte);
            let wk = wrt.clone().unwrap_or_default();
            let rk = remap
                .as_ref()
                .map(|r| r.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(","))
                .unwrap_or_default();
            format!("inv:{}:{tk}:{}:{wk}:{}:{rk}:{}:{display}", tk.len(), wk.len(), rk.len(), display.len())
        }
        Value::ProtocolRef(name) => format!("proto:{}:{name}", name.len()),
        Value::PartyViewVal(pv) => {
            let dbg = format!("{pv:?}");
            format!("pv:{}:{dbg}", dbg.len())
        }
    }
}

fn strict_value_key_string(v: &Value) -> String {
    format_key_string(v, true)
}

pub fn set_dedup(items: Vec<Value>) -> Vec<Value> {
    let mut seen = HashSet::with_capacity(items.len());
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        if seen.insert(value_key_string(&item)) {
            out.push(item);
        }
    }
    out
}

pub fn set_diff_values(a: &[Value], b: &[Value]) -> Vec<Value> {
    let b_keys: HashSet<String> = b.iter().map(value_key_string).collect();
    let mut seen = HashSet::with_capacity(a.len());
    let mut out = Vec::new();
    for x in a {
        let k = value_key_string(x);
        if !b_keys.contains(&k) && seen.insert(k) {
            out.push(x.clone());
        }
    }
    out
}

pub fn set_sym_diff_values(a: &[Value], b: &[Value]) -> Vec<Value> {
    let a_keys: HashSet<String> = a.iter().map(value_key_string).collect();
    let b_keys: HashSet<String> = b.iter().map(value_key_string).collect();
    let mut seen = HashSet::with_capacity(a.len() + b.len());
    let mut out = Vec::new();
    for x in a {
        let k = value_key_string(x);
        if !b_keys.contains(&k) && seen.insert(k) {
            out.push(x.clone());
        }
    }
    for y in b {
        let k = value_key_string(y);
        if !a_keys.contains(&k) && seen.insert(k) {
            out.push(y.clone());
        }
    }
    out
}

pub fn set_is_subset(a: &[Value], b: &[Value]) -> bool {
    if a.is_empty() {
        return true;
    }
    let b_keys: HashSet<String> = b.iter().map(value_key_string).collect();
    a.iter().all(|x| b_keys.contains(&value_key_string(x)))
}

pub fn set_is_proper_subset(a: &[Value], b: &[Value]) -> bool {
    let a_keys: HashSet<String> = a.iter().map(value_key_string).collect();
    let b_keys: HashSet<String> = b.iter().map(value_key_string).collect();
    a_keys.len() < b_keys.len() && a_keys.iter().all(|k| b_keys.contains(k))
}

pub fn value_key_string(v: &Value) -> String {
    format_key_string(v, false)
}

pub fn make_assumption_descriptor(name: &str) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("Assumption".to_string()));
    m.insert("name".to_string(), Value::Str(name.to_string()));
    Value::Map(m)
}

pub fn make_builtin_fn(name: &str) -> Value {
    Value::BuiltinFn(name.to_string())
}

/// Wrap a namespace value so every builtin member dispatches through a deprecated
/// alias path (STD-30 one-release warnings). Data fields are preserved.
fn alias_namespace_value(alias_prefix: &str, mut value: Value) -> Value {
    if let Value::Map(m) = &mut value {
        for (k, v) in m.iter_mut() {
            if k == "__call" {
                if let Value::Str(target) = v {
                    *target = alias_prefix.to_string();
                }
                continue;
            }
            if k.starts_with("__") {
                continue;
            }
            if let Value::BuiltinFn(name) = v {
                *name = format!("{alias_prefix}.{k}");
            }
        }
    }
    value
}

pub fn make_namespace(tag: &str, entries: Vec<(&str, Value)>) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("Namespace".to_string()));
    m.insert("__name".to_string(), Value::Str(tag.to_string()));
    for (k, v) in entries {
        m.insert(k.to_string(), v);
    }
    Value::Map(m)
}

/// Install all built-in stdlib globals and namespaces into a fresh `EvalSession`.
pub fn install_stdlib(env: &mut BTreeMap<String, Value>) {
    // Formal GF(2)[X] polynomial indeterminate default (X = 2 => X^8+X^4+X^3+X+1 == 0x11b)
    env.insert("X".to_string(), Value::Int(2));
    // Standard absent/empty sentinel value (`None == ()`)
    env.insert("None".to_string(), Value::Unit);

    // Codec namespaces (callable directly AND have `.encode`/`.decode`/`.lossy`)
    env.insert("Alpha26".to_string(), text_bytes::alpha26_namespace());
    env.insert("Hex".to_string(), text_bytes::hex_namespace());
    env.insert("Utf8".to_string(), text_bytes::utf8_namespace());

    // Text/byte functions
    for name in [
        "to_bytes_be",
        "to_bytes_le",
        "from_bytes_be",
        "from_bytes_le",
        "to_bits",
        "from_bits",
        "chunks",
        "reshape",
        "flatten",
        "rotl",
        "rotr",
        "pad_pkcs7",
        "unpad_pkcs7",
        "pad_10star",
        "transcript_encode",
        "xor_bytes",
        "__bit_slice",
        "reversed",
    ] {
        env.insert(name.to_string(), make_builtin_fn(name));
    }

    // Math, linalg, poly functions
    for name in [
        "crt",
        "egcd",
        "mod_inv",
        "mod_pow",
        "is_prime",
        "gcd",
        "lcm",
        "totient",
        "is_primitive_root",
        "find_generator",
        "sum",
        "prod",
        "zip",
        "len",
        "map",
        "map2d",
        "map_deep",
        "filter",
        "fold",
        "range",
        "abs",
        "min",
        "max",
        "GF",
        "Z",
        "Matrix",
        "gf_mul",
        "transpose",
        "mat_mul",
        "det",
        "inv",
        "rref",
        "poly_eval",
        "lagrange_interp",
        "ntt",
        "intt",
        "batch_ec_mul",
        "push",
        "append",
        "reverse",
        "sort",
        "keys",
        "values",
        "str",
        "int",
        "float",
        "bytes",
        "bits",
        "set",
        "list",
        "diff",
        "set_diff",
        "is_subset",
        "is_superset",
        "sym_diff",
    ] {
        env.insert(name.to_string(), make_builtin_fn(name));
    }
    env.insert("empty_set".to_string(), Value::Set(Vec::new()));
    env.insert("Lattice".to_string(), lattice::lattice_namespace());

    // Distributions
    for name in [
        "uniform",
        "bernoulli",
        "cbd",
        "discrete_gauss",
        "laplace",
        "choose",
        "tvd",
        "shannon_entropy",
        "entropy",
        "min_entropy",
        "hist",
    ] {
        env.insert(name.to_string(), make_builtin_fn(name));
    }

    // Crypto primitives & namespaces (Layer-1 self-hosted `.oven` modules wired via `self_hosted`)
    env.insert("SHA256".to_string(), make_builtin_fn("SHA256"));
    env.insert("SHA3_256".to_string(), make_builtin_fn("SHA3_256"));
    env.insert(
        "HMAC_SHA256".to_string(),
        self_hosted::make_layer1_fn("HMAC_SHA256"),
    );
    env.insert("BLAKE3".to_string(), make_builtin_fn("BLAKE3"));
    env.insert("Poseidon2".to_string(), crypto::poseidon2_namespace());
    env.insert("RandomOracle".to_string(), make_builtin_fn("RandomOracle"));
    env.insert("ROM".to_string(), make_builtin_fn("RandomOracle"));
    env.insert("QROM".to_string(), make_builtin_fn("RandomOracle"));
    env.insert("SHA256_trace".to_string(), make_builtin_fn("SHA256_trace"));
    env.insert("AES128_trace".to_string(), make_builtin_fn("AES128_trace"));
    env.insert(
        "ChaCha20_trace".to_string(),
        make_builtin_fn("ChaCha20_trace"),
    );
    env.insert("NTT_trace".to_string(), make_builtin_fn("NTT_trace"));
    env.insert("AES128".to_string(), crypto::aes128_namespace());
    env.insert("AES256".to_string(), crypto::aes256_namespace());
    env.insert("AES_GCM".to_string(), crypto::aes_gcm_namespace());
    env.insert(
        "ChaCha20_Poly1305".to_string(),
        crypto::chacha20_poly1305_namespace(),
    );
    env.insert("AES_CMAC".to_string(), self_hosted::aes_cmac_namespace());
    env.insert("AES_CFB".to_string(), self_hosted::aes_cfb_namespace());
    env.insert("AES_OFB".to_string(), self_hosted::aes_ofb_namespace());
    env.insert("AES_CTR".to_string(), self_hosted::aes_ctr_namespace());
    env.insert("ChaCha20".to_string(), crypto::chacha20_namespace());
    env.insert("MLKEM".to_string(), crypto::mlkem_namespace());
    env.insert("P256".to_string(), crypto::p256_namespace());
    env.insert("P384".to_string(), crypto::p384_namespace());
    env.insert("Ristretto255".to_string(), crypto::ristretto255_namespace());
    env.insert("BLS12_381".to_string(), crypto::bls12_381_namespace());
    env.insert("PrimeOrderGroup".to_string(), crypto::p256_namespace());
    env.insert("Shamir".to_string(), self_hosted::shamir_namespace());
    env.insert("ElGamal".to_string(), self_hosted::elgamal_namespace());
    env.insert("Rabin".to_string(), self_hosted::rabin_namespace());
    env.insert(
        "GoldwasserMicali".to_string(),
        self_hosted::goldwasser_micali_namespace(),
    );
    env.insert("Paillier".to_string(), self_hosted::paillier_namespace());
    env.insert(
        "merkle_root".to_string(),
        self_hosted::make_layer1_fn("merkle_root"),
    );
    env.insert(
        "goldreich_levin_bit".to_string(),
        self_hosted::make_layer1_fn("goldreich_levin_bit"),
    );
    env.insert("ZKP".to_string(), self_hosted::zkp_namespace());
    env.insert(
        "SigmaBullets".to_string(),
        self_hosted::sigma_bullets_namespace(),
    );
    env.insert("RSA_OAEP".to_string(), self_hosted::rsa_oaep_namespace());
    env.insert("RSA_PSS".to_string(), self_hosted::rsa_pss_namespace());
    env.insert("SPECK".to_string(), pk_sym_extra::speck_namespace());
    env.insert("Ascon".to_string(), pk_sym_extra::ascon_namespace());

    // Frontier / Advanced cryptographic namespaces are opt-in via `import std.adv.*`;
    // they are intentionally not installed in the default prelude (STD-31).
    env.insert("pairing".to_string(), make_builtin_fn("BLS12_381.pairing"));
    env.insert("Curve".to_string(), make_namespace("Curve", vec![
        ("P256", alias_namespace_value("Curve.P256", crypto::p256_namespace())),
        ("P384", alias_namespace_value("Curve.P384", crypto::p384_namespace())),
        (
            "Ristretto255",
            alias_namespace_value("Curve.Ristretto255", crypto::ristretto255_namespace()),
        ),
        (
            "BLS12_381",
            alias_namespace_value("Curve.BLS12_381", crypto::bls12_381_namespace()),
        ),
    ]));

    // Type/Domain descriptors used as arguments to `uniform(...)`
    env.insert("Z_26".to_string(), math::make_mod_ring(BigInt::from(26)));
    env.insert("Z_q".to_string(), make_domain("Z_q", Some(crypto::ristretto_order())));
    env.insert("Z_p".to_string(), make_domain("Z_p", Some(default_field_prime())));
    env.insert("F_p".to_string(), make_domain("F_p", Some(default_field_prime())));
    let mut byte_dom = BTreeMap::new();
    byte_dom.insert("__type".to_string(), Value::Str("Domain".to_string()));
    byte_dom.insert("kind".to_string(), Value::Str("Byte".to_string()));
    byte_dom.insert("modulus".to_string(), Value::Int(256));
    byte_dom.insert("__call".to_string(), Value::Str("Byte".to_string()));
    env.insert("Byte".to_string(), Value::Map(byte_dom));
    env.insert("Bits".to_string(), make_builtin_fn("BitsType"));
    env.insert("Bytes".to_string(), make_builtin_fn("BytesType"));
    env.insert("Set".to_string(), make_builtin_fn("SetType"));
    env.insert("Elem".to_string(), make_domain("Elem", None));
    env.insert("Nat".to_string(), make_domain("Nat", None));
    env.insert("Int".to_string(), make_domain("Int", None));
    env.insert("Bool".to_string(), make_domain("Bool", Some(BigInt::from(2))));

    // IO namespace (sandboxed by opts.allow_io)
    env.insert("io".to_string(), text_bytes::io_namespace());

    // `std` root namespace
    let std_ns = make_namespace(
        "std",
        vec![
            (
                "sym",
                make_namespace(
                    "std.sym",
                    vec![("OTP", self_hosted::otp_namespace())],
                ),
            ),
            (
                "pq",
                make_namespace(
                    "std.pq",
                    vec![
                        ("LWE", make_assumption_descriptor("LWE")),
                        ("MLWE", make_assumption_descriptor("MLWE")),
                        ("MSIS", make_assumption_descriptor("MSIS")),
                        ("SIS", make_assumption_descriptor("SIS")),
                        ("NTRU", make_assumption_descriptor("NTRU")),
                    ],
                ),
            ),
            (
                "mpc",
                {
                    let proto = self_hosted::std_proto_namespace();
                    let mut entries = Vec::new();
                    if let Value::Map(m) = &proto {
                        for name in ["PSI", "PSI_CA", "PSI_SUM", "OT", "NSL", "TLS13"] {
                            if let Some(v) = m.get(name) {
                                entries.push((name, v.clone()));
                            }
                        }
                    }
                    make_namespace("std.mpc", entries)
                },
            ),
            (
                "text",
                make_namespace(
                    "std.text",
                    vec![
                        ("Alpha26", text_bytes::alpha26_namespace()),
                        ("Hex", text_bytes::hex_namespace()),
                        ("Utf8", text_bytes::utf8_namespace()),
                    ],
                ),
            ),
            (
                "bytes",
                make_namespace(
                    "std.bytes",
                    vec![
                        ("to_bytes_be", make_builtin_fn("to_bytes_be")),
                        ("to_bytes_le", make_builtin_fn("to_bytes_le")),
                        ("from_bytes_be", make_builtin_fn("from_bytes_be")),
                        ("from_bytes_le", make_builtin_fn("from_bytes_le")),
                        ("to_bits", make_builtin_fn("to_bits")),
                        ("from_bits", make_builtin_fn("from_bits")),
                        ("chunks", make_builtin_fn("chunks")),
                        ("reshape", make_builtin_fn("reshape")),
                        ("flatten", make_builtin_fn("flatten")),
                        ("rotl", make_builtin_fn("rotl")),
                        ("rotr", make_builtin_fn("rotr")),
                        ("pad_pkcs7", make_builtin_fn("pad_pkcs7")),
                        ("unpad_pkcs7", make_builtin_fn("unpad_pkcs7")),
                        ("pad_10star", make_builtin_fn("pad_10star")),
                        ("transcript_encode", make_builtin_fn("transcript_encode")),
                        ("xor_bytes", make_builtin_fn("xor_bytes")),
                    ],
                ),
            ),
            (
                "math",
                make_namespace(
                    "std.math",
                    vec![
                        ("crt", make_builtin_fn("crt")),
                        ("egcd", make_builtin_fn("egcd")),
                        ("mod_inv", make_builtin_fn("mod_inv")),
                        ("mod_pow", make_builtin_fn("mod_pow")),
                        ("is_prime", make_builtin_fn("is_prime")),
                        ("gcd", make_builtin_fn("gcd")),
                        ("lcm", make_builtin_fn("lcm")),
                        ("totient", make_builtin_fn("totient")),
                        ("is_primitive_root", make_builtin_fn("is_primitive_root")),
                        ("find_generator", make_builtin_fn("find_generator")),
                        ("sum", make_builtin_fn("sum")),
                        ("prod", make_builtin_fn("prod")),
                        ("zip", make_builtin_fn("zip")),
                        ("len", make_builtin_fn("len")),
                        ("abs", make_builtin_fn("abs")),
                        ("min", make_builtin_fn("min")),
                        ("max", make_builtin_fn("max")),
                        ("gf_mul", make_builtin_fn("gf_mul")),
                        ("GF", make_builtin_fn("GF")),
                        ("Z", make_builtin_fn("Z")),
                        ("rotl", make_builtin_fn("rotl")),
                        ("rotr", make_builtin_fn("rotr")),
                        ("map2d", make_builtin_fn("map2d")),
                        ("map_deep", make_builtin_fn("map_deep")),
                        ("diff", make_builtin_fn("diff")),
                        ("set_diff", make_builtin_fn("set_diff")),
                        ("is_subset", make_builtin_fn("is_subset")),
                        ("is_superset", make_builtin_fn("is_superset")),
                        ("sym_diff", make_builtin_fn("sym_diff")),
                    ],
                ),
            ),
            (
                "linalg",
                make_namespace(
                    "std.linalg",
                    vec![
                        ("Matrix", make_builtin_fn("Matrix")),
                        ("transpose", make_builtin_fn("transpose")),
                        ("mat_mul", make_builtin_fn("mat_mul")),
                        ("det", make_builtin_fn("det")),
                        ("inv", make_builtin_fn("inv")),
                        ("rref", make_builtin_fn("rref")),
                    ],
                ),
            ),
            (
                "poly",
                make_namespace(
                    "std.poly",
                    vec![
                        ("poly_eval", make_builtin_fn("poly_eval")),
                        ("lagrange_interp", make_builtin_fn("lagrange_interp")),
                        ("ntt", make_builtin_fn("ntt")),
                        ("intt", make_builtin_fn("intt")),
                        ("NTT_trace", make_builtin_fn("NTT_trace")),
                    ],
                ),
            ),
            (
                "dist",
                make_namespace(
                    "std.dist",
                    vec![
                        ("uniform", make_builtin_fn("uniform")),
                        ("bernoulli", make_builtin_fn("bernoulli")),
                        ("cbd", make_builtin_fn("cbd")),
                        ("discrete_gauss", make_builtin_fn("discrete_gauss")),
                        ("laplace", make_builtin_fn("laplace")),
                        ("choose", make_builtin_fn("choose")),
                        ("tvd", make_builtin_fn("tvd")),
                        ("shannon_entropy", make_builtin_fn("shannon_entropy")),
                        ("entropy", make_builtin_fn("entropy")),
                        ("min_entropy", make_builtin_fn("min_entropy")),
                        ("hist", make_builtin_fn("hist")),
                    ],
                ),
            ),
            (
                "crypto",
                make_namespace(
                    "std.crypto",
                    vec![
                        ("SHA256", make_builtin_fn("std.crypto.SHA256")),
                        ("SHA3_256", make_builtin_fn("std.crypto.SHA3_256")),
                        ("HMAC_SHA256", self_hosted::make_layer1_fn("std.crypto.HMAC_SHA256")),
                        ("BLAKE3", make_builtin_fn("std.crypto.BLAKE3")),
                        (
                            "Poseidon2",
                            alias_namespace_value("std.crypto.Poseidon2", crypto::poseidon2_namespace()),
                        ),
                        ("SHA256_trace", make_builtin_fn("SHA256_trace")),
                        ("AES128_trace", make_builtin_fn("AES128_trace")),
                        ("ChaCha20_trace", make_builtin_fn("ChaCha20_trace")),
                        ("NTT_trace", make_builtin_fn("NTT_trace")),
                        ("AES128", crypto::aes128_namespace()),
                        ("AES256", crypto::aes256_namespace()),
                        ("AES_GCM", crypto::aes_gcm_namespace()),
                        ("ChaCha20_Poly1305", crypto::chacha20_poly1305_namespace()),
                        ("AES_CMAC", self_hosted::aes_cmac_namespace()),
                        ("AES_CFB", self_hosted::aes_cfb_namespace()),
                        ("AES_OFB", self_hosted::aes_ofb_namespace()),
                        ("AES_CTR", self_hosted::aes_ctr_namespace()),
                        ("ChaCha20", crypto::chacha20_namespace()),
                        ("MLKEM", crypto::mlkem_namespace()),
                        ("Shamir", self_hosted::shamir_namespace()),
                        ("ElGamal", self_hosted::elgamal_namespace()),
                        ("Rabin", self_hosted::rabin_namespace()),
                        ("GoldwasserMicali", self_hosted::goldwasser_micali_namespace()),
                        ("Paillier", self_hosted::paillier_namespace()),
                        (
                            "goldreich_levin_bit",
                            self_hosted::make_layer1_fn("goldreich_levin_bit"),
                        ),
                        ("ZKP", self_hosted::zkp_namespace()),
                        ("SPECK", pk_sym_extra::speck_namespace()),
                        ("Ascon", pk_sym_extra::ascon_namespace()),
                        ("RandomOracle", make_builtin_fn("RandomOracle")),
                        ("merkle_root", self_hosted::make_layer1_fn("merkle_root")),
                    ],
                ),
            ),
            (
                "pk",
                make_namespace(
                    "std.pk",
                    vec![
                        ("ElGamal", self_hosted::elgamal_namespace()),
                        ("RSA_OAEP", self_hosted::rsa_oaep_namespace()),
                        ("RSA_PSS", self_hosted::rsa_pss_namespace()),
                        ("Rabin", self_hosted::rabin_namespace()),
                        ("GoldwasserMicali", self_hosted::goldwasser_micali_namespace()),
                        ("Paillier", self_hosted::paillier_namespace()),
                        ("MLKEM", crypto::mlkem_namespace()),
                        ("LatticeTLP", self_hosted::lattice_tlp_namespace()),
                        ("TLP", self_hosted::tlp_namespace()),
                    ],
                ),
            ),
            (
                "oracle",
                make_namespace(
                    "std.oracle",
                    vec![
                        ("ROM", make_builtin_fn("RandomOracle")),
                        ("QROM", make_builtin_fn("RandomOracle")),
                        ("RandomOracle", make_builtin_fn("RandomOracle")),
                    ],
                ),
            ),
            (
                "notions",
                make_namespace(
                    "std.notions",
                    [
                        "IND_CPA",
                        "IND_CCA",
                        "IND_CCA2",
                        "OW_CPA",
                        "EUF_CMA",
                        "sUF_CMA",
                        "SUF_CMA",
                        "PRF",
                        "PRP",
                        "SPRP",
                        "CR",
                        "CRHF",
                        "KEM_IND_CPA",
                        "KEM_IND_CCA",
                        "Hiding",
                        "Binding",
                        "ZK",
                        "HVZK",
                        "Soundness",
                        "KnowledgeSoundness",
                    ]
                    .into_iter()
                    .map(|name| {
                        let mut m = BTreeMap::new();
                        m.insert("__type".to_string(), Value::Str("Notion".to_string()));
                        m.insert("name".to_string(), Value::Str(name.to_string()));
                        (name, Value::Map(m))
                    })
                    .collect(),
                ),
            ),
            (
                "assump",
                make_namespace(
                    "std.assump",
                    [
                        "DDH",
                        "CDH",
                        "DLOG",
                        "RSA",
                        "Factoring",
                        "LWE",
                        "MLWE",
                        "MSIS",
                        "SIS",
                        "NTRU",
                        "PRF",
                        "PRP",
                        "SPRP",
                        "CRHF",
                        "IND_CPA",
                        "IND_CCA",
                        "IND_CCA2",
                        "INT_CTXT",
                        "EUF_CMA",
                        "sUF_CMA",
                        "SUF_CMA",
                        "ROM",
                        "QROM",
                        "AGM",
                        "GGM",
                        "KnowledgeSoundness",
                        "HVZK",
                        "ZeroKnowledge",
                        "Soundness",
                        "RSW",
                        "AdaptiveRoot",
                        "SXDH",
                        "BDH",
                        "DBDH",
                        "q_SDH",
                        "iO",
                        "iO_Security",
                        "CircSmallSecretLWE",
                        "NTCF_HardcoreBit",
                        "WeakPRF",
                        "OTP",
                        "Shamir",
                        "Binding",
                        "Hiding",
                        "QR",
                        "DCR",
                        "Paillier",
                        "Rabin",
                        "OWF",
                        "TDP",
                        "OWP",
                        "PRG",
                        "PRG_Sec",
                        "PuncturedPRF_Sec",
                        "VDF",
                        "TLP",
                        "LatticeTLP",
                        "PQ_TLP",
                        "NoCloning",
                        "CosetMonogamy",
                        "TsirelsonCHSH",
                        "HiddenSubspace",
                        "LowOrder",
                    ]
                    .into_iter()
                    .map(|a| (a, make_assumption_descriptor(a)))
                    .collect(),
                ),
            ),
            (
                "ec",
                make_namespace(
                    "std.ec",
                    vec![
                        ("P256", alias_namespace_value("std.ec.P256", crypto::p256_namespace())),
                        ("P384", alias_namespace_value("std.ec.P384", crypto::p384_namespace())),
                        (
                            "Ristretto255",
                            alias_namespace_value("std.ec.Ristretto255", crypto::ristretto255_namespace()),
                        ),
                        (
                            "BLS12_381",
                            alias_namespace_value("std.ec.BLS12_381", crypto::bls12_381_namespace()),
                        ),
                        ("batch_ec_mul", make_builtin_fn("std.ec.batch_ec_mul")),
                    ],
                ),
            ),
            (
                "hash",
                make_namespace(
                    "std.hash",
                    vec![
                        ("SHA256", make_builtin_fn("std.hash.SHA256")),
                        ("SHA3_256", make_builtin_fn("std.hash.SHA3_256")),
                        ("HMAC_SHA256", self_hosted::make_layer1_fn("std.hash.HMAC_SHA256")),
                        ("BLAKE3", make_builtin_fn("std.hash.BLAKE3")),
                        (
                            "Poseidon2",
                            alias_namespace_value("std.hash.Poseidon2", crypto::poseidon2_namespace()),
                        ),
                    ],
                ),
            ),
            (
                "zk",
                make_namespace(
                    "std.zk",
                    vec![
                        ("SigmaBullets", self_hosted::sigma_bullets_namespace()),
                        ("ZKP", self_hosted::zkp_namespace()),
                    ],
                ),
            ),
            (
                "adv",
                make_namespace(
                    "std.adv",
                    vec![
                        ("TraitorTracing", self_hosted::traitor_tracing_namespace()),
                        ("BroadcastEnc", self_hosted::broadcast_enc_namespace()),
                        ("IPFE", self_hosted::ipfe_namespace()),
                        ("ABE", self_hosted::abe_namespace()),
                        ("PuncturedPRF", self_hosted::punctured_prf_namespace()),
                        ("iO", self_hosted::io_namespace()),
                        ("VDF", self_hosted::vdf_namespace()),
                        ("TLP", self_hosted::tlp_namespace()),
                        ("LatticeTLP", self_hosted::lattice_tlp_namespace()),
                        ("PQ_TLP", self_hosted::lattice_tlp_namespace()),
                        ("FROST", self_hosted::frost_namespace()),
                        ("AdaptorSig", self_hosted::adaptor_sig_namespace()),
                        ("PathORAM", self_hosted::path_oram_namespace()),
                    ],
                ),
            ),
            ("proto", self_hosted::std_proto_namespace()),
            ("lattice", lattice::std_lattice_namespace()),
            ("classical", self_hosted::classical_namespace()),
            ("legacy", self_hosted::legacy_namespace()),
            ("io", text_bytes::io_namespace()),
        ],
    );
    env.insert("std".to_string(), std_ns);
}

pub fn make_domain(kind: &str, modulus: Option<BigInt>) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("Domain".to_string()));
    m.insert("kind".to_string(), Value::Str(kind.to_string()));
    if let Some(p) = modulus {
        m.insert("modulus".to_string(), bigint_to_value(p));
    }
    Value::Map(m)
}

pub fn make_array_domain(elem: Value, len: usize) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ArrayDomain".to_string()));
    m.insert("elem".to_string(), elem);
    m.insert("len".to_string(), Value::Int(len as i128));
    Value::Map(m)
}

pub fn is_domain(v: &Value) -> bool {
    matches!(
        v,
        Value::Map(m) if matches!(
            m.get("__type"),
            Some(Value::Str(t)) if matches!(
                t.as_str(),
                "Domain" | "ArrayDomain" | "BitsDomain" | "SetDomain" | "ModRing" | "GFField"
            )
        )
    )
}

fn push_deprecation_warning(session: &mut EvalSession, warning: String) {
    if !session.warnings.contains(&warning) {
        session.warnings.push(warning);
    }
}

/// Emit the one-release deprecation warning for a deprecated stdlib alias call.
pub fn warn_deprecated_alias(canonical: &str, session: &mut EvalSession) {
    if let Some(alias) = proofoven_ir::stdlib_api::lookup_deprecated_alias_path(canonical) {
        push_deprecation_warning(
            session,
            format!(
                "W_DEPRECATED_ATTR: deprecated stdlib alias `{}` was called; use `{}` instead",
                alias.alias, alias.canonical
            ),
        );
    }
}

/// Resolve a deprecated alias path to its canonical implementation name,
/// preserving any trailing namespace member (e.g. `Curve.P256.order` ->
/// `P256.order`). Operator replacements (`xor`, `<=`, `>=`) keep the legacy
/// function name for dispatch because operators are syntax, not builtins.
pub fn resolve_alias_canonical(name: &str) -> Option<String> {
    let alias = proofoven_ir::stdlib_api::lookup_deprecated_alias_path(name)?;
    if matches!(alias.canonical, "xor" | "<=" | ">=") {
        return None;
    }
    let suffix = name
        .strip_prefix(alias.alias)
        .filter(|rest| rest.starts_with('.'))
        .unwrap_or("");
    Some(format!("{}{}", alias.canonical, suffix))
}

fn normalize_stdlib_arg_order(
    canonical: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
    preordered: bool,
) -> Option<Result<(Vec<Value>, Vec<(String, Value)>), String>> {
    use proofoven_ir::stdlib_api::{ArgOrderMode, canonical_named_param, lookup_arg_order};
    let spec = lookup_arg_order(canonical)?;
    let fixit = spec
        .params
        .iter()
        .map(|p| format!("{p} = ..."))
        .collect::<Vec<_>>()
        .join(", ");
    if spec.mode == ArgOrderMode::AmbiguousPositional {
        if preordered && named_args.is_empty() {
            // VM compilation lowers explicit named arguments into canonical positional
            // order; dispatch receives that already-normalized argument list.
            return None;
        }
        if !pos_args.is_empty() {
            return Some(Err(format!(
                "E_AMBIGUOUS_ARG_ORDER: `{}` positional arguments are ambiguous during the deprecation release; use named arguments: {}({})",
                spec.canonical, spec.canonical, fixit
            )));
        }
        if named_args.is_empty() {
            return Some(Ok((Vec::new(), Vec::new())));
        }
    } else if spec.mode == ArgOrderMode::PreferredKeyFirst && named_args.is_empty() {
        return None;
    }

    let mut resolved: BTreeMap<&'static str, Value> = BTreeMap::new();
    for (name, value) in named_args {
        let Some(param) = canonical_named_param(spec, name) else {
            return Some(Err(format!(
                "E_TYPE_ARITY_MISMATCH: {} got unknown named argument `{name}` (expected: {})",
                spec.canonical,
                spec.params.join(", ")
            )));
        };
        if resolved.insert(param, value.clone()).is_some() {
            return Some(Err(format!(
                "E_TYPE_ARITY_MISMATCH: duplicate argument for `{}` parameter `{param}`",
                spec.canonical
            )));
        }
    }
    let mut values = Vec::with_capacity(spec.params.len());
    for (idx, param) in spec.params.iter().enumerate() {
        if let Some(v) = resolved.remove(param) {
            values.push(v);
        } else if let Some(v) = pos_args.get(idx) {
            if spec.mode == ArgOrderMode::AmbiguousPositional {
                return Some(Err(format!(
                    "E_AMBIGUOUS_ARG_ORDER: `{}` uses positional arguments during the deprecation release; use named arguments: {}({})",
                    spec.canonical, spec.canonical, fixit
                )));
            }
            values.push(v.clone());
        } else {
            return Some(Err(format!(
                "E_TYPE_ARITY_MISMATCH: {} is missing required argument `{param}`",
                spec.canonical
            )));
        }
    }
    if spec.mode == ArgOrderMode::AmbiguousPositional && !pos_args.is_empty() {
        return Some(Err(format!(
            "E_AMBIGUOUS_ARG_ORDER: `{}` positional arguments are ambiguous during the deprecation release; use named arguments: {}({})",
            spec.canonical, spec.canonical, fixit
        )));
    }
    if spec.mode == ArgOrderMode::LegacyShim {
        push_deprecation_warning(
            session,
            format!(
                "W_DEPRECATED_ARG_ORDER: `{}` was called with a deprecated legacy argument order",
                spec.canonical
            ),
        );
    }
    Some(Ok((values, Vec::new())))
}

pub fn call_builtin(
    name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Result<Value, String> {
    call_builtin_impl(name, pos_args, named_args, session, false)
}

/// VM entry point: explicit named arguments were already lowered to canonical
/// positional order at compile time, so ambiguous-positional diagnostics are not
/// re-applied to the synthesized positional list.
pub fn call_builtin_ordered(
    name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Result<Value, String> {
    call_builtin_impl(name, pos_args, named_args, session, true)
}

fn call_builtin_impl(
    name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
    preordered: bool,
) -> Result<Value, String> {
    if name.starts_with("__l0_") {
        if let Some(res) = self_hosted::call_l0_helper(name, pos_args, session) {
            return res;
        }
    }
    let (is_l1_tag, raw_canonical) = match name.strip_prefix("self_hosted:") {
        Some(c) => (true, c),
        None => (false, name),
    };
    warn_deprecated_alias(raw_canonical, session);
    let redirected = resolve_alias_canonical(raw_canonical);
    let canonical = redirected.as_deref().unwrap_or(raw_canonical);
    let mut resolved_pos: Vec<Value> = Vec::new();
    let mut resolved_named: Vec<(String, Value)> = Vec::new();
    let use_resolved = match normalize_stdlib_arg_order(
        canonical,
        pos_args,
        named_args,
        session,
        preordered,
    ) {
        Some(Ok((p, n))) => {
            resolved_pos = p;
            resolved_named = n;
            true
        }
        Some(Err(e)) => return Err(e),
        None => false,
    };
    let (pos_args, named_args) = if use_resolved {
        (resolved_pos.as_slice(), resolved_named.as_slice())
    } else {
        (pos_args, named_args)
    };
    if is_l1_tag || self_hosted::is_self_hosted_builtin(canonical) {
        match self_hosted::current_mode() {
            self_hosted::SelfHostedMode::SelfHosted => {
                if let Some(res) = self_hosted::call(canonical, pos_args, named_args, session) {
                    return res;
                }
            }
            self_hosted::SelfHostedMode::RustReference => {
                if let Some(res) =
                    self_hosted::call_rust_reference(canonical, pos_args, named_args, session)
                {
                    return res;
                }
            }
        }
    }
    if let Some(res) = text_bytes::call(canonical, pos_args, named_args, session) {
        return res;
    }
    if let Some(res) = math::call(canonical, pos_args, named_args, session) {
        return res;
    }
    if let Some(res) = lattice::call(canonical, pos_args, named_args, session) {
        return res;
    }
    if let Some(res) = dist::call(canonical, pos_args, named_args, session) {
        return res;
    }
    if let Some(res) = crypto::call(canonical, pos_args, named_args, session) {
        return res;
    }
    if let Some(res) = frontier::call(canonical, pos_args, named_args, session) {
        return res;
    }
    if let Some(res) = pk_sym_extra::call(canonical, pos_args, named_args, session) {
        return res;
    }
    if let Some(res) = trace_primitives::call(canonical, pos_args, named_args, session) {
        return res;
    }
    if let Some(res) = legacy::call(canonical, pos_args, named_args, session) {
        return res;
    }
    // Type/domain helpers
    match name {
        "Byte" => {
            let v = pos_args.first().ok_or("Byte(x) expects 1 argument")?;
            Ok(Value::Byte(v.as_u8()?))
        }
        "BitsType" => {
            let bits = pos_args
                .first()
                .ok_or("Bits(n) expects 1 argument")?
                .as_i128()?;
            let _ = dist::checked_bits_width(bits)?;
            let mut m = BTreeMap::new();
            m.insert("__type".to_string(), Value::Str("BitsDomain".to_string()));
            m.insert("width".to_string(), Value::Int(bits));
            Ok(Value::Map(m))
        }
        "BytesType" => {
            let nbytes = pos_args
                .first()
                .ok_or("Bytes(n) expects 1 argument")?
                .as_i128()?;
            let max_bytes = (dist::MAX_CONCRETE_BITS / 8) as i128;
            if nbytes < 0 || nbytes > max_bytes {
                return Err(format!(
                    "Bytes(n) length out of range: {nbytes} (must be in 0..={max_bytes})"
                ));
            }
            let width = nbytes
                .checked_mul(8)
                .ok_or_else(|| format!("Bytes(n) width overflow: {nbytes}"))?;
            let _ = dist::checked_bits_width(width)?;
            let mut m = BTreeMap::new();
            m.insert("__type".to_string(), Value::Str("BitsDomain".to_string()));
            m.insert("width".to_string(), Value::Int(width));
            Ok(Value::Map(m))
        }
        "SetType" => {
            let elem = pos_args.first().cloned().unwrap_or(make_domain("Elem", None));
            let k_raw = pos_args.get(1).and_then(|v| v.as_i128().ok()).unwrap_or(4);
            let k = dist::checked_domain_len(k_raw, "SetType")?;
            let mut m = BTreeMap::new();
            m.insert("__type".to_string(), Value::Str("SetDomain".to_string()));
            m.insert("elem".to_string(), elem);
            m.insert("count".to_string(), Value::Int(k as i128));
            Ok(Value::Map(m))
        }
        "abort" => {
            let msg = pos_args
                .first()
                .map(|v| match v {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                })
                .unwrap_or_else(|| "abort".to_string());
            Err(format!("ABORT:{msg}"))
        }
        "assert" => {
            let cond = pos_args
                .first()
                .ok_or("assert expects condition")?
                .as_bool()?;
            if !cond {
                let msg = pos_args
                    .get(1)
                    .map(|v| match v {
                        Value::Str(s) => s.clone(),
                        other => other.to_display_string(),
                    })
                    .unwrap_or_else(|| "assertion failed".to_string());
                return Err(format!("assertion failed: {msg}"));
            }
            Ok(Value::Unit)
        }
        "print" => {
            let line = pos_args
                .iter()
                .map(|v| match v {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                })
                .collect::<Vec<_>>()
                .join(" ");
            session.prints.push(line);
            Ok(Value::Unit)
        }
        "log" => {
            let line = pos_args
                .iter()
                .map(|v| match v {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                })
                .collect::<Vec<_>>()
                .join(" ");
            session.logs.push(line);
            Ok(Value::Unit)
        }
        _ => Err(format!("unknown builtin function: {name}")),
    }
}
