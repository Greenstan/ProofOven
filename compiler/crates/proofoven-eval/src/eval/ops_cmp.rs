use super::types::ControlFlow;
use crate::stdlib::{
    bigint_to_value, dist, incomparable_values_error, set_is_proper_subset, set_is_subset,
    try_values_equal, value_to_bigint, value_to_f64, values_equal,
};
use crate::value::Value;
use num_bigint::{BigInt, Sign};
use num_traits::FromPrimitive;
use proofoven_syntax::{BinOp, Expr};
use std::cmp::Ordering;

fn is_dist_or_domain(v: &Value) -> bool {
    matches!(v, Value::Map(m) if matches!(
        m.get("__type").and_then(|t| t.as_str().ok()),
        Some("Dist") | Some("Domain") | Some("BitsDomain") | Some("ArrayDomain") | Some("SetDomain")
    ))
}

/// Exact arbitrary-precision comparison between an integer and an IEEE-754 `f64` (R3-VM-12).
fn cmp_int_float(i: &BigInt, f: f64) -> Result<Ordering, String> {
    if f.is_nan() {
        return Err("cannot compare NaN".to_string());
    }
    if f.is_infinite() {
        return Ok(if f.is_sign_positive() {
            Ordering::Less
        } else {
            Ordering::Greater
        });
    }
    let trunc = f.trunc();
    let frac = f - trunc;
    let Some(trunc_big) = BigInt::from_f64(trunc) else {
        return Err("cannot compare non-finite float".to_string());
    };
    match i.cmp(&trunc_big) {
        Ordering::Equal => {
            if frac == 0.0 {
                Ok(Ordering::Equal)
            } else if frac > 0.0 {
                Ok(Ordering::Less)
            } else {
                Ok(Ordering::Greater)
            }
        }
        other => Ok(other),
    }
}

/// Extended fallible equality supporting `Value::Struct`, `Value::Range`, `Value::Bits`,
/// exact `Int`/`Float` equality, and `Unit` (`None`) checks (w7_15 / AUD-EVAL-05).
pub(crate) fn eval_try_values_equal(a: &Value, b: &Value) -> Result<bool, String> {
    match (a, b) {
        (Value::Unit, Value::Unit) => Ok(true),
        (Value::Unit, other) | (other, Value::Unit) => {
            if is_dist_or_domain(other) {
                Err(incomparable_values_error(a, b))
            } else {
                Ok(false)
            }
        }
        (
            Value::Bits {
                width: w1,
                bytes: b1,
            },
            Value::Bits {
                width: w2,
                bytes: b2,
            },
        ) => Ok(w1 == w2 && b1 == b2),
        (Value::Bits { width: w1, bytes: b1 }, Value::Bytes(b2))
        | (Value::Bytes(b2), Value::Bits { width: w1, bytes: b1 }) => {
            Ok(*w1 == b2.len().saturating_mul(8) && b1 == b2)
        }
        (
            Value::Struct {
                name: n1,
                fields: f1,
            },
            Value::Struct {
                name: n2,
                fields: f2,
            },
        ) => {
            if n1 != n2 || f1.len() != f2.len() {
                return Ok(false);
            }
            for (k, v1) in f1 {
                let Some(v2) = f2.get(k) else {
                    return Ok(false);
                };
                if !eval_try_values_equal(v1, v2)? {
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
        (Value::Int(x), Value::Float(f)) | (Value::Float(f), Value::Int(x)) => {
            Ok(cmp_int_float(&BigInt::from(*x), *f)?.is_eq())
        }
        (Value::BigInt(x), Value::Float(f)) | (Value::Float(f), Value::BigInt(x)) => {
            Ok(cmp_int_float(x, *f)?.is_eq())
        }
        (Value::Byte(x), Value::Float(f)) | (Value::Float(f), Value::Byte(x)) => {
            Ok(cmp_int_float(&BigInt::from(*x), *f)?.is_eq())
        }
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
        (Value::Bytes(bs), Value::List(xs)) | (Value::List(xs), Value::Bytes(bs)) => {
            if bs.len() != xs.len() {
                return Ok(false);
            }
            for (byte, x) in bs.iter().zip(xs.iter()) {
                if !eval_try_values_equal(&Value::Byte(*byte), x)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Value::List(x), Value::List(y)) | (Value::Tuple(x), Value::Tuple(y)) => {
            if x.len() != y.len() {
                return Ok(false);
            }
            for (u, v) in x.iter().zip(y.iter()) {
                if !eval_try_values_equal(u, v)? {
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
                if !eval_try_values_equal(u, v)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Value::Set(_), Value::Set(_)) => Ok(values_equal(a, b)),
        (Value::Map(x), Value::Map(y)) => {
            if crate::stdlib::crypto::is_ec_point(a) && crate::stdlib::crypto::is_ec_point(b) {
                return Ok(crate::stdlib::crypto::ec_points_equal(a, b));
            }
            if x.len() != y.len() {
                return Ok(false);
            }
            for (k, v) in x {
                let Some(w) = y.get(k) else {
                    return Ok(false);
                };
                if !eval_try_values_equal(v, w)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Value::Bits { .. }, _)
        | (_, Value::Bits { .. })
        | (Value::Struct { .. }, _)
        | (_, Value::Struct { .. })
        | (Value::Range { .. }, _)
        | (_, Value::Range { .. }) => Err(incomparable_values_error(a, b)),
        _ => try_values_equal(a, b),
    }
}

/// Extended literal equality supporting `Value::Bits` and `Value::Bytes` against integer literals.
pub(crate) fn eval_values_equal_with_literal(a: &Value, b: &Value) -> Result<bool, String> {
    match (a, b) {
        (Value::Bits { bytes, .. }, Value::Int(n))
        | (Value::Int(n), Value::Bits { bytes, .. }) => {
            Ok(Value::bits_to_bigint(bytes) == BigInt::from(*n))
        }
        (Value::Bits { bytes, .. }, Value::BigInt(n))
        | (Value::BigInt(n), Value::Bits { bytes, .. }) => {
            Ok(&Value::bits_to_bigint(bytes) == n)
        }
        (Value::Bytes(bs), Value::Int(n)) | (Value::Int(n), Value::Bytes(bs)) => {
            Ok(BigInt::from_bytes_be(Sign::Plus, bs) == BigInt::from(*n))
        }
        (Value::Bytes(bs), Value::BigInt(n)) | (Value::BigInt(n), Value::Bytes(bs)) => {
            Ok(&BigInt::from_bytes_be(Sign::Plus, bs) == n)
        }
        _ => eval_try_values_equal(a, b),
    }
}

fn expr_is_int_literal(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(_) | Expr::BigInt(_))
}

pub(super) fn is_comparison_literal_expr(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Int(_) | Expr::BigInt(_) | Expr::Bits { .. }
    )
}

/// `Hex(...)`, `hex"..."`, `SHA256(...)`, etc. produce `Bytes`, not `Bits(n)`; the literal
/// comparison exception only applies to `Bits(n)` values, so keep those pairs on the
/// fallible equality path (which reports `cannot compare Bytes and Int`).
fn expr_is_definitely_bytes(expr: &Expr) -> bool {
    match expr {
        Expr::HexBytes(_) => true,
        Expr::Call { callee, .. } => {
            let name = match &callee.node {
                Expr::Ident(n) => Some(n.as_str()),
                Expr::Field { base, .. } => match &base.node {
                    Expr::Ident(n) => Some(n.as_str()),
                    _ => None,
                },
                _ => None,
            };
            matches!(
                name,
                Some(
                    "Hex"
                        | "Utf8"
                        | "bytes"
                        | "to_bytes_be"
                        | "to_bytes_le"
                        | "xor_bytes"
                        | "pad_pkcs7"
                        | "unpad_pkcs7"
                        | "pad_10star"
                        | "transcript_encode"
                        | "SHA256"
                        | "SHA3_256"
                        | "HMAC_SHA256"
                        | "BLAKE3"
                        | "from_bits"
                        | "__bit_slice"
                )
            )
        }
        _ => false,
    }
}

/// True when a comparison involves a literal operand that may use the CHK-07 literal
/// exception (a `Bits(n)` value compared with an `Int` literal, or a bitvector literal).
pub(crate) fn comparison_allows_literal(lhs: &Expr, rhs: &Expr) -> bool {
    let lhs_int = expr_is_int_literal(lhs);
    let rhs_int = expr_is_int_literal(rhs);
    let lhs_lit = is_comparison_literal_expr(lhs);
    let rhs_lit = is_comparison_literal_expr(rhs);
    (lhs_lit && !(lhs_int && expr_is_definitely_bytes(rhs)))
        || (rhs_lit && !(rhs_int && expr_is_definitely_bytes(lhs)))
}

fn bytes_to_bigint_value(bs: &[u8]) -> Value {
    bigint_to_value(BigInt::from_bytes_be(Sign::Plus, bs))
}

/// Ordering comparison where one operand is a compile-time literal (CHK-07): a `Bits(n)` runtime
/// value (`Bytes`) may be ordered against an integer literal as an unsigned big-endian integer.
pub(crate) fn eval_bin_cmp_with_literal(
    op: BinOp,
    lv: &Value,
    rv: &Value,
) -> Result<Value, ControlFlow> {
    match (lv, rv) {
        (Value::Bits { bytes, .. }, Value::Int(_) | Value::BigInt(_)) => {
            let l = bytes_to_bigint_value(bytes);
            eval_bin_cmp(op, &l, rv)
        }
        (Value::Int(_) | Value::BigInt(_), Value::Bits { bytes, .. }) => {
            let r = bytes_to_bigint_value(bytes);
            eval_bin_cmp(op, lv, &r)
        }
        (Value::Bytes(bs), Value::Int(_) | Value::BigInt(_)) => {
            let l = bytes_to_bigint_value(bs);
            eval_bin_cmp(op, &l, rv)
        }
        (Value::Int(_) | Value::BigInt(_), Value::Bytes(bs)) => {
            let r = bytes_to_bigint_value(bs);
            eval_bin_cmp(op, lv, &r)
        }
        _ => eval_bin_cmp(op, lv, rv),
    }
}

pub(super) fn eval_eq_expr(
    op: BinOp,
    lv: &Value,
    rv: &Value,
    lhs: &Expr,
    rhs: &Expr,
) -> Result<Value, ControlFlow> {
    let literal = comparison_allows_literal(lhs, rhs);
    let eq = if literal {
        eval_values_equal_with_literal(lv, rv)
    } else {
        eval_try_values_equal(lv, rv)
    }
    .map_err(ControlFlow::Error)?;
    Ok(Value::Bool(if matches!(op, BinOp::Eq) { eq } else { !eq }))
}

pub(super) fn eval_order_expr(
    op: BinOp,
    lv: &Value,
    rv: &Value,
    lhs: &Expr,
    rhs: &Expr,
) -> Result<Value, ControlFlow> {
    if comparison_allows_literal(lhs, rhs) {
        eval_bin_cmp_with_literal(op, lv, rv)
    } else {
        eval_bin_cmp(op, lv, rv)
    }
}

pub(crate) fn compare_values(a: &Value, b: &Value) -> Result<std::cmp::Ordering, String> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => Ok(x.cmp(y)),
        (Value::Byte(x), Value::Byte(y)) => Ok(x.cmp(y)),
        (Value::Byte(x), Value::Int(y)) => Ok((*x as i128).cmp(y)),
        (Value::Int(x), Value::Byte(y)) => Ok(x.cmp(&(*y as i128))),
        (Value::BigInt(x), Value::BigInt(y)) => Ok(x.cmp(y)),
        (Value::Int(x), Value::BigInt(y)) => Ok(BigInt::from(*x).cmp(y)),
        (Value::BigInt(x), Value::Int(y)) => Ok(x.cmp(&BigInt::from(*y))),
        (Value::Byte(x), Value::BigInt(y)) => Ok(BigInt::from(*x).cmp(y)),
        (Value::BigInt(x), Value::Byte(y)) => Ok(x.cmp(&BigInt::from(*y))),
        (Value::Int(x), Value::Float(f)) => cmp_int_float(&BigInt::from(*x), *f),
        (Value::Float(f), Value::Int(x)) => Ok(cmp_int_float(&BigInt::from(*x), *f)?.reverse()),
        (Value::BigInt(x), Value::Float(f)) => cmp_int_float(x, *f),
        (Value::Float(f), Value::BigInt(x)) => Ok(cmp_int_float(x, *f)?.reverse()),
        (Value::Byte(x), Value::Float(f)) => cmp_int_float(&BigInt::from(*x), *f),
        (Value::Float(f), Value::Byte(x)) => Ok(cmp_int_float(&BigInt::from(*x), *f)?.reverse()),
        (Value::Float(fx), Value::Float(fy)) => fx
            .partial_cmp(fy)
            .ok_or_else(|| "cannot compare NaN".to_string()),
        // DEEP-EVAL-19: Reject cross-ring ordering comparisons strictly.
        (
            Value::GfElem {
                val: x,
                deg: d1,
                poly: p1,
            },
            Value::GfElem {
                val: y,
                deg: d2,
                poly: p2,
            },
        ) => {
            if d1 != d2 || p1 != p2 {
                return Err(format!(
                    "cannot compare incompatible GF fields: GF(2^{d1}, 0x{p1:x}) vs GF(2^{d2}, 0x{p2:x})"
                ));
            }
            Ok(x.cmp(y))
        }
        (
            Value::ModInt {
                val: x,
                modulus: m1,
            },
            Value::ModInt {
                val: y,
                modulus: m2,
            },
        ) => {
            if m1 != m2 {
                return Err(format!(
                    "cannot compare incompatible Z(n) moduli: Z({m1}) vs Z({m2})"
                ));
            }
            Ok(x.cmp(y))
        }
        (Value::GfElem { .. }, _)
        | (_, Value::GfElem { .. })
        | (Value::ModInt { .. }, _)
        | (_, Value::ModInt { .. }) => {
            // Allow ordering a ring element against an integer literal/scalar only when
            // it is not another ring, float, bool, bytes, bits, struct, or range.
            match (a, b) {
                (Value::GfElem { val, deg, poly }, other @ (Value::Int(_) | Value::BigInt(_) | Value::Byte(_))) => {
                    let _ = (deg, poly);
                    Ok(BigInt::from(*val).cmp(&value_to_bigint(other)?))
                }
                (other @ (Value::Int(_) | Value::BigInt(_) | Value::Byte(_)), Value::GfElem { val, .. }) => {
                    Ok(value_to_bigint(other)?.cmp(&BigInt::from(*val)))
                }
                (Value::ModInt { val, .. }, other @ (Value::Int(_) | Value::BigInt(_) | Value::Byte(_))) => {
                    Ok(val.cmp(&value_to_bigint(other)?))
                }
                (other @ (Value::Int(_) | Value::BigInt(_) | Value::Byte(_)), Value::ModInt { val, .. }) => {
                    Ok(value_to_bigint(other)?.cmp(val))
                }
                _ => Err(incomparable_values_error(a, b)),
            }
        }
        (Value::Str(x), Value::Str(y)) => Ok(x.cmp(y)),
        (Value::Bytes(x), Value::Bytes(y)) => Ok(x.cmp(y)),
        (Value::Bits { bytes: x, .. }, Value::Bits { bytes: y, .. }) => {
            Ok(Value::bits_to_bigint(x).cmp(&Value::bits_to_bigint(y)))
        }
        (Value::Bits { bytes: x, .. }, Value::Bytes(y)) => {
            Ok(Value::bits_to_bigint(x).cmp(&BigInt::from_bytes_be(Sign::Plus, y)))
        }
        (Value::Bytes(x), Value::Bits { bytes: y, .. }) => {
            Ok(BigInt::from_bytes_be(Sign::Plus, x).cmp(&Value::bits_to_bigint(y)))
        }
        _ => Err(incomparable_values_error(a, b)),
    }
}

#[inline(never)]
fn flip_cmp_op(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        other => other,
    }
}

fn compare_stat_pair(
    op: BinOp,
    li: &dist::StatisticalInterval,
    ri: &dist::StatisticalInterval,
) -> Result<bool, ControlFlow> {
    let op_str = match op {
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        _ => "?",
    };
    let inconclusive = || {
        Err(ControlFlow::Inconclusive(format!(
            "insufficient samples or overlapping confidence intervals for {} {} {}: left {:.6} ({:.0}% CI [{:.6}, {:.6}]{}), right {:.6} ({:.0}% CI [{:.6}, {:.6}]{})",
            li.kind,
            op_str,
            ri.kind,
            li.estimate,
            li.confidence * 100.0,
            li.lower,
            li.upper,
            if li.sufficient { "" } else { ", insufficient samples" },
            ri.estimate,
            ri.confidence * 100.0,
            ri.lower,
            ri.upper,
            if ri.sufficient { "" } else { ", insufficient samples" }
        )))
    };
    let disjoint = li.upper < ri.lower || ri.upper < li.lower;
    match op {
        // DEEP-EVAL-04 / w7_03: Equality of empirical probabilities may only pass when
        // both operands are exact point values; overlapping CIs are inconclusive.
        BinOp::Eq => {
            if li.exact && ri.exact {
                Ok((li.estimate - ri.estimate).abs() <= 1e-12)
            } else if disjoint {
                Ok(false)
            } else {
                inconclusive()
            }
        }
        BinOp::Ne => {
            if li.exact && ri.exact {
                Ok((li.estimate - ri.estimate).abs() > 1e-12)
            } else if disjoint {
                Ok(true)
            } else {
                inconclusive()
            }
        }
        BinOp::Lt => {
            if li.upper < ri.lower {
                Ok(true)
            } else if li.lower >= ri.upper {
                Ok(false)
            } else {
                inconclusive()
            }
        }
        BinOp::Le => {
            if li.upper <= ri.lower {
                Ok(true)
            } else if li.lower > ri.upper {
                Ok(false)
            } else {
                inconclusive()
            }
        }
        BinOp::Gt => {
            if li.lower > ri.upper {
                Ok(true)
            } else if li.upper <= ri.lower {
                Ok(false)
            } else {
                inconclusive()
            }
        }
        BinOp::Ge => {
            if li.lower >= ri.upper {
                Ok(true)
            } else if li.upper < ri.lower {
                Ok(false)
            } else {
                inconclusive()
            }
        }
        _ => unreachable!(),
    }
}

fn exact_scalar_interval(x: f64) -> dist::StatisticalInterval {
    dist::StatisticalInterval {
        kind: "exact".to_string(),
        estimate: x,
        lower: x,
        upper: x,
        confidence: 1.0,
        trials: 0,
        sufficient: true,
        exact: true,
    }
}

fn compare_stat_to_number(
    op: BinOp,
    interval: &dist::StatisticalInterval,
    rhs: f64,
) -> Result<bool, ControlFlow> {
    let exact_rhs = exact_scalar_interval(rhs);
    compare_stat_pair(op, interval, &exact_rhs)
}

pub(crate) fn eval_bin_cmp(op: BinOp, lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    if let Some(li) = dist::statistical_interval(lv) {
        if let Some(ri) = dist::statistical_interval(rv) {
            return compare_stat_pair(op, &li, &ri).map(Value::Bool);
        }
        let rhs = value_to_f64(rv).map_err(ControlFlow::Error)?;
        return compare_stat_to_number(op, &li, rhs).map(Value::Bool);
    }
    if let Some(ri) = dist::statistical_interval(rv) {
        let lhs = value_to_f64(lv).map_err(ControlFlow::Error)?;
        return compare_stat_to_number(flip_cmp_op(op), &ri, lhs).map(Value::Bool);
    }
    if let (Value::Set(a), Value::Set(b)) = (lv, rv) {
        let ok = match op {
            BinOp::Le => set_is_subset(a, b),
            BinOp::Lt => set_is_proper_subset(a, b),
            BinOp::Ge => set_is_subset(b, a),
            BinOp::Gt => set_is_proper_subset(b, a),
            _ => unreachable!(),
        };
        return Ok(Value::Bool(ok));
    }
    let ord = compare_values(lv, rv).map_err(ControlFlow::Error)?;
    let ok = match op {
        BinOp::Lt => ord.is_lt(),
        BinOp::Le => ord.is_le(),
        BinOp::Gt => ord.is_gt(),
        BinOp::Ge => ord.is_ge(),
        _ => unreachable!(),
    };
    Ok(Value::Bool(ok))
}
