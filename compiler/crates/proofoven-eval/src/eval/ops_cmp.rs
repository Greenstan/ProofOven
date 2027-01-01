use super::types::ControlFlow;
use crate::stdlib::{
    bigint_to_value, dist, incomparable_values_error, set_is_proper_subset, set_is_subset,
    try_values_equal, value_to_bigint, value_to_f64, values_equal_with_literal,
};
use crate::value::Value;
use num_bigint::{BigInt, Sign};
use proofoven_syntax::{BinOp, Expr};

fn expr_is_int_literal(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(_) | Expr::BigInt(_))
}

pub(crate) fn is_comparison_literal_expr(expr: &Expr) -> bool {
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
        values_equal_with_literal(lv, rv)
    } else {
        try_values_equal(lv, rv)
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
        (Value::Bytes(_), Value::Float(_)) | (Value::Float(_), Value::Bytes(_)) => {
            Err(incomparable_values_error(a, b))
        }
        (Value::Float(_), _) | (_, Value::Float(_)) => {
            let fx = value_to_f64(a)?;
            let fy = value_to_f64(b)?;
            fx.partial_cmp(&fy)
                .ok_or_else(|| "cannot compare NaN".to_string())
        }
        (Value::GfElem { val: x, .. }, Value::GfElem { val: y, .. }) => Ok(x.cmp(y)),
        (Value::GfElem { .. }, Value::Bool(_)) | (Value::Bool(_), Value::GfElem { .. }) => {
            Err(incomparable_values_error(a, b))
        }
        (Value::GfElem { val, .. }, _) => Ok(BigInt::from(*val).cmp(&value_to_bigint(b)?)),
        (_, Value::GfElem { val, .. }) => Ok(value_to_bigint(a)?.cmp(&BigInt::from(*val))),
        (Value::ModInt { val: x, .. }, Value::ModInt { val: y, .. }) => Ok(x.cmp(y)),
        (Value::ModInt { .. }, Value::Bool(_)) | (Value::Bool(_), Value::ModInt { .. }) => {
            Err(incomparable_values_error(a, b))
        }
        (Value::ModInt { val, .. }, _) => Ok(val.cmp(&value_to_bigint(b)?)),
        (_, Value::ModInt { val, .. }) => Ok(value_to_bigint(a)?.cmp(val)),
        (Value::Str(x), Value::Str(y)) => Ok(x.cmp(y)),
        (Value::Bytes(x), Value::Bytes(y)) => Ok(x.cmp(y)),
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

fn compare_stat_to_number(
    op: BinOp,
    interval: &dist::StatisticalInterval,
    rhs: f64,
) -> Result<bool, ControlFlow> {
    let (est, lo, hi) = (interval.estimate, interval.lower, interval.upper);
    let inconclusive = || {
        Err(ControlFlow::Inconclusive(format!(
            "insufficient samples to decide at {:.0}% confidence: {} {} {}; estimate {:.6}, CI [{:.6}, {:.6}]{}",
            interval.confidence * 100.0,
            interval.kind,
            match op {
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                _ => "?",
            },
            rhs,
            est,
            lo,
            hi,
            if interval.sufficient {
                ""
            } else {
                " (insufficient samples)"
            }
        )))
    };
    match op {
        BinOp::Lt => {
            if hi < rhs {
                Ok(true)
            } else if lo >= rhs {
                Ok(false)
            } else {
                inconclusive()
            }
        }
        BinOp::Le => {
            if hi <= rhs {
                Ok(true)
            } else if lo > rhs {
                Ok(false)
            } else {
                inconclusive()
            }
        }
        BinOp::Gt => {
            if lo > rhs {
                Ok(true)
            } else if hi <= rhs {
                Ok(false)
            } else {
                inconclusive()
            }
        }
        BinOp::Ge => {
            if lo >= rhs {
                Ok(true)
            } else if hi < rhs {
                Ok(false)
            } else {
                inconclusive()
            }
        }
        BinOp::Eq => Ok((est - rhs).abs() <= 1e-12),
        BinOp::Ne => Ok((est - rhs).abs() > 1e-12),
        _ => unreachable!(),
    }
}

pub(crate) fn eval_bin_cmp(op: BinOp, lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    if let Some(li) = dist::statistical_interval(lv) {
        if let Some(ri) = dist::statistical_interval(rv) {
            return Ok(Value::Bool(match op {
                BinOp::Eq => (li.estimate - ri.estimate).abs() <= 1e-12,
                BinOp::Ne => (li.estimate - ri.estimate).abs() > 1e-12,
                _ => return compare_stat_to_number(op, &li, ri.estimate).map(Value::Bool),
            }));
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
