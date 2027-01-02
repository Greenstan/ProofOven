use super::ops_arith::{coerce_gf_pair, coerce_mod_pair, reject_non_numeric_arith};
use super::types::ControlFlow;
use crate::stdlib::{bigint_to_value, crypto, math, value_to_bigint, value_to_f64};
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};

#[inline(never)]
pub(crate) fn eval_bin_div(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_non_numeric_arith("/", lv, rv)?;
    if matches!(lv, Value::GfElem { .. }) || matches!(rv, Value::GfElem { .. }) {
        let (a, b, deg, poly) = coerce_gf_pair(lv, rv)?;
        let b_inv = math::gf_inv_poly(b, deg, poly).map_err(ControlFlow::Error)?;
        return Ok(Value::GfElem {
            val: math::gf_mul_poly(a, b_inv, deg, poly),
            deg,
            poly,
        });
    }
    if matches!(lv, Value::ModInt { .. }) || matches!(rv, Value::ModInt { .. }) {
        let (a, b, m) = coerce_mod_pair(lv, rv)?;
        let b_inv = math::mod_inv_big(&b, &m).map_err(ControlFlow::Error)?;
        return Ok(Value::ModInt {
            val: math::mod_norm(&(a * b_inv), &m),
            modulus: m,
        });
    }
    match (lv, rv) {
        (Value::Float(_), _) | (_, Value::Float(_)) => {
            let d = value_to_f64(rv).map_err(ControlFlow::Error)?;
            if d == 0.0 {
                return Err(ControlFlow::Error("division by zero".to_string()));
            }
            Ok(Value::Float(value_to_f64(lv).map_err(ControlFlow::Error)? / d))
        }
        (Value::Int(a), Value::Int(b)) => {
            if *b == 0 {
                return Err(ControlFlow::Error("division by zero".to_string()));
            }
            // EVL-09: floor division, paired with floored modulo.
            // EVL-02: Avoid panic on `i128::MIN / -1` by promoting to BigInt on overflow.
            let (q, r) = match (a.checked_div(*b), a.checked_rem(*b)) {
                (Some(q), Some(r)) => (BigInt::from(q), BigInt::from(r)),
                _ => {
                    let ba = BigInt::from(*a);
                    let bb = BigInt::from(*b);
                    (&ba / &bb, &ba % &bb)
                }
            };
            let mut q_floor = q;
            if !r.is_zero() && (r.is_negative() != b.is_negative()) {
                q_floor -= BigInt::from(1u8);
            }
            Ok(bigint_to_value(q_floor))
        }
        _ => {
            let a = value_to_bigint(lv).map_err(ControlFlow::Error)?;
            let b = value_to_bigint(rv).map_err(ControlFlow::Error)?;
            if b.is_zero() {
                return Err(ControlFlow::Error("division by zero".to_string()));
            }
            let r = floor_mod_big(&a, &b);
            Ok(bigint_to_value((a - r) / b))
        }
    }
}

fn floor_mod_big(a: &BigInt, b: &BigInt) -> BigInt {
    let r = a % b;
    if !r.is_zero() && (r.is_negative() != b.is_negative()) {
        r + b
    } else {
        r
    }
}

#[inline(never)]
pub(crate) fn eval_bin_mod(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_non_numeric_arith("%", lv, rv)?;
    match (lv, rv) {
        (Value::Int(a), Value::Int(b)) => {
            if *b == 0 {
                return Err(ControlFlow::Error("modulo by zero".to_string()));
            }
            // EVL-09: floored modulo (same sign as divisor), paired with floor division.
            let r = match a.checked_rem(*b) {
                Some(r) => BigInt::from(r),
                None => BigInt::from(*a) % BigInt::from(*b),
            };
            let r_floor = if !r.is_zero() && (r.is_negative() != b.is_negative()) {
                r + BigInt::from(*b)
            } else {
                r
            };
            Ok(bigint_to_value(r_floor))
        }
        _ => {
            let a = value_to_bigint(lv).map_err(ControlFlow::Error)?;
            let b = value_to_bigint(rv).map_err(ControlFlow::Error)?;
            if b.is_zero() {
                return Err(ControlFlow::Error("modulo by zero".to_string()));
            }
            Ok(bigint_to_value(floor_mod_big(&a, &b)))
        }
    }
}

enum InvDomain {
    Plain,
    Gf { deg: u8, poly: u64 },
    Mod(BigInt),
}

fn resolve_inv_domain(
    field: Option<&Value>,
    data: &[Value],
) -> Result<InvDomain, ControlFlow> {
    let mut dom = InvDomain::Plain;
    let merge = |cur: InvDomain, next: InvDomain| -> Result<InvDomain, ControlFlow> {
        match (cur, next) {
            (InvDomain::Plain, other) | (other, InvDomain::Plain) => Ok(other),
            (
                InvDomain::Gf { deg: d1, poly: p1 },
                InvDomain::Gf { deg: d2, poly: p2 },
            ) => {
                if d1 != d2 || p1 != p2 {
                    return Err(ControlFlow::Error(format!(
                        "matrix inverse: incompatible GF fields: GF(2^{d1}, 0x{p1:x}) vs GF(2^{d2}, 0x{p2:x})"
                    )));
                }
                Ok(InvDomain::Gf { deg: d1, poly: p1 })
            }
            (InvDomain::Mod(m1), InvDomain::Mod(m2)) => {
                if m1 != m2 {
                    return Err(ControlFlow::Error(format!(
                        "matrix inverse: incompatible Z(n) moduli: Z({m1}) vs Z({m2})"
                    )));
                }
                Ok(InvDomain::Mod(m1))
            }
            _ => Err(ControlFlow::Error(
                "matrix inverse: incompatible matrix domains (cannot mix GF(2^n) and Z(q))"
                    .to_string(),
            )),
        }
    };
    if let Some(fd) = field {
        if let Some((deg, poly)) = math::extract_gf_desc(fd) {
            if deg == 0 || deg > 64 {
                return Err(ControlFlow::Error(format!(
                    "matrix inverse: GF(2^n) supports 1 <= n <= 64, got n = {deg}"
                )));
            }
            dom = merge(dom, InvDomain::Gf { deg, poly })?;
        } else if let Some(modulus) = math::extract_mod_ring_desc(fd) {
            if !modulus.is_positive() {
                return Err(ControlFlow::Error(format!(
                    "matrix inverse requires a positive modulus, got {modulus}"
                )));
            }
            dom = merge(dom, InvDomain::Mod(modulus))?;
        }
    }
    for cell in data {
        let cell_dom = match cell {
            Value::GfElem { deg, poly, .. } => {
                if *deg == 0 || *deg > 64 {
                    return Err(ControlFlow::Error(format!(
                        "matrix inverse: GF(2^n) supports 1 <= n <= 64, got n = {deg}"
                    )));
                }
                InvDomain::Gf {
                    deg: *deg,
                    poly: *poly,
                }
            }
            Value::ModInt { modulus, .. } => {
                if !modulus.is_positive() {
                    return Err(ControlFlow::Error(format!(
                        "matrix inverse requires a positive modulus, got {modulus}"
                    )));
                }
                InvDomain::Mod(modulus.clone())
            }
            _ => continue,
        };
        dom = merge(dom, cell_dom)?;
    }
    Ok(dom)
}

fn det_exact_big(mut m: Vec<Vec<BigInt>>) -> BigInt {
    let n = m.len();
    if n == 0 {
        return BigInt::from(1u8);
    }
    let mut sign: i8 = 1;
    let mut prev_pivot = BigInt::from(1u8);
    for k in 0..n {
        if m[k][k].is_zero() {
            let Some(swap_row) = ((k + 1)..n).find(|&r| !m[r][k].is_zero()) else {
                return BigInt::zero();
            };
            m.swap(k, swap_row);
            sign = -sign;
        }
        let pivot = m[k][k].clone();
        for i in (k + 1)..n {
            for j in (k + 1)..n {
                let num = &m[i][j] * &pivot - &m[i][k] * &m[k][j];
                m[i][j] = num / &prev_pivot;
            }
        }
        prev_pivot = pivot;
    }
    if sign < 0 {
        -m[n - 1][n - 1].clone()
    } else {
        m[n - 1][n - 1].clone()
    }
}

fn minor_matrix_big(m: &[Vec<BigInt>], skip_row: usize, skip_col: usize) -> Vec<Vec<BigInt>> {
    let n = m.len();
    let mut out = Vec::with_capacity(n - 1);
    for (r, row) in m.iter().enumerate() {
        if r == skip_row {
            continue;
        }
        let mut new_row = Vec::with_capacity(n - 1);
        for (c, val) in row.iter().enumerate() {
            if c != skip_col {
                new_row.push(val.clone());
            }
        }
        out.push(new_row);
    }
    out
}

fn eval_matrix_inv(
    field: &Option<Box<Value>>,
    rows: usize,
    cols: usize,
    data: &[Value],
) -> Result<Value, ControlFlow> {
    if rows == 0 || rows != cols {
        return Err(ControlFlow::Error(format!(
            "matrix inverse requires a non-empty square matrix, got {rows}x{cols}"
        )));
    }
    let n = rows;
    match resolve_inv_domain(field.as_deref(), data)? {
        InvDomain::Gf { deg, poly } => {
            let mut aug = vec![vec![0u64; 2 * n]; n];
            for r in 0..n {
                for c in 0..n {
                    let coerced = math::coerce_to_gf(&data[r * n + c], deg, poly)
                        .map_err(ControlFlow::Error)?;
                    if let Value::GfElem { val, .. } = coerced {
                        aug[r][c] = val;
                    }
                }
                aug[r][n + r] = 1;
            }
            for col in 0..n {
                let Some(pivot_row) = (col..n).find(|&r| aug[r][col] != 0) else {
                    return Err(ControlFlow::Error(format!(
                        "matrix is singular over GF(2^{deg})"
                    )));
                };
                aug.swap(col, pivot_row);
                let inv_p =
                    math::gf_inv_poly(aug[col][col], deg, poly).map_err(ControlFlow::Error)?;
                for j in 0..(2 * n) {
                    aug[col][j] = math::gf_mul_poly(aug[col][j], inv_p, deg, poly);
                }
                for r in 0..n {
                    if r == col || aug[r][col] == 0 {
                        continue;
                    }
                    let factor = aug[r][col];
                    for j in 0..(2 * n) {
                        let prod = math::gf_mul_poly(factor, aug[col][j], deg, poly);
                        aug[r][j] ^= prod;
                    }
                }
            }
            let mut inv_data = Vec::with_capacity(n * n);
            for row in &aug {
                for &val in &row[n..2 * n] {
                    inv_data.push(Value::GfElem { val, deg, poly });
                }
            }
            return Ok(Value::Matrix {
                field: field
                    .clone()
                    .or_else(|| Some(Box::new(math::make_gf_field(deg, poly)))),
                rows: n,
                cols: n,
                data: inv_data,
            });
        }
        InvDomain::Mod(modulus) => {
            let one = BigInt::from(1u8);
            let mut orig = vec![vec![BigInt::zero(); n]; n];
            let mut aug = vec![vec![BigInt::zero(); 2 * n]; n];
            for r in 0..n {
                for c in 0..n {
                    let v = value_to_bigint(&data[r * n + c]).map_err(ControlFlow::Error)?;
                    let norm = math::mod_norm(&v, &modulus);
                    orig[r][c] = norm.clone();
                    aug[r][c] = norm;
                }
                aug[r][n + r] = math::mod_norm(&one, &modulus);
            }
            let mut missing_unit_pivot = false;
            for col in 0..n {
                let mut chosen: Option<(usize, BigInt)> = None;
                for r in col..n {
                    if let Ok(inv_p) = math::mod_inv_big(&aug[r][col], &modulus) {
                        chosen = Some((r, inv_p));
                        break;
                    }
                }
                let Some((pivot_row, inv_p)) = chosen else {
                    missing_unit_pivot = true;
                    break;
                };
                aug.swap(col, pivot_row);
                for j in 0..(2 * n) {
                    aug[col][j] = math::mod_norm(&(&aug[col][j] * &inv_p), &modulus);
                }
                for r in 0..n {
                    if r == col || aug[r][col].is_zero() {
                        continue;
                    }
                    let factor = aug[r][col].clone();
                    for j in 0..(2 * n) {
                        let sub = &aug[r][j] - &factor * &aug[col][j];
                        aug[r][j] = math::mod_norm(&sub, &modulus);
                    }
                }
            }
            let inv_rows: Vec<Vec<BigInt>> = if !missing_unit_pivot {
                aug.into_iter().map(|r| r[n..2 * n].to_vec()).collect()
            } else {
                const ADJUGATE_FALLBACK_MAX_DIM: usize = 10;
                let d = math::mod_norm(&det_exact_big(orig.clone()), &modulus);
                let d_inv = math::mod_inv_big(&d, &modulus).map_err(|_| {
                    ControlFlow::Error(format!(
                        "matrix is singular modulo {modulus} (det={d} is not invertible)"
                    ))
                })?;
                if n > ADJUGATE_FALLBACK_MAX_DIM {
                    return Err(ControlFlow::Error(format!(
                        "matrix has no unit pivot modulo {modulus} (size {n} exceeds adjugate fallback limit {ADJUGATE_FALLBACK_MAX_DIM})"
                    )));
                }
                let mut inv = vec![vec![BigInt::zero(); n]; n];
                for i in 0..n {
                    for j in 0..n {
                        let cof = if n == 1 {
                            one.clone()
                        } else {
                            let det_ij = det_exact_big(minor_matrix_big(&orig, i, j));
                            if (i + j) % 2 == 1 { -det_ij } else { det_ij }
                        };
                        inv[j][i] = math::mod_norm(&(cof * &d_inv), &modulus);
                    }
                }
                inv
            };
            let mut inv_data = Vec::with_capacity(n * n);
            for row in inv_rows {
                for val in row {
                    inv_data.push(Value::ModInt {
                        val,
                        modulus: modulus.clone(),
                    });
                }
            }
            return Ok(Value::Matrix {
                field: field
                    .clone()
                    .or_else(|| Some(Box::new(math::make_mod_ring(modulus)))),
                rows: n,
                cols: n,
                data: inv_data,
            });
        }
        InvDomain::Plain => {}
    }

    // Fallback for plain numeric matrices: Gauss-Jordan over f64 with partial pivoting.
    let mut aug = vec![vec![0.0_f64; 2 * n]; n];
    for r in 0..n {
        for c in 0..n {
            aug[r][c] = value_to_f64(&data[r * n + c]).map_err(ControlFlow::Error)?;
        }
        aug[r][n + r] = 1.0;
    }
    for col in 0..n {
        let mut best_row = col;
        let mut best_abs = aug[col][col].abs();
        for (r, row) in aug.iter().enumerate().skip(col + 1) {
            if row[col].abs() > best_abs {
                best_abs = row[col].abs();
                best_row = r;
            }
        }
        if best_abs <= 1e-12 {
            return Err(ControlFlow::Error("matrix is singular".to_string()));
        }
        aug.swap(col, best_row);
        let pivot = aug[col][col];
        for j in 0..(2 * n) {
            aug[col][j] /= pivot;
        }
        for r in 0..n {
            if r == col {
                continue;
            }
            let factor = aug[r][col];
            if factor == 0.0 {
                continue;
            }
            for j in 0..(2 * n) {
                aug[r][j] -= factor * aug[col][j];
            }
        }
    }
    let mut inv_data = Vec::with_capacity(n * n);
    for row in &aug {
        for &val in &row[n..2 * n] {
            inv_data.push(Value::Float(val));
        }
    }
    Ok(Value::Matrix {
        field: None,
        rows: n,
        cols: n,
        data: inv_data,
    })
}

#[inline(never)]
pub(super) fn eval_unary_inv(v: &Value) -> Result<Value, ControlFlow> {
    match v {
        Value::BuiltinFn(tag) => Ok(Value::BuiltinFn(format!("inv:{tag}"))),
        Value::Closure { .. } => Ok(Value::BuiltinFn("inv:<closure>".to_string())),
        Value::Matrix {
            field,
            rows,
            cols,
            data,
        } => eval_matrix_inv(field, *rows, *cols, data),
        other => eval_bin_pow(other, &Value::Int(-1)),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_pow(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_non_numeric_arith("^", lv, rv)?;
    if matches!(lv, Value::BuiltinFn(_) | Value::Closure { .. } | Value::Matrix { .. }) {
        let is_neg_one = match rv {
            Value::Int(-1) => true,
            Value::BigInt(b) => *b == BigInt::from(-1),
            _ => false,
        };
        if is_neg_one {
            return eval_unary_inv(lv);
        }
    }
    if crypto::is_ec_point(lv) {
        let exp = value_to_bigint(rv).map_err(ControlFlow::Error)?;
        return crypto::ec_scalar_mul(lv, &exp).map_err(ControlFlow::Error);
    }
    if let Value::GfElem { val, deg, poly } = lv {
        let exp = value_to_bigint(rv).map_err(ControlFlow::Error)?;
        let res = math::gf_pow_poly(*val, &exp, *deg, *poly).map_err(ControlFlow::Error)?;
        return Ok(Value::GfElem {
            val: res,
            deg: *deg,
            poly: *poly,
        });
    }
    if let Value::ModInt { val, modulus } = lv {
        let exp = value_to_bigint(rv).map_err(ControlFlow::Error)?;
        let res = math::mod_pow_big(val, &exp, modulus).map_err(ControlFlow::Error)?;
        return Ok(Value::ModInt {
            val: res,
            modulus: modulus.clone(),
        });
    }
    match (lv, rv) {
        (Value::Float(a), _) => Ok(Value::Float(a.powf(value_to_f64(rv).map_err(ControlFlow::Error)?))),
        (_, Value::Float(b)) => Ok(Value::Float(value_to_f64(lv).map_err(ControlFlow::Error)?.powf(*b))),
        _ => {
            let base = value_to_bigint(lv).map_err(ControlFlow::Error)?;
            let exp = value_to_bigint(rv).map_err(ControlFlow::Error)?;
            if exp.is_negative() {
                return Ok(Value::Float(base.to_f64().unwrap_or(0.0).powf(exp.to_f64().unwrap_or(0.0))));
            }
            let e_u32 = exp
                .to_u32()
                .ok_or_else(|| ControlFlow::Error("exponent too large for non-modular pow".to_string()))?;
            Ok(bigint_to_value(base.pow(e_u32)))
        }
    }
}
