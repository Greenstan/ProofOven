use super::number_theory::{mod_inv_big, mod_norm, require_positive_modulus};
use crate::stdlib::value_to_bigint;
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::{One, Zero};

pub fn poly_eval_mod(coeffs: &[BigInt], x: &BigInt, p: &BigInt) -> BigInt {
    let mut acc = BigInt::zero();
    for c in coeffs.iter().rev() {
        acc = mod_norm(&(&acc * x + c), p);
    }
    acc
}

/// Returns the Lagrange interpolating polynomial coefficients (ascending degree) mod `p`.
pub fn lagrange_interp_coeffs(points: &[(BigInt, BigInt)], p: &BigInt) -> Result<Vec<BigInt>, String> {
    require_positive_modulus(p)?;
    let k = points.len();
    if k == 0 {
        return Ok(vec![BigInt::zero()]);
    }
    let mut result = vec![BigInt::zero(); k];
    for i in 0..k {
        let (ref xi, ref yi) = points[i];
        let mut basis = vec![BigInt::one()];
        let mut denom = BigInt::one();
        for j in 0..k {
            if i == j {
                continue;
            }
            let xj = &points[j].0;
            let mut next = vec![BigInt::zero(); basis.len() + 1];
            for (d, coeff) in basis.iter().enumerate() {
                next[d] = mod_norm(&(&next[d] - coeff * xj), p);
                next[d + 1] = mod_norm(&(&next[d + 1] + coeff), p);
            }
            basis = next;
            denom = mod_norm(&(denom * (xi - xj)), p);
        }
        let scale = mod_norm(&(yi * mod_inv_big(&denom, p)?), p);
        for (d, coeff) in basis.iter().enumerate() {
            result[d] = mod_norm(&(&result[d] + coeff * &scale), p);
        }
    }
    Ok(result)
}

pub fn lagrange_interp_at(points: &[(BigInt, BigInt)], x: &BigInt, p: &BigInt) -> Result<BigInt, String> {
    require_positive_modulus(p)?;
    let mut total = BigInt::zero();
    for i in 0..points.len() {
        let (ref xi, ref yi) = points[i];
        let mut num = BigInt::one();
        let mut den = BigInt::one();
        for j in 0..points.len() {
            if i == j {
                continue;
            }
            let xj = &points[j].0;
            num = mod_norm(&(num * (x - xj)), p);
            den = mod_norm(&(den * (xi - xj)), p);
        }
        let li = mod_norm(&(num * mod_inv_big(&den, p)?), p);
        total = mod_norm(&(total + yi * li), p);
    }
    Ok(total)
}

pub(super) fn parse_points_arg(v: &Value) -> Result<Vec<(BigInt, BigInt)>, String> {
    let xs = match v {
        Value::List(xs) => xs,
        other => return Err(format!("lagrange_interp expects list of (x, y) pairs, got {}", other.type_name())),
    };
    let mut pts = Vec::with_capacity(xs.len());
    for item in xs {
        match item {
            Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                pts.push((value_to_bigint(&t[0])?, value_to_bigint(&t[1])?));
            }
            other => return Err(format!("expected (x, y) pair, got {}", other.to_display_string())),
        }
    }
    Ok(pts)
}
