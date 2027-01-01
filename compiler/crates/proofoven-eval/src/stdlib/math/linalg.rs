use super::gf::{gf_inv_poly, gf_mul_poly};
use super::number_theory::{mod_inv_big, mod_norm, require_positive_modulus};
use crate::stdlib::{bigint_to_value, value_to_bigint};
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::{One, Zero};

pub fn transpose_value(v: &Value) -> Result<Value, String> {
    if let Value::Matrix {
        field,
        rows,
        cols,
        data,
    } = v
    {
        let mut out = Vec::with_capacity(data.len());
        for c in 0..*cols {
            for r in 0..*rows {
                out.push(data[r * cols + c].clone());
            }
        }
        return Ok(Value::Matrix {
            field: field.clone(),
            rows: *cols,
            cols: *rows,
            data: out,
        });
    }
    let rows = match v {
        Value::List(rs) => rs,
        other => {
            return Err(format!(
                "transpose expects Matrix (or List of Lists), got {}",
                other.type_name()
            ))
        }
    };
    if rows.is_empty() {
        return Ok(Value::List(Vec::new()));
    }
    let row_vecs: Vec<&Vec<Value>> = rows
        .iter()
        .map(|r| match r {
            Value::List(xs) => Ok(xs),
            other => Err(format!("transpose row must be List, got {}", other.type_name())),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let cols = row_vecs[0].len();
    for rv in &row_vecs {
        if rv.len() != cols {
            return Err("transpose requires rectangular matrix".to_string());
        }
    }
    let mut out = Vec::with_capacity(cols);
    for c in 0..cols {
        let mut col_vec = Vec::with_capacity(row_vecs.len());
        for rv in &row_vecs {
            col_vec.push(rv[c].clone());
        }
        out.push(Value::List(col_vec));
    }
    Ok(Value::List(out))
}

pub(super) fn read_matrix_big(v: &Value) -> Result<Vec<Vec<BigInt>>, String> {
    if let Value::Matrix {
        rows, cols, data, ..
    } = v
    {
        let mut out = Vec::with_capacity(*rows);
        for r in 0..*rows {
            let mut row = Vec::with_capacity(*cols);
            for c in 0..*cols {
                row.push(value_to_bigint(&data[r * cols + c])?);
            }
            out.push(row);
        }
        return Ok(out);
    }
    let rows = match v {
        Value::List(rs) => rs,
        other => return Err(format!("expected matrix, got {}", other.type_name())),
    };
    let mut out = Vec::with_capacity(rows.len());
    for r in rows {
        match r {
            Value::List(xs) => {
                let mut row = Vec::with_capacity(xs.len());
                for x in xs {
                    row.push(value_to_bigint(x)?);
                }
                out.push(row);
            }
            other => return Err(format!("matrix row must be List, got {}", other.type_name())),
        }
    }
    Ok(out)
}

pub(super) fn det_gf(mut m: Vec<Vec<u64>>, deg: u8, poly: u64) -> Result<u64, String> {
    let n = m.len();
    if n == 0 {
        return Ok(1);
    }
    let mut det = 1u64;
    for col in 0..n {
        let Some(pr) = (col..n).find(|&r| m[r][col] != 0) else {
            return Ok(0);
        };
        if pr != col {
            m.swap(pr, col);
        }
        let pv = m[col][col];
        det = gf_mul_poly(det, pv, deg, poly);
        let pv_inv = gf_inv_poly(pv, deg, poly)?;
        for r in (col + 1)..n {
            if m[r][col] != 0 {
                let factor = gf_mul_poly(m[r][col], pv_inv, deg, poly);
                for c in col..n {
                    m[r][c] ^= gf_mul_poly(factor, m[col][c], deg, poly);
                }
            }
        }
    }
    Ok(det)
}

pub(super) fn det_exact_big(mut m: Vec<Vec<BigInt>>) -> BigInt {
    let n = m.len();
    if n == 0 {
        return BigInt::one();
    }
    let mut sign: i8 = 1;
    let mut prev_pivot = BigInt::one();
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

pub(super) fn matrix_big_to_value(m: Vec<Vec<BigInt>>) -> Value {
    Value::List(
        m.into_iter()
            .map(|r| Value::List(r.into_iter().map(bigint_to_value).collect()))
            .collect(),
    )
}

pub(super) fn mat_mul_big(
    a: &[Vec<BigInt>],
    b: &[Vec<BigInt>],
    modulus: Option<&BigInt>,
) -> Result<Vec<Vec<BigInt>>, String> {
    if let Some(p) = modulus {
        require_positive_modulus(p)?;
    }
    let rows = a.len();
    if rows == 0 || b.is_empty() {
        return Ok(Vec::new());
    }
    let inner = a[0].len();
    if b.len() != inner {
        return Err(format!("mat_mul shape mismatch: {rows}x{inner} * {}x...", b.len()));
    }
    let cols = b[0].len();
    let mut out = vec![vec![BigInt::zero(); cols]; rows];
    for i in 0..rows {
        for k in 0..inner {
            for j in 0..cols {
                out[i][j] += &a[i][k] * &b[k][j];
                if let Some(p) = modulus {
                    out[i][j] = mod_norm(&out[i][j], p);
                }
            }
        }
    }
    Ok(out)
}

pub(super) fn rref_mod(mut m: Vec<Vec<BigInt>>, p: &BigInt) -> Result<(Vec<Vec<BigInt>>, BigInt), String> {
    require_positive_modulus(p)?;
    let rows = m.len();
    if rows == 0 {
        return Ok((m, BigInt::one()));
    }
    let cols = m[0].len();
    for r in 0..rows {
        for c in 0..cols {
            m[r][c] = mod_norm(&m[r][c], p);
        }
    }
    let mut det = BigInt::one();
    let mut pivot_row = 0usize;
    for col in 0..cols {
        if pivot_row >= rows {
            break;
        }
        let mut found = None;
        for r in pivot_row..rows {
            if !m[r][col].is_zero() {
                found = Some(r);
                break;
            }
        }
        let Some(pr) = found else {
            if col < rows {
                det = BigInt::zero();
            }
            continue;
        };
        if pr != pivot_row {
            m.swap(pr, pivot_row);
            det = mod_norm(&(-det), p);
        }
        let pv = m[pivot_row][col].clone();
        det = mod_norm(&(det * &pv), p);
        let pv_inv = mod_inv_big(&pv, p)?;
        for c in 0..cols {
            m[pivot_row][c] = mod_norm(&(&m[pivot_row][c] * &pv_inv), p);
        }
        for r in 0..rows {
            if r != pivot_row && !m[r][col].is_zero() {
                let factor = m[r][col].clone();
                for c in 0..cols {
                    let sub = &factor * &m[pivot_row][c];
                    m[r][c] = mod_norm(&(&m[r][c] - sub), p);
                }
            }
        }
        pivot_row += 1;
    }
    if pivot_row < rows {
        det = BigInt::zero();
    }
    Ok((m, det))
}
