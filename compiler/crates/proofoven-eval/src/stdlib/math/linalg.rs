use super::gf::{
    coerce_to_gf, extract_gf_desc, extract_mod_ring_desc, gf_inv_poly, gf_mul_poly,
    make_gf_field, make_mod_ring,
};
use super::number_theory::{mod_inv_big, mod_norm, require_positive_modulus};
use crate::stdlib::{bigint_to_value, value_to_bigint};
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::{One, Zero};

const ADJUGATE_FALLBACK_MAX_DIM: usize = 10;

#[derive(Debug, Clone)]
pub(super) enum MatrixDomain {
    Plain,
    Gf { deg: u8, poly: u64 },
    Mod(BigInt),
}

pub(super) struct RectMatrix {
    pub rows: usize,
    pub cols: usize,
    pub cells: Vec<Value>,
    pub field_hint: Option<Value>,
    pub was_matrix: bool,
}

pub(super) fn validate_matrix_rect(v: &Value, ctx: &str) -> Result<RectMatrix, String> {
    match v {
        Value::Matrix {
            field,
            rows,
            cols,
            data,
        } => {
            let expected = rows
                .checked_mul(*cols)
                .ok_or_else(|| format!("{ctx}: matrix dimensions overflow ({rows}x{cols})"))?;
            if data.len() != expected {
                return Err(format!(
                    "{ctx}: malformed matrix data length {} != {rows}*{cols}",
                    data.len()
                ));
            }
            Ok(RectMatrix {
                rows: *rows,
                cols: *cols,
                cells: data.clone(),
                field_hint: field.as_deref().cloned(),
                was_matrix: true,
            })
        }
        Value::List(rs) => {
            let rows = rs.len();
            if rows == 0 {
                return Ok(RectMatrix {
                    rows: 0,
                    cols: 0,
                    cells: Vec::new(),
                    field_hint: None,
                    was_matrix: false,
                });
            }
            let first = match &rs[0] {
                Value::List(xs) => xs,
                other => {
                    return Err(format!(
                        "{ctx}: matrix row must be List, got {}",
                        other.type_name()
                    ));
                }
            };
            let cols = first.len();
            let total = rows
                .checked_mul(cols)
                .ok_or_else(|| format!("{ctx}: matrix dimensions overflow ({rows}x{cols})"))?;
            let mut cells = Vec::with_capacity(total);
            for (r, rv) in rs.iter().enumerate() {
                let Value::List(xs) = rv else {
                    return Err(format!(
                        "{ctx}: matrix row {r} must be List, got {}",
                        rv.type_name()
                    ));
                };
                if xs.len() != cols {
                    return Err(format!(
                        "{ctx}: ragged matrix (row 0 has {cols} cols, row {r} has {})",
                        xs.len()
                    ));
                }
                cells.extend(xs.iter().cloned());
            }
            Ok(RectMatrix {
                rows,
                cols,
                cells,
                field_hint: None,
                was_matrix: false,
            })
        }
        other => Err(format!(
            "{ctx}: expected Matrix or 2D List, got {}",
            other.type_name()
        )),
    }
}

pub(super) fn merge_matrix_domains(
    a: &MatrixDomain,
    b: &MatrixDomain,
    ctx: &str,
) -> Result<MatrixDomain, String> {
    match (a, b) {
        (MatrixDomain::Plain, other) | (other, MatrixDomain::Plain) => Ok(other.clone()),
        (
            MatrixDomain::Gf { deg: d1, poly: p1 },
            MatrixDomain::Gf { deg: d2, poly: p2 },
        ) => {
            if d1 != d2 || p1 != p2 {
                return Err(format!(
                    "{ctx}: incompatible GF fields: GF(2^{d1}, 0x{p1:x}) vs GF(2^{d2}, 0x{p2:x})"
                ));
            }
            Ok(MatrixDomain::Gf {
                deg: *d1,
                poly: *p1,
            })
        }
        (MatrixDomain::Mod(m1), MatrixDomain::Mod(m2)) => {
            if m1 != m2 {
                return Err(format!(
                    "{ctx}: incompatible Z(n) moduli: Z({m1}) vs Z({m2})"
                ));
            }
            Ok(MatrixDomain::Mod(m1.clone()))
        }
        _ => Err(format!(
            "{ctx}: incompatible matrix domains (cannot mix GF(2^n) and Z(q))"
        )),
    }
}

pub(super) fn resolve_matrix_domain(
    field_hint: Option<&Value>,
    cells: &[Value],
    ctx: &str,
) -> Result<MatrixDomain, String> {
    let mut dom = MatrixDomain::Plain;
    if let Some(fd) = field_hint {
        if let Some((deg, poly)) = extract_gf_desc(fd) {
            if deg == 0 || deg > 64 {
                return Err(format!("{ctx}: GF(2^n) supports 1 <= n <= 64, got n = {deg}"));
            }
            dom = MatrixDomain::Gf { deg, poly };
        } else if let Some(modulus) = extract_mod_ring_desc(fd) {
            require_positive_modulus(&modulus)?;
            dom = MatrixDomain::Mod(modulus);
        }
    }
    for cell in cells {
        let cell_dom = match cell {
            Value::GfElem { deg, poly, .. } => {
                if *deg == 0 || *deg > 64 {
                    return Err(format!("{ctx}: GF(2^n) supports 1 <= n <= 64, got n = {deg}"));
                }
                MatrixDomain::Gf {
                    deg: *deg,
                    poly: *poly,
                }
            }
            Value::ModInt { modulus, .. } => {
                require_positive_modulus(modulus)?;
                MatrixDomain::Mod(modulus.clone())
            }
            _ => continue,
        };
        dom = merge_matrix_domains(&dom, &cell_dom, ctx)?;
    }
    Ok(dom)
}

pub(super) fn cells_to_gf(cells: &[Value], deg: u8, poly: u64) -> Result<Vec<u64>, String> {
    let mut out = Vec::with_capacity(cells.len());
    for cell in cells {
        match coerce_to_gf(cell, deg, poly)? {
            Value::GfElem { val, .. } => out.push(val),
            _ => return Err("internal error: expected GfElem after coercion".to_string()),
        }
    }
    Ok(out)
}

pub(super) fn cells_to_big(
    cells: &[Value],
    rows: usize,
    cols: usize,
) -> Result<Vec<Vec<BigInt>>, String> {
    let mut out = Vec::with_capacity(rows);
    for r in 0..rows {
        let mut row = Vec::with_capacity(cols);
        for c in 0..cols {
            row.push(value_to_bigint(&cells[r * cols + c])?);
        }
        out.push(row);
    }
    Ok(out)
}

pub fn transpose_value(v: &Value) -> Result<Value, String> {
    if let Value::Matrix {
        field,
        rows,
        cols,
        data,
    } = v
    {
        let expected = rows
            .checked_mul(*cols)
            .ok_or_else(|| format!("transpose: matrix dimensions overflow ({rows}x{cols})"))?;
        if data.len() != expected {
            return Err(format!(
                "transpose: malformed matrix data length {} != {rows}*{cols}",
                data.len()
            ));
        }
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

#[allow(dead_code)]
pub(super) fn read_matrix_big(v: &Value) -> Result<Vec<Vec<BigInt>>, String> {
    let rect = validate_matrix_rect(v, "matrix")?;
    cells_to_big(&rect.cells, rect.rows, rect.cols)
}

pub(super) fn mat_mul_gf(
    a: &[u64],
    b: &[u64],
    rows: usize,
    inner: usize,
    cols: usize,
    deg: u8,
    poly: u64,
) -> Vec<u64> {
    let mut out = vec![0u64; rows * cols];
    for i in 0..rows {
        for k in 0..inner {
            let aik = a[i * inner + k];
            if aik == 0 {
                continue;
            }
            for j in 0..cols {
                out[i * cols + j] ^= gf_mul_poly(aik, b[k * cols + j], deg, poly);
            }
        }
    }
    out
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

pub(super) fn rref_gf(
    mut m: Vec<Vec<u64>>,
    deg: u8,
    poly: u64,
) -> Result<(Vec<Vec<u64>>, u64), String> {
    let rows = m.len();
    if rows == 0 {
        return Ok((m, 1));
    }
    let cols = m[0].len();
    let mut det = 1u64;
    let mut pivot_row = 0usize;
    for col in 0..cols {
        if pivot_row >= rows {
            break;
        }
        let Some(pr) = (pivot_row..rows).find(|&r| m[r][col] != 0) else {
            if col < rows {
                det = 0;
            }
            continue;
        };
        if pr != pivot_row {
            m.swap(pr, pivot_row);
        }
        let pv = m[pivot_row][col];
        det = gf_mul_poly(det, pv, deg, poly);
        let pv_inv = gf_inv_poly(pv, deg, poly)?;
        for c in 0..cols {
            m[pivot_row][c] = gf_mul_poly(m[pivot_row][c], pv_inv, deg, poly);
        }
        for r in 0..rows {
            if r != pivot_row && m[r][col] != 0 {
                let factor = m[r][col];
                for c in 0..cols {
                    let prod = gf_mul_poly(factor, m[pivot_row][c], deg, poly);
                    m[r][c] ^= prod;
                }
            }
        }
        pivot_row += 1;
    }
    if pivot_row < rows {
        det = 0;
    }
    Ok((m, det))
}

pub(super) fn inv_gf(cells: &[u64], n: usize, deg: u8, poly: u64) -> Result<Vec<u64>, String> {
    let mut aug = vec![vec![0u64; 2 * n]; n];
    for r in 0..n {
        aug[r][..n].copy_from_slice(&cells[r * n..(r + 1) * n]);
        aug[r][n + r] = 1;
    }
    let (reduced, det) = rref_gf(aug, deg, poly)?;
    if det == 0 {
        return Err(format!("matrix is singular over GF(2^{deg})"));
    }
    let mut out = Vec::with_capacity(n * n);
    for row in &reduced {
        out.extend_from_slice(&row[n..2 * n]);
    }
    Ok(out)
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

pub(super) fn matrix_gf_to_value(
    data: Vec<u64>,
    rows: usize,
    cols: usize,
    deg: u8,
    poly: u64,
) -> Value {
    Value::Matrix {
        field: Some(Box::new(make_gf_field(deg, poly))),
        rows,
        cols,
        data: data
            .into_iter()
            .map(|val| Value::GfElem { val, deg, poly })
            .collect(),
    }
}

pub(super) fn matrix_mod_to_value(rows_big: Vec<Vec<BigInt>>, modulus: &BigInt) -> Value {
    let rows = rows_big.len();
    let cols = rows_big.first().map_or(0, Vec::len);
    let mut data = Vec::with_capacity(rows * cols);
    for row in rows_big {
        for v in row {
            data.push(Value::ModInt {
                val: mod_norm(&v, modulus),
                modulus: modulus.clone(),
            });
        }
    }
    Value::Matrix {
        field: Some(Box::new(make_mod_ring(modulus.clone()))),
        rows,
        cols,
        data,
    }
}

pub(super) fn matrix_plain_to_value(
    rows_big: Vec<Vec<BigInt>>,
    rows: usize,
    cols: usize,
    as_matrix: bool,
) -> Value {
    if !as_matrix {
        return matrix_big_to_value(rows_big);
    }
    let mut data = Vec::with_capacity(rows * cols);
    for row in rows_big {
        for v in row {
            data.push(bigint_to_value(v));
        }
    }
    Value::Matrix {
        field: None,
        rows,
        cols,
        data,
    }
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
    if rows == 0 {
        return Ok(Vec::new());
    }
    let inner = a[0].len();
    if a.iter().any(|r| r.len() != inner) {
        return Err("mat_mul: ragged left matrix".to_string());
    }
    if b.len() != inner {
        return Err(format!(
            "mat_mul shape mismatch: {rows}x{inner} * {}x...",
            b.len()
        ));
    }
    let cols = b.first().map_or(0, Vec::len);
    if b.iter().any(|r| r.len() != cols) {
        return Err("mat_mul: ragged right matrix".to_string());
    }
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

pub(super) fn rref_mod(
    mut m: Vec<Vec<BigInt>>,
    p: &BigInt,
) -> Result<(Vec<Vec<BigInt>>, BigInt), String> {
    require_positive_modulus(p)?;
    let rows = m.len();
    if rows == 0 {
        return Ok((m, BigInt::one()));
    }
    let cols = m[0].len();
    if m.iter().any(|r| r.len() != cols) {
        return Err("rref: ragged matrix".to_string());
    }
    for row in &mut m {
        for cell in row {
            *cell = mod_norm(cell, p);
        }
    }
    let mut det = BigInt::one();
    let mut pivot_row = 0usize;
    for col in 0..cols {
        if pivot_row >= rows {
            break;
        }
        let mut chosen: Option<(usize, BigInt)> = None;
        let mut saw_nonzero = false;
        for (r, row) in m.iter().enumerate().skip(pivot_row) {
            if !row[col].is_zero() {
                saw_nonzero = true;
                if let Ok(inv) = mod_inv_big(&row[col], p) {
                    chosen = Some((r, inv));
                    break;
                }
            }
        }
        let Some((pr, pv_inv)) = chosen else {
            if !saw_nonzero {
                if col < rows {
                    det = BigInt::zero();
                }
                continue;
            }
            return Err(format!(
                "matrix has non-invertible pivot modulo {p} in column {col}"
            ));
        };
        if pr != pivot_row {
            m.swap(pr, pivot_row);
            det = mod_norm(&(-det), p);
        }
        let pv = m[pivot_row][col].clone();
        det = mod_norm(&(det * &pv), p);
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

fn minor_matrix(m: &[Vec<BigInt>], skip_row: usize, skip_col: usize) -> Vec<Vec<BigInt>> {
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

pub(super) fn inv_mod_big(m: &[Vec<BigInt>], p: &BigInt) -> Result<Vec<Vec<BigInt>>, String> {
    require_positive_modulus(p)?;
    let n = m.len();
    if n == 0 || m.iter().any(|r| r.len() != n) {
        return Err("inv requires a non-empty square matrix".to_string());
    }
    let mut aug = Vec::with_capacity(n);
    for (i, row) in m.iter().enumerate() {
        let mut r = Vec::with_capacity(2 * n);
        r.extend(row.iter().map(|v| mod_norm(v, p)));
        r.resize(2 * n, BigInt::zero());
        r[n + i] = mod_norm(&BigInt::one(), p);
        aug.push(r);
    }
    let mut pivot_row = 0usize;
    let mut missing_unit_pivot = false;
    for col in 0..n {
        let mut chosen: Option<(usize, BigInt)> = None;
        for (r, row) in aug.iter().enumerate().skip(pivot_row) {
            if let Ok(inv_p) = mod_inv_big(&row[col], p) {
                chosen = Some((r, inv_p));
                break;
            }
        }
        let Some((pr, pv_inv)) = chosen else {
            missing_unit_pivot = true;
            break;
        };
        aug.swap(pivot_row, pr);
        for c in 0..(2 * n) {
            aug[pivot_row][c] = mod_norm(&(&aug[pivot_row][c] * &pv_inv), p);
        }
        for r in 0..n {
            if r != pivot_row && !aug[r][col].is_zero() {
                let factor = aug[r][col].clone();
                for c in 0..(2 * n) {
                    let sub = &factor * &aug[pivot_row][c];
                    aug[r][c] = mod_norm(&(&aug[r][c] - sub), p);
                }
            }
        }
        pivot_row += 1;
    }
    if !missing_unit_pivot {
        return Ok(aug.into_iter().map(|r| r[n..2 * n].to_vec()).collect());
    }
    // Composite-ring fallback: e.g. [[2, 3], [3, 2]] mod 6 has det = 1 (invertible)
    // despite having no unit entry in column 0.
    let d = mod_norm(&det_exact_big(m.to_vec()), p);
    let d_inv = mod_inv_big(&d, p)
        .map_err(|_| format!("matrix is singular modulo {p} (det={d} is not invertible)"))?;
    if n > ADJUGATE_FALLBACK_MAX_DIM {
        return Err(format!(
            "matrix has no unit pivot modulo {p} (size {n} exceeds adjugate fallback limit {ADJUGATE_FALLBACK_MAX_DIM})"
        ));
    }
    let mut inv = vec![vec![BigInt::zero(); n]; n];
    for i in 0..n {
        for j in 0..n {
            let cof = if n == 1 {
                BigInt::one()
            } else {
                let sub = minor_matrix(m, i, j);
                let det_ij = det_exact_big(sub);
                if (i + j) % 2 == 1 {
                    -det_ij
                } else {
                    det_ij
                }
            };
            inv[j][i] = mod_norm(&(cof * &d_inv), p);
        }
    }
    Ok(inv)
}
