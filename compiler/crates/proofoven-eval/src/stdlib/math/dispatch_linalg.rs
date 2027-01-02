use super::gf::{
    coerce_into_field_desc, extract_gf_desc, extract_mod_ring_desc, make_gf_field, make_mod_ring,
};
use super::linalg::{
    cells_to_big, cells_to_gf, det_exact_big, det_gf, inv_gf, inv_mod_big, mat_mul_big,
    mat_mul_gf, matrix_gf_to_value, matrix_mod_to_value, matrix_plain_to_value,
    merge_matrix_domains, resolve_matrix_domain, rref_gf, rref_mod, transpose_value,
    validate_matrix_rect, MatrixDomain,
};
use super::number_theory::{mod_norm, require_positive_modulus};
use super::seq_ops::is_callable_value;
use crate::eval::EvalSession;
use crate::stdlib::{bigint_to_value, default_field_prime, value_to_bigint};
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::One;

fn check_matrix_field_desc(fd: &Value, ctx: &str) -> Result<(), String> {
    if let Some((deg, _poly)) = extract_gf_desc(fd) {
        if deg == 0 || deg > 64 {
            return Err(format!("{ctx}: GF(2^n) supports 1 <= n <= 64, got n = {deg}"));
        }
    } else if let Some(modulus) = extract_mod_ring_desc(fd) {
        require_positive_modulus(&modulus)?;
    }
    Ok(())
}

fn coerce_matrix_cell(
    fd: &Value,
    cell: Value,
    session: &mut EvalSession,
) -> Result<Value, String> {
    if extract_gf_desc(fd).is_some() || extract_mod_ring_desc(fd).is_some() {
        coerce_into_field_desc(fd, &cell)
    } else {
        session.invoke_value(fd, vec![cell], Vec::new(), Vec::new())
    }
}

pub(super) fn call(
    name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        "Matrix" => (|| {
            let (field_desc, rows_val) = match pos_args.len() {
                1 => (None, &pos_args[0]),
                2 => (Some(pos_args[0].clone()), &pos_args[1]),
                _ => {
                    return Err(
                        "Matrix(rows) or Matrix(field, rows) expects 1 or 2 arguments".to_string()
                    );
                }
            };
            if let Some(fd) = &field_desc {
                check_matrix_field_desc(fd, "Matrix")?;
            }
            if let Value::Matrix {
                field: orig_field,
                rows,
                cols,
                data,
            } = rows_val
            {
                let expected = rows
                    .checked_mul(*cols)
                    .ok_or_else(|| format!("Matrix dimensions overflow ({rows}x{cols})"))?;
                if data.len() != expected {
                    return Err(format!(
                        "Matrix malformed data length {} != {rows}*{cols}",
                        data.len()
                    ));
                }
                if let Some(fd) = field_desc {
                    let mut coerced = Vec::with_capacity(data.len());
                    for cell in data {
                        coerced.push(coerce_matrix_cell(&fd, cell.clone(), session)?);
                    }
                    return Ok(Value::Matrix {
                        field: Some(Box::new(fd)),
                        rows: *rows,
                        cols: *cols,
                        data: coerced,
                    });
                }
                return Ok(Value::Matrix {
                    field: orig_field.clone(),
                    rows: *rows,
                    cols: *cols,
                    data: data.clone(),
                });
            }
            let row_list = match rows_val {
                Value::List(rs) => rs,
                other => {
                    return Err(format!(
                        "Matrix expects 2D list of rows, got {}",
                        other.type_name()
                    ));
                }
            };
            let rows = row_list.len();
            if rows == 0 {
                return Ok(Value::Matrix {
                    field: field_desc.map(Box::new),
                    rows: 0,
                    cols: 0,
                    data: Vec::new(),
                });
            }
            let first_len = match &row_list[0] {
                Value::List(xs) => xs.len(),
                Value::Bytes(bs) => bs.len(),
                other => {
                    return Err(format!(
                        "Matrix row must be a List or Bytes, got {}",
                        other.type_name()
                    ));
                }
            };
            let total = rows
                .checked_mul(first_len)
                .ok_or_else(|| format!("Matrix dimensions overflow ({rows}x{first_len})"))?;
            let mut data = Vec::with_capacity(total);
            for r in row_list {
                let cells: Vec<Value> = match r {
                    Value::List(xs) => xs.clone(),
                    Value::Bytes(bs) => bs.iter().map(|b| Value::Byte(*b)).collect(),
                    other => {
                        return Err(format!(
                            "Matrix row must be a List or Bytes, got {}",
                            other.type_name()
                        ));
                    }
                };
                if cells.len() != first_len {
                    return Err(format!(
                        "Matrix rows must have uniform length (expected {first_len}, got {})",
                        cells.len()
                    ));
                }
                for cell in cells {
                    let v = match &field_desc {
                        Some(fd) => coerce_matrix_cell(fd, cell, session)?,
                        None => cell,
                    };
                    data.push(v);
                }
            }
            Ok(Value::Matrix {
                field: field_desc.map(Box::new),
                rows,
                cols: first_len,
                data,
            })
        })(),
        "transpose" => transpose_value(match pos_args.first() {
            Some(v) => v,
            None => return Some(Err("transpose expects 1 argument".to_string())),
        }),
        "mat_mul" => (|| {
            if pos_args.len() < 2 {
                return Err("mat_mul(A, B, mod?) expects 2 or 3 arguments".to_string());
            }
            let a = validate_matrix_rect(&pos_args[0], "mat_mul")?;
            let b = validate_matrix_rect(&pos_args[1], "mat_mul")?;
            if a.cols != b.rows {
                return Err(format!(
                    "mat_mul shape mismatch: {}x{} * {}x{}",
                    a.rows, a.cols, b.rows, b.cols
                ));
            }
            let as_matrix = a.was_matrix || b.was_matrix;
            let da = resolve_matrix_domain(a.field_hint.as_ref(), &a.cells, "mat_mul")?;
            let db = resolve_matrix_domain(b.field_hint.as_ref(), &b.cells, "mat_mul")?;
            let dom = merge_matrix_domains(&da, &db, "mat_mul")?;

            if let Some(p_arg) = pos_args.get(2) {
                let p = value_to_bigint(p_arg)?;
                require_positive_modulus(&p)?;
                if matches!(dom, MatrixDomain::Gf { .. }) {
                    return Err(
                        "mat_mul: cannot pass an integer modulus for GF(2^n) matrices".to_string(),
                    );
                }
                if a.rows == 0 {
                    return Ok(if as_matrix {
                        Value::Matrix {
                            field: Some(Box::new(make_mod_ring(p))),
                            rows: 0,
                            cols: b.cols,
                            data: Vec::new(),
                        }
                    } else {
                        Value::List(Vec::new())
                    });
                }
                let ab = cells_to_big(&a.cells, a.rows, a.cols)?;
                let bb = cells_to_big(&b.cells, b.rows, b.cols)?;
                let out = mat_mul_big(&ab, &bb, Some(&p))?;
                return Ok(if as_matrix {
                    matrix_mod_to_value(out, &p)
                } else {
                    matrix_plain_to_value(out, a.rows, b.cols, false)
                });
            }

            match dom {
                MatrixDomain::Gf { deg, poly } => {
                    if a.rows == 0 {
                        return Ok(Value::Matrix {
                            field: Some(Box::new(make_gf_field(deg, poly))),
                            rows: 0,
                            cols: b.cols,
                            data: Vec::new(),
                        });
                    }
                    let ag = cells_to_gf(&a.cells, deg, poly)?;
                    let bg = cells_to_gf(&b.cells, deg, poly)?;
                    let out = mat_mul_gf(&ag, &bg, a.rows, a.cols, b.cols, deg, poly);
                    Ok(matrix_gf_to_value(out, a.rows, b.cols, deg, poly))
                }
                MatrixDomain::Mod(modulus) => {
                    if a.rows == 0 {
                        return Ok(Value::Matrix {
                            field: Some(Box::new(make_mod_ring(modulus))),
                            rows: 0,
                            cols: b.cols,
                            data: Vec::new(),
                        });
                    }
                    let ab = cells_to_big(&a.cells, a.rows, a.cols)?;
                    let bb = cells_to_big(&b.cells, b.rows, b.cols)?;
                    let out = mat_mul_big(&ab, &bb, Some(&modulus))?;
                    Ok(matrix_mod_to_value(out, &modulus))
                }
                MatrixDomain::Plain => {
                    if a.rows == 0 {
                        return Ok(if as_matrix {
                            Value::Matrix {
                                field: None,
                                rows: 0,
                                cols: b.cols,
                                data: Vec::new(),
                            }
                        } else {
                            Value::List(Vec::new())
                        });
                    }
                    let ab = cells_to_big(&a.cells, a.rows, a.cols)?;
                    let bb = cells_to_big(&b.cells, b.rows, b.cols)?;
                    let out = mat_mul_big(&ab, &bb, None)?;
                    Ok(matrix_plain_to_value(out, a.rows, b.cols, as_matrix))
                }
            }
        })(),
        "det" => (|| {
            let target = pos_args.first().ok_or("det(M, p?) expects matrix")?;
            let rect = validate_matrix_rect(target, "det")?;
            if rect.rows != rect.cols {
                return Err(format!(
                    "det requires a square matrix, got {}x{}",
                    rect.rows, rect.cols
                ));
            }
            let dom = resolve_matrix_domain(rect.field_hint.as_ref(), &rect.cells, "det")?;
            if let Some(p_arg) = pos_args.get(1) {
                let p = value_to_bigint(p_arg)?;
                require_positive_modulus(&p)?;
                if matches!(dom, MatrixDomain::Gf { .. }) {
                    return Err(
                        "det: cannot pass an integer modulus for a GF(2^n) matrix".to_string()
                    );
                }
                if rect.rows == 0 {
                    return Ok(bigint_to_value(mod_norm(&BigInt::one(), &p)));
                }
                let bm = cells_to_big(&rect.cells, rect.rows, rect.cols)?;
                return Ok(bigint_to_value(mod_norm(&det_exact_big(bm), &p)));
            }
            match dom {
                MatrixDomain::Gf { deg, poly } => {
                    if rect.rows == 0 {
                        return Ok(Value::GfElem { val: 1, deg, poly });
                    }
                    let gf_cells = cells_to_gf(&rect.cells, deg, poly)?;
                    let gm: Vec<Vec<u64>> = gf_cells
                        .chunks_exact(rect.cols)
                        .map(|c| c.to_vec())
                        .collect();
                    let d = det_gf(gm, deg, poly)?;
                    Ok(Value::GfElem { val: d, deg, poly })
                }
                MatrixDomain::Mod(modulus) => {
                    if rect.rows == 0 {
                        return Ok(Value::ModInt {
                            val: mod_norm(&BigInt::one(), &modulus),
                            modulus,
                        });
                    }
                    let bm = cells_to_big(&rect.cells, rect.rows, rect.cols)?;
                    let d = det_exact_big(bm);
                    Ok(Value::ModInt {
                        val: mod_norm(&d, &modulus),
                        modulus,
                    })
                }
                MatrixDomain::Plain => {
                    if rect.rows == 0 {
                        return Ok(Value::Int(1));
                    }
                    let bm = cells_to_big(&rect.cells, rect.rows, rect.cols)?;
                    Ok(bigint_to_value(det_exact_big(bm)))
                }
            }
        })(),
        "rref" => (|| {
            let target = pos_args.first().ok_or("rref(M, p?) expects matrix")?;
            let rect = validate_matrix_rect(target, "rref")?;
            let dom = resolve_matrix_domain(rect.field_hint.as_ref(), &rect.cells, "rref")?;
            if let Some(p_arg) = pos_args.get(1) {
                let p = value_to_bigint(p_arg)?;
                require_positive_modulus(&p)?;
                if matches!(dom, MatrixDomain::Gf { .. }) {
                    return Err(
                        "rref: cannot pass an integer modulus for a GF(2^n) matrix".to_string()
                    );
                }
                let bm = cells_to_big(&rect.cells, rect.rows, rect.cols)?;
                let (reduced, _) = rref_mod(bm, &p)?;
                return Ok(if rect.was_matrix {
                    matrix_mod_to_value(reduced, &p)
                } else {
                    matrix_plain_to_value(reduced, rect.rows, rect.cols, false)
                });
            }
            match dom {
                MatrixDomain::Gf { deg, poly } => {
                    let gf_cells = cells_to_gf(&rect.cells, deg, poly)?;
                    let gm: Vec<Vec<u64>> = if rect.cols == 0 {
                        vec![Vec::new(); rect.rows]
                    } else {
                        gf_cells
                            .chunks_exact(rect.cols)
                            .map(|c| c.to_vec())
                            .collect()
                    };
                    let (reduced, _) = rref_gf(gm, deg, poly)?;
                    let flat: Vec<u64> = reduced.into_iter().flatten().collect();
                    Ok(matrix_gf_to_value(flat, rect.rows, rect.cols, deg, poly))
                }
                MatrixDomain::Mod(modulus) => {
                    let bm = cells_to_big(&rect.cells, rect.rows, rect.cols)?;
                    let (reduced, _) = rref_mod(bm, &modulus)?;
                    Ok(matrix_mod_to_value(reduced, &modulus))
                }
                MatrixDomain::Plain => {
                    let p = default_field_prime();
                    let bm = cells_to_big(&rect.cells, rect.rows, rect.cols)?;
                    let (reduced, _) = rref_mod(bm, &p)?;
                    Ok(matrix_plain_to_value(
                        reduced,
                        rect.rows,
                        rect.cols,
                        rect.was_matrix,
                    ))
                }
            }
        })(),
        "inv" => (|| {
            let first = pos_args
                .first()
                .ok_or("inv(M, p?) expects a matrix or function")?;
            if is_callable_value(first) {
                let mut wrt: Option<String> = None;
                for (k, v) in named_args {
                    if k == "wrt" {
                        match v {
                            Value::Str(s) => wrt = Some(s.clone()),
                            other => {
                                return Err(format!(
                                    "inv(f, wrt = <name>) expects a string parameter name, got {}",
                                    other.type_name()
                                ));
                            }
                        }
                    } else {
                        return Err(format!("unknown named argument `{k}` for inv(f)"));
                    }
                }
                if pos_args.len() > 2 {
                    return Err("inv(f, wrt = \"name\") accepts at most 2 arguments".to_string());
                }
                if let Some(second) = pos_args.get(1) {
                    match second {
                        Value::Str(s) if wrt.is_none() => wrt = Some(s.clone()),
                        _ => {
                            return Err(
                                "inv(f, wrt = \"name\") expects a named wrt string when inverting a function"
                                    .to_string(),
                            );
                        }
                    }
                }
                return session.invert_function_value(first.clone(), wrt);
            }
            let rect = validate_matrix_rect(first, "inv")?;
            let n = rect.rows;
            if n == 0 || n != rect.cols {
                return Err(format!(
                    "inv requires a non-empty square matrix, got {}x{}",
                    rect.rows, rect.cols
                ));
            }
            let dom = resolve_matrix_domain(rect.field_hint.as_ref(), &rect.cells, "inv")?;
            if let Some(p_arg) = pos_args.get(1) {
                let p = value_to_bigint(p_arg)?;
                require_positive_modulus(&p)?;
                if matches!(dom, MatrixDomain::Gf { .. }) {
                    return Err(
                        "inv: cannot pass an integer modulus for a GF(2^n) matrix".to_string()
                    );
                }
                let bm = cells_to_big(&rect.cells, n, n)?;
                let inv_m = inv_mod_big(&bm, &p)?;
                return Ok(if rect.was_matrix {
                    matrix_mod_to_value(inv_m, &p)
                } else {
                    matrix_plain_to_value(inv_m, n, n, false)
                });
            }
            match dom {
                MatrixDomain::Gf { deg, poly } => {
                    let gf_cells = cells_to_gf(&rect.cells, deg, poly)?;
                    let inv_data = inv_gf(&gf_cells, n, deg, poly)?;
                    Ok(matrix_gf_to_value(inv_data, n, n, deg, poly))
                }
                MatrixDomain::Mod(modulus) => {
                    let bm = cells_to_big(&rect.cells, n, n)?;
                    let inv_m = inv_mod_big(&bm, &modulus)?;
                    Ok(matrix_mod_to_value(inv_m, &modulus))
                }
                MatrixDomain::Plain => {
                    let p = default_field_prime();
                    let bm = cells_to_big(&rect.cells, n, n)?;
                    let inv_m = inv_mod_big(&bm, &p)?;
                    Ok(matrix_plain_to_value(inv_m, n, n, rect.was_matrix))
                }
            }
        })(),
        _ => return None,
    };
    Some(res)
}
