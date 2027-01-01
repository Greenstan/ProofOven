use super::gf::{
    coerce_into_field_desc, coerce_to_gf, extract_gf_desc, extract_mod_ring_desc,
};
use super::linalg::{
    det_exact_big, det_gf, mat_mul_big, matrix_big_to_value, read_matrix_big, rref_mod,
    transpose_value,
};
use super::number_theory::{mod_norm, require_positive_modulus};
use super::seq_ops::is_callable_value;
use crate::eval::EvalSession;
use crate::stdlib::{bigint_to_value, default_field_prime, value_to_bigint};
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::{One, Zero};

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
                _ => return Err("Matrix(rows) or Matrix(field, rows) expects 1 or 2 arguments".to_string()),
            };
            if let Value::Matrix {
                field: orig_field,
                rows,
                cols,
                data,
            } = rows_val
            {
                if let Some(fd) = field_desc {
                    let mut coerced = Vec::with_capacity(data.len());
                    for cell in data {
                        coerced.push(if extract_gf_desc(&fd).is_some() || extract_mod_ring_desc(&fd).is_some() {
                            coerce_into_field_desc(&fd, cell)?
                        } else {
                            session.invoke_value(&fd, vec![cell.clone()], Vec::new(), Vec::new())?
                        });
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
                    ))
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
                    ))
                }
            };
            let mut data = Vec::with_capacity(rows * first_len);
            for r in row_list {
                let cells: Vec<Value> = match r {
                    Value::List(xs) => xs.clone(),
                    Value::Bytes(bs) => bs.iter().map(|b| Value::Byte(*b)).collect(),
                    other => {
                        return Err(format!(
                            "Matrix row must be a List or Bytes, got {}",
                            other.type_name()
                        ))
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
                        Some(fd) => {
                            if extract_gf_desc(fd).is_some() || extract_mod_ring_desc(fd).is_some() {
                                coerce_into_field_desc(fd, &cell)?
                            } else {
                                session.invoke_value(fd, vec![cell], Vec::new(), Vec::new())?
                            }
                        }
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
            let a = read_matrix_big(&pos_args[0])?;
            let b = read_matrix_big(&pos_args[1])?;
            let p = if pos_args.len() >= 3 {
                Some(value_to_bigint(&pos_args[2])?)
            } else {
                None
            };
            Ok(matrix_big_to_value(mat_mul_big(&a, &b, p.as_ref())?))
        })(),
        "det" => (|| {
            let target = pos_args.first().ok_or("det(M, p?) expects matrix")?;
            if let Some(p_arg) = pos_args.get(1) {
                let p = value_to_bigint(p_arg)?;
                require_positive_modulus(&p)?;
                let m = read_matrix_big(target)?;
                let (_, d) = rref_mod(m, &p)?;
                return Ok(bigint_to_value(d));
            }
            // Extract (rows, cols, cells, field_hint)
            let (rows, cols, cells, field_hint): (usize, usize, Vec<Value>, Option<Value>) =
                match target {
                    Value::Matrix {
                        field,
                        rows,
                        cols,
                        data,
                    } => (*rows, *cols, data.clone(), field.as_deref().cloned()),
                    Value::List(rs) => {
                        let r_cnt = rs.len();
                        if r_cnt == 0 {
                            return Ok(Value::Int(1));
                        }
                        let mut flat = Vec::new();
                        let mut c_cnt = None;
                        for r in rs {
                            let Value::List(xs) = r else {
                                return Err("det expects 2D matrix".to_string());
                            };
                            match c_cnt {
                                None => c_cnt = Some(xs.len()),
                                Some(c) if c != xs.len() => {
                                    return Err("det expects rectangular matrix".to_string());
                                }
                                _ => {}
                            }
                            flat.extend(xs.iter().cloned());
                        }
                        (r_cnt, c_cnt.unwrap_or(0), flat, None)
                    }
                    other => {
                        return Err(format!("det expects Matrix or 2D List, got {}", other.type_name()))
                    }
                };
            if rows != cols {
                return Err(format!("det requires a square matrix, got {rows}x{cols}"));
            }
            if rows == 0 {
                if let Some(fd) = &field_hint {
                    if let Some((deg, poly)) = extract_gf_desc(fd) {
                        return Ok(Value::GfElem { val: 1, deg, poly });
                    }
                    if let Some(modulus) = extract_mod_ring_desc(fd) {
                        require_positive_modulus(&modulus)?;
                        return Ok(Value::ModInt {
                            val: mod_norm(&BigInt::one(), &modulus),
                            modulus,
                        });
                    }
                }
                return Ok(Value::Int(1));
            }
            // Determine algebraic domain: GFField, ModRing, or exact integers
            let gf_info = field_hint
                .as_ref()
                .and_then(extract_gf_desc)
                .or_else(|| {
                    cells.iter().find_map(|c| match c {
                        Value::GfElem { deg, poly, .. } => Some((*deg, *poly)),
                        _ => None,
                    })
                });
            if let Some((deg, poly)) = gf_info {
                let mut gm = vec![vec![0u64; cols]; rows];
                for r in 0..rows {
                    for c in 0..cols {
                        let coerced = coerce_to_gf(&cells[r * cols + c], deg, poly)?;
                        if let Value::GfElem { val, .. } = coerced {
                            gm[r][c] = val;
                        }
                    }
                }
                let d = det_gf(gm, deg, poly)?;
                return Ok(Value::GfElem { val: d, deg, poly });
            }
            let mod_info = field_hint
                .as_ref()
                .and_then(extract_mod_ring_desc)
                .or_else(|| {
                    cells.iter().find_map(|c| match c {
                        Value::ModInt { modulus, .. } => Some(modulus.clone()),
                        _ => None,
                    })
                });
            if let Some(modulus) = mod_info {
                require_positive_modulus(&modulus)?;
                let mut bm = vec![vec![BigInt::zero(); cols]; rows];
                for r in 0..rows {
                    for c in 0..cols {
                        bm[r][c] = value_to_bigint(&cells[r * cols + c])?;
                    }
                }
                let d = det_exact_big(bm);
                return Ok(Value::ModInt {
                    val: mod_norm(&d, &modulus),
                    modulus,
                });
            }
            let mut bm = vec![vec![BigInt::zero(); cols]; rows];
            for r in 0..rows {
                for c in 0..cols {
                    bm[r][c] = value_to_bigint(&cells[r * cols + c])?;
                }
            }
            Ok(bigint_to_value(det_exact_big(bm)))
        })(),
        "rref" => (|| {
            let m = read_matrix_big(pos_args.first().ok_or("rref(M, p) expects matrix")?)?;
            let p = pos_args
                .get(1)
                .map(value_to_bigint)
                .transpose()?
                .unwrap_or_else(default_field_prime);
            let (reduced, _) = rref_mod(m, &p)?;
            Ok(matrix_big_to_value(reduced))
        })(),
        "inv" => (|| {
            let first = pos_args.first().ok_or("inv(M, p?) expects a matrix or function")?;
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
                                ))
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
                            )
                        }
                    }
                }
                return session.invert_function_value(first.clone(), wrt);
            }
            let m = read_matrix_big(first)?;
            let n = m.len();
            if n == 0 || m.iter().any(|r| r.len() != n) {
                return Err("inv requires a non-empty square matrix".to_string());
            }
            let p = pos_args
                .get(1)
                .map(value_to_bigint)
                .transpose()?
                .unwrap_or_else(default_field_prime);
            require_positive_modulus(&p)?;
            let mut aug = Vec::with_capacity(n);
            for i in 0..n {
                let mut row = m[i].clone();
                row.resize(2 * n, BigInt::zero());
                row[n + i] = BigInt::one();
                aug.push(row);
            }
            let (reduced, det) = rref_mod(aug, &p)?;
            if det.is_zero() {
                return Err("matrix is singular modulo p".to_string());
            }
            let inv_m = reduced
                .into_iter()
                .map(|r| r[n..2 * n].to_vec())
                .collect::<Vec<_>>();
            Ok(matrix_big_to_value(inv_m))
        })(),
        _ => return None,
    };
    Some(res)
}
