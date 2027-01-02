use super::inverse::is_inverse_value;
use super::ops_arith::{eval_bin_add, eval_bin_mul, eval_bin_sub};
use super::ops_bits::{eval_bin_bitand, eval_bin_bitor, eval_bin_clmul, eval_bin_xor};
use super::ops_cmp::{eval_bin_cmp, eval_eq_expr, eval_order_expr};
use super::ops_div_inv::{eval_bin_div, eval_bin_mod, eval_bin_pow};
use super::ops_shift_set::{eval_bin_concat, eval_bin_in, eval_bin_inter, eval_bin_rotl, eval_bin_rotr, eval_bin_shl, eval_bin_shr, eval_bin_union};
use super::session::EvalSession;
use super::types::ControlFlow;
use crate::stdlib::{self, crypto, dist, math, text_bytes};
use crate::value::Value;
use num_bigint::BigInt;
use proofoven_syntax::{BinOp, Expr, Spanned};

impl EvalSession {
    #[inline(never)]
    pub(super) fn eval_binary(
        &mut self,
        op: BinOp,
        lhs: &Spanned<Expr>,
        rhs: &Spanned<Expr>,
    ) -> Result<Value, ControlFlow> {
        match op {
            BinOp::Indist
            | BinOp::IndistComp
            | BinOp::IndistStat
            | BinOp::IndistPerf
            | BinOp::IsNotion => {
                return Err(ControlFlow::Error(
                    "indistinguishability operators (`~=`) are proof-only and have no runtime truth value"
                        .to_string(),
                ));
            }
            BinOp::Tensor | BinOp::After => {
                return Err(ControlFlow::Error(
                    "`tensor` / `after` are proof-only operators and have no runtime value"
                        .to_string(),
                ));
            }
            _ => {}
        }
        if matches!(op, BinOp::And) {
            let l = self.eval_expr_cf(lhs)?.as_bool().map_err(ControlFlow::Error)?;
            if !l {
                return Ok(Value::Bool(false));
            }
            return Ok(Value::Bool(
                self.eval_expr_cf(rhs)?.as_bool().map_err(ControlFlow::Error)?,
            ));
        }
        if matches!(op, BinOp::Or) {
            let l = self.eval_expr_cf(lhs)?.as_bool().map_err(ControlFlow::Error)?;
            if l {
                return Ok(Value::Bool(true));
            }
            return Ok(Value::Bool(
                self.eval_expr_cf(rhs)?.as_bool().map_err(ControlFlow::Error)?,
            ));
        }
        let lv = self.eval_expr_cf(lhs)?;
        let rv = self.eval_expr_cf(rhs)?;
        match op {
            BinOp::Eq | BinOp::Ne
                if dist::statistical_interval(&lv).is_some()
                    || dist::statistical_interval(&rv).is_some() =>
            {
                eval_bin_cmp(op, &lv, &rv)
            }
            BinOp::Eq | BinOp::Ne => eval_eq_expr(op, &lv, &rv, &lhs.node, &rhs.node),
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                eval_order_expr(op, &lv, &rv, &lhs.node, &rhs.node)
            }
            BinOp::Add => eval_bin_add(&lv, &rv),
            BinOp::Sub => eval_bin_sub(&lv, &rv),
            BinOp::Mul => eval_bin_mul(&lv, &rv),
            BinOp::Div => eval_bin_div(&lv, &rv),
            BinOp::Mod => eval_bin_mod(&lv, &rv),
            BinOp::Pow => {
                if matches!(&lv, Value::BuiltinFn(_) | Value::Closure { .. })
                    || is_inverse_value(&lv)
                {
                    let is_neg_one = match &rv {
                        Value::Int(-1) => true,
                        Value::BigInt(b) => *b == BigInt::from(-1),
                        _ => false,
                    };
                    if is_neg_one {
                        self.invert_function_value(lv, None)
                            .map_err(ControlFlow::Error)
                    } else {
                        eval_bin_pow(&lv, &rv)
                    }
                } else {
                    eval_bin_pow(&lv, &rv)
                }
            }
            BinOp::ClMul => eval_bin_clmul(&lv, &rv),
            BinOp::Xor => eval_bin_xor(&lv, &rv),
            BinOp::BitAnd => eval_bin_bitand(&lv, &rv),
            BinOp::BitOr => eval_bin_bitor(&lv, &rv),
            BinOp::Shl => eval_bin_shl(lv, rv),
            BinOp::Shr => eval_bin_shr(lv, rv),
            BinOp::RotL => eval_bin_rotl(lv, rv),
            BinOp::RotR => eval_bin_rotr(lv, rv),
            BinOp::Concat => eval_bin_concat(&lv, &rv),
            BinOp::Inter => eval_bin_inter(&lv, &rv),
            BinOp::Union => eval_bin_union(&lv, &rv),
            BinOp::In => eval_bin_in(&lv, &rv),
            BinOp::Implies => Ok(Value::Bool(!lv.as_bool().map_err(ControlFlow::Error)? || rv.as_bool().map_err(ControlFlow::Error)?)),
            BinOp::Iff => Ok(Value::Bool(lv.as_bool().map_err(ControlFlow::Error)? == rv.as_bool().map_err(ControlFlow::Error)?)),
            BinOp::Indist
            | BinOp::IndistComp
            | BinOp::IndistStat
            | BinOp::IndistPerf
            | BinOp::IsNotion => Err(ControlFlow::Error(
                "indistinguishability operators (`~=`) are proof-only and have no runtime truth value"
                    .to_string(),
            )),
            BinOp::Tensor | BinOp::After => Err(ControlFlow::Error(
                "`tensor` / `after` are proof-only operators and have no runtime value".to_string(),
            )),
            BinOp::And | BinOp::Or => unreachable!(),
        }
    }

    pub(super) fn eval_index(&mut self, base: &Value, index: &Value) -> Result<Value, ControlFlow> {
        // EVL-03: Handle Value::Map BEFORE attempting integer conversion on `index`.
        if let Value::Map(m) = base {
            let k = match index {
                Value::Str(s) => s.clone(),
                other => other.to_display_string(),
            };
            return m
                .get(&k)
                .cloned()
                .ok_or_else(|| ControlFlow::Error(format!("map key '{k}' not found")));
        }
        let idx = index.as_i128().map_err(ControlFlow::Error)?;
        match base {
            Value::List(xs) | Value::Tuple(xs) => {
                let i = if idx < 0 {
                    (xs.len() as i128 + idx) as usize
                } else {
                    idx as usize
                };
                xs.get(i).cloned().ok_or_else(|| {
                    ControlFlow::Error(format!("index {idx} out of bounds (len {})", xs.len()))
                })
            }
            Value::Bytes(bs) => {
                let i = if idx < 0 {
                    (bs.len() as i128 + idx) as usize
                } else {
                    idx as usize
                };
                bs.get(i).map(|b| Value::Byte(*b)).ok_or_else(|| {
                    ControlFlow::Error(format!("byte index {idx} out of bounds (len {})", bs.len()))
                })
            }
            Value::Matrix {
                rows, cols, data, ..
            } => {
                let i = if idx < 0 {
                    (*rows as i128 + idx) as usize
                } else {
                    idx as usize
                };
                if i >= *rows {
                    return Err(ControlFlow::Error(format!(
                        "matrix row index {idx} out of bounds (rows {})",
                        *rows
                    )));
                }
                Ok(Value::List(data[i * *cols..(i + 1) * *cols].to_vec()))
            }
            Value::Str(s) => {
                let chars: Vec<char> = s.chars().collect();
                let i = if idx < 0 {
                    (chars.len() as i128 + idx) as usize
                } else {
                    idx as usize
                };
                chars
                    .get(i)
                    .map(|c| Value::Str(c.to_string()))
                    .ok_or_else(|| ControlFlow::Error(format!("string index {idx} out of bounds")))
            }
            Value::Map(m) => {
                let k = match index {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                };
                m.get(&k)
                    .cloned()
                    .ok_or_else(|| ControlFlow::Error(format!("map key '{k}' not found")))
            }
            Value::Int(n) => {
                // Bit indexing on small int (e.g. `path.indices[i]` where indices is 8-bit)
                let bit = (n >> (idx.max(0) as u32)) & 1;
                Ok(Value::Int(bit))
            }
            other => Err(ControlFlow::Error(format!(
                "cannot index into {}",
                other.type_name()
            ))),
        }
    }

    pub(crate) fn eval_slice(
        &mut self,
        base: &Value,
        start: Option<i128>,
        end: Option<i128>,
        inclusive: bool,
    ) -> Result<Value, ControlFlow> {
        let bounds = |len: usize| -> (usize, usize) {
            let len_i = len as i128;
            let s = start.unwrap_or(0).clamp(0, len_i) as usize;
            let raw_end = match (end, inclusive) {
                (Some(n), true) => n.checked_add(1).unwrap_or(i128::MAX),
                (Some(n), false) => n,
                (None, _) => len_i,
            };
            let e = raw_end.clamp(0, len_i) as usize;
            (s, e)
        };
        match base {
            Value::List(xs) => {
                let (s, e) = bounds(xs.len());
                Ok(Value::List(if s <= e {
                    xs[s..e].to_vec()
                } else {
                    Vec::new()
                }))
            }
            Value::Bytes(bs) => {
                // EVL-10: `a[lo..hi]` is always byte/element slicing (no bit/byte heuristic).
                // Use explicit `a[i : w]` bit-range syntax for bit slices.
                let (s, e) = bounds(bs.len());
                Ok(Value::Bytes(if s <= e {
                    bs[s..e].to_vec()
                } else {
                    Vec::new()
                }))
            }
            Value::Str(str_val) => {
                let chars: Vec<char> = str_val.chars().collect();
                let (s, e) = bounds(chars.len());
                Ok(Value::Str(if s <= e {
                    chars[s..e].iter().collect()
                } else {
                    String::new()
                }))
            }
            other => Err(ControlFlow::Error(format!(
                "cannot slice {}",
                other.type_name()
            ))),
        }
    }

    pub(crate) fn eval_field(&mut self, base: Value, field: &str) -> Result<Value, ControlFlow> {
        // Matrix transpose shortcut `.T`
        if field == "T" {
            if matches!(base, Value::List(_) | Value::Matrix { .. }) {
                return math::transpose_value(&base).map_err(ControlFlow::Error);
            }
        }
        match base {
            Value::Matrix { rows, cols, .. } => match field {
                "len" | "rows" => Ok(Value::Int(rows as i128)),
                "cols" => Ok(Value::Int(cols as i128)),
                other => Err(ControlFlow::Error(format!(
                    "unknown Matrix field '{other}'"
                ))),
            },
            Value::Lattice(lat) => stdlib::lattice::get_field(&lat, field).map_err(ControlFlow::Error),
            Value::Map(m) => {
                if let Some(v) = m.get(field) {
                    return Ok(v.clone());
                }
                if field == "len" {
                    return Ok(Value::Int(
                        m.keys().filter(|k| !k.starts_with("__")).count() as i128,
                    ));
                }
                if field == "to_hex" && crypto::is_ec_point(&Value::Map(m.clone())) {
                    return Ok(Value::Str(
                        crypto::ec_point_to_hex(&Value::Map(m)).map_err(ControlFlow::Error)?,
                    ));
                }
                // Check methods on Map/ECPoint/Namespace
                Err(ControlFlow::Error(format!("field '{field}' not found on map")))
            }
            Value::PartyViewVal(pv) => match field {
                "party" => Ok(Value::Str(pv.party)),
                "inputs" => Ok(Value::Map(
                    pv.inputs
                        .into_iter()
                        .map(|(k, v)| (k, Value::Str(v)))
                        .collect(),
                )),
                "outputs" => Ok(Value::List(pv.outputs.into_iter().map(Value::Str).collect())),
                "sent" => Ok(Value::List(
                    pv.sent
                        .into_iter()
                        .map(|(r, t, m)| {
                            Value::Tuple(vec![Value::Int(r as i128), Value::Str(t), Value::Str(m)])
                        })
                        .collect(),
                )),
                "received" => Ok(Value::List(
                    pv.received
                        .into_iter()
                        .map(|(r, f, m)| {
                            Value::Tuple(vec![Value::Int(r as i128), Value::Str(f), Value::Str(m)])
                        })
                        .collect(),
                )),
                "coins" => Ok(Value::List(
                    pv.coins
                        .into_iter()
                        .map(|(k, v)| Value::Tuple(vec![Value::Str(k), Value::Str(v)]))
                        .collect(),
                )),
                "ro_queries" => Ok(Value::List(
                    pv.ro_queries
                        .into_iter()
                        .map(|(o, i, out)| {
                            Value::Tuple(vec![Value::Str(o), Value::Str(i), Value::Str(out)])
                        })
                        .collect(),
                )),
                "aborted" => Ok(match pv.aborted {
                    Some(s) => Value::Str(s),
                    None => Value::Unit,
                }),
                other => Err(ControlFlow::Error(format!("unknown PartyView field '{other}'"))),
            },
            Value::Bytes(ref bs) => match field {
                "len" => Ok(Value::Int(bs.len() as i128)),
                "to_hex" => Ok(Value::Str(text_bytes::hex_encode(bs))),
                other => Err(ControlFlow::Error(format!("unknown Bytes field '{other}'"))),
            },
            Value::Tuple(xs) => {
                if field == "len" {
                    return Ok(Value::Int(xs.len() as i128));
                }
                if let Ok(idx) = field.parse::<usize>() {
                    return xs.get(idx).cloned().ok_or_else(|| {
                        ControlFlow::Error(format!(
                            "tuple index '.{idx}' out of bounds (len {})",
                            xs.len()
                        ))
                    });
                }
                Err(ControlFlow::Error(format!(
                    "field access '.{field}' unsupported on Tuple"
                )))
            }
            Value::List(ref xs) => match field {
                "len" => Ok(Value::Int(xs.len() as i128)),
                other => Err(ControlFlow::Error(format!("unknown List field '{other}'"))),
            },
            Value::Str(ref s) => match field {
                "len" => Ok(Value::Int(s.chars().count() as i128)),
                "to_hex" => Ok(Value::Str(text_bytes::hex_encode(s.as_bytes()))),
                other => Err(ControlFlow::Error(format!("unknown Str field '{other}'"))),
            },
            other => Err(ControlFlow::Error(format!(
                "field access '.{field}' unsupported on {}",
                other.type_name()
            ))),
        }
    }
}
