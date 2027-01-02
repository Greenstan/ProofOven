use crate::stdlib::math;
use crate::value::Value;
use proofoven_syntax::{Expr, Pattern, Spanned};
use std::collections::BTreeMap;

pub(crate) enum LhsStep<'a> {
    Index(&'a Spanned<Expr>),
    Field(&'a str),
}

pub(crate) enum EvalLhsStep {
    Index(Value),
    Field(String),
}

fn resolve_seq_index(len: usize, idx: i128) -> Result<usize, String> {
    let rel = if idx < 0 {
        (len as i128).checked_add(idx)
    } else {
        Some(idx)
    };
    match rel {
        Some(n) if n >= 0 => {
            usize::try_from(n).map_err(|_| format!("index {idx} out of bounds (len {len})"))
        }
        _ => Err(format!("index {idx} out of bounds (len {len})")),
    }
}

fn collect_lhs_chain<'a>(expr: &'a Expr, out: &mut Vec<LhsStep<'a>>) -> Option<String> {
    match expr {
        Expr::Ident(name) => Some(name.clone()),
        Expr::Index { base, index } => {
            let root = collect_lhs_chain(&base.node, out)?;
            out.push(LhsStep::Index(index));
            Some(root)
        }
        Expr::Field { base, field } => {
            let root = collect_lhs_chain(&base.node, out)?;
            out.push(LhsStep::Field(field.as_str()));
            Some(root)
        }
        _ => None,
    }
}

pub(crate) fn extract_nested_lhs_path<'a>(
    pattern: &Pattern,
    value: &'a Spanned<Expr>,
) -> Option<(String, Vec<LhsStep<'a>>)> {
    let is_nested = match pattern {
        Pattern::Index { base, .. } | Pattern::Field { base, .. } => {
            base.contains("[]") || base.contains('.')
        }
        _ => false,
    };
    if !is_nested {
        return None;
    }
    let Expr::Binary { lhs, .. } = &value.node else {
        return None;
    };
    let mut steps = Vec::new();
    let root = collect_lhs_chain(&lhs.node, &mut steps)?;
    if steps.len() >= 2 {
        Some((root, steps))
    } else {
        None
    }
}

pub(crate) fn assign_map_field(
    m: &mut BTreeMap<String, Value>,
    field: &str,
    val: Value,
    structs: &BTreeMap<String, Vec<String>>,
) -> Result<(), String> {
    if matches!(m.get("__type"), Some(Value::Str(t)) if t == "Struct") {
        let sname = m
            .get("__name")
            .and_then(|v| v.as_str().ok())
            .unwrap_or("<struct>");
        let struct_key = m
            .get("__struct_key")
            .and_then(|v| v.as_str().ok())
            .unwrap_or(sname);
        let allowed = if let Some(declared) = structs.get(struct_key) {
            declared.iter().any(|d| d == field)
        } else {
            !field.starts_with("__") && m.contains_key(field)
        };
        if !allowed {
            return Err(format!("struct '{sname}' has no field '{field}'"));
        }
    }
    m.insert(field.to_string(), val);
    Ok(())
}

pub(crate) fn assign_nested_path(
    target: &mut Value,
    steps: &[EvalLhsStep],
    val: Value,
    structs: &BTreeMap<String, Vec<String>>,
) -> Result<(), String> {
    let (first, rest) = steps.split_first().ok_or("empty assignment path")?;
    if rest.is_empty() {
        match first {
            EvalLhsStep::Index(iv) => {
                if let Value::Map(m) = target {
                    let k = match iv {
                        Value::Str(s) => s.clone(),
                        other => other.to_display_string(),
                    };
                    m.insert(k, val);
                    return Ok(());
                }
                let idx = iv.as_i128()?;
                match target {
                    Value::List(xs) => {
                        let len = xs.len();
                        let i = resolve_seq_index(len, idx)?;
                        if let Some(elem) = xs.get_mut(i) {
                            *elem = val;
                            Ok(())
                        } else if i == len {
                            xs.push(val);
                            Ok(())
                        } else {
                            Err(format!("list index {idx} out of bounds (len {len})"))
                        }
                    }
                    Value::Bytes(bs) => {
                        let len = bs.len();
                        let i = resolve_seq_index(len, idx)?;
                        let b = val.as_u8()?;
                        if let Some(elem) = bs.get_mut(i) {
                            *elem = b;
                            Ok(())
                        } else if i == len {
                            bs.push(b);
                            Ok(())
                        } else {
                            Err(format!("bytes index {idx} out of bounds"))
                        }
                    }
                    other => Err(format!("cannot index-assign into {}", other.type_name())),
                }
            }
            EvalLhsStep::Field(field) => match target {
                Value::Map(m) => assign_map_field(m, field, val, structs),
                other => Err(format!("cannot field-assign on {}", other.type_name())),
            },
        }
    } else {
        match first {
            EvalLhsStep::Index(iv) => match target {
                Value::List(xs) => {
                    let len = xs.len();
                    let idx = iv.as_i128()?;
                    let i = resolve_seq_index(len, idx)?;
                    let elem = xs
                        .get_mut(i)
                        .ok_or_else(|| format!("list index {idx} out of bounds (len {len})"))?;
                    assign_nested_path(elem, rest, val, structs)
                }
                Value::Matrix {
                    field,
                    rows,
                    cols,
                    data,
                } => {
                    let r_idx = iv.as_i128()?;
                    let r = resolve_seq_index(*rows, r_idx)?;
                    if r >= *rows {
                        return Err(format!("matrix row index {r_idx} out of bounds"));
                    }
                    if rest.len() == 1 {
                        if let EvalLhsStep::Index(cv) = &rest[0] {
                            let c_idx = cv.as_i128()?;
                            let c = resolve_seq_index(*cols, c_idx)?;
                            if c >= *cols {
                                return Err(format!("matrix col index {c_idx} out of bounds"));
                            }
                            let pos = r
                                .checked_mul(*cols)
                                .and_then(|base| base.checked_add(c))
                                .ok_or_else(|| "matrix index overflow".to_string())?;
                            let cell = match field {
                                Some(fd) => math::coerce_into_field_desc(fd, &val).unwrap_or(val),
                                None => val,
                            };
                            let slot = data
                                .get_mut(pos)
                                .ok_or_else(|| "matrix backing store out of bounds".to_string())?;
                            *slot = cell;
                            return Ok(());
                        }
                    }
                    Err("unsupported nested assignment on Matrix".to_string())
                }
                Value::Map(m) => {
                    let k = match iv {
                        Value::Str(s) => s.clone(),
                        other => other.to_display_string(),
                    };
                    let elem = m
                        .get_mut(&k)
                        .ok_or_else(|| format!("map key '{k}' not found"))?;
                    assign_nested_path(elem, rest, val, structs)
                }
                other => Err(format!("cannot index into {}", other.type_name())),
            },
            EvalLhsStep::Field(field) => match target {
                Value::Map(m) => {
                    let elem = m
                        .get_mut(field)
                        .ok_or_else(|| format!("field '{field}' not found on map"))?;
                    assign_nested_path(elem, rest, val, structs)
                }
                other => Err(format!("cannot access field '{field}' on {}", other.type_name())),
            },
        }
    }
}
