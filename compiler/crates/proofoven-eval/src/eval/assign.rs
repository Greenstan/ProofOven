use super::builtins_override::checked_seq_index;
use super::session::EvalSession;
use super::type_check::coerce_and_check_type;
use crate::stdlib::math;
use crate::value::Value;
use proofoven_ir::names::display_from_any_internal;
use proofoven_syntax::{Expr, Pattern, Spanned, TypeExpr};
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
    checked_seq_index(len, idx)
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

pub(crate) fn lookup_struct_field_type(
    struct_field_types: &BTreeMap<String, BTreeMap<String, TypeExpr>>,
    name: &str,
    field: &str,
) -> Option<TypeExpr> {
    if let Some(ft) = struct_field_types.get(name).and_then(|m| m.get(field)) {
        return Some(ft.clone());
    }
    struct_field_types.iter().find_map(|(k, m)| {
        if display_from_any_internal(k) == name {
            m.get(field).cloned()
        } else {
            None
        }
    })
}

pub(crate) fn assign_struct_field(
    name: &str,
    fields: &mut BTreeMap<String, Value>,
    field: &str,
    val: Value,
) -> Result<(), String> {
    if field == "__type" || field == "__name" || !fields.contains_key(field) {
        return Err(format!("struct '{name}' has no field '{field}'"));
    }
    fields.insert(field.to_string(), val);
    Ok(())
}

pub(crate) fn assign_struct_field_checked(
    name: &str,
    fields: &mut BTreeMap<String, Value>,
    field: &str,
    val: Value,
    session: &mut EvalSession,
) -> Result<(), String> {
    if field == "__type" || field == "__name" || !fields.contains_key(field) {
        return Err(format!("struct '{name}' has no field '{field}'"));
    }
    let field_ty = lookup_struct_field_type(&session.struct_field_types, name, field);
    let checked = coerce_and_check_type(val, field_ty.as_ref(), session)?;
    fields.insert(field.to_string(), checked);
    Ok(())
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

pub(crate) fn assign_nested_path_checked(
    target: &mut Value,
    steps: &[EvalLhsStep],
    val: Value,
    session: &mut EvalSession,
) -> Result<(), String> {
    let structs = session.structs.clone();
    assign_nested_path_impl(target, steps, val, &structs, Some(session))
}

fn assign_nested_path_impl(
    target: &mut Value,
    steps: &[EvalLhsStep],
    val: Value,
    structs: &BTreeMap<String, Vec<String>>,
    session: Option<&mut EvalSession>,
) -> Result<(), String> {
    let (first, rest) = steps.split_first().ok_or("empty assignment path")?;
    if rest.is_empty() {
        match first {
            EvalLhsStep::Index(iv) => {
                if let Value::Struct { name, .. } = target {
                    return Err(format!(
                        "cannot index-assign into Struct '{name}' (use field assignment '.field = ...')"
                    ));
                }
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
                Value::Struct { name, fields } => {
                    if let Some(sess) = session {
                        assign_struct_field_checked(name, fields, field, val, sess)
                    } else {
                        assign_struct_field(name, fields, field, val)
                    }
                }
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
                    assign_nested_path_impl(elem, rest, val, structs, session)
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
                                Some(fd) => math::coerce_into_field_desc(fd, &val)?,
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
                    assign_nested_path_impl(elem, rest, val, structs, session)
                }
                other => Err(format!("cannot index into {}", other.type_name())),
            },
            EvalLhsStep::Field(field) => match target {
                Value::Struct { name, fields } => {
                    if field == "__type" || field == "__name" {
                        return Err(format!("struct '{name}' has no field '{field}'"));
                    }
                    let elem = fields
                        .get_mut(field)
                        .ok_or_else(|| format!("struct '{name}' has no field '{field}'"))?;
                    assign_nested_path_impl(elem, rest, val, structs, session)
                }
                Value::Map(m) => {
                    let elem = m
                        .get_mut(field)
                        .ok_or_else(|| format!("field '{field}' not found on map"))?;
                    assign_nested_path_impl(elem, rest, val, structs, session)
                }
                other => Err(format!("cannot access field '{field}' on {}", other.type_name())),
            },
        }
    }
}
