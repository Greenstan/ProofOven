use crate::eval::EvalSession;
use crate::stdlib::dist;
use crate::value::Value;
use proofoven_syntax::TypeExpr;

pub(super) fn flatten_collect(v: &Value, out: &mut Vec<Value>) {
    match v {
        Value::List(xs) => {
            for x in xs {
                flatten_collect(x, out);
            }
        }
        Value::Bytes(bs) => {
            for &b in bs {
                out.push(Value::Byte(b));
            }
        }
        Value::Matrix { data, .. } => {
            for x in data {
                flatten_collect(x, out);
            }
        }
        other => out.push(other.clone()),
    }
}

pub(super) fn reshape_recursive(slice: &[Value], dims: &[usize]) -> Value {
    if dims.len() == 1 {
        return Value::List(slice.to_vec());
    }
    let sub_size: usize = dims[1..].iter().product();
    let mut out = Vec::with_capacity(dims[0]);
    for i in 0..dims[0] {
        out.push(reshape_recursive(
            &slice[i * sub_size..(i + 1) * sub_size],
            &dims[1..],
        ));
    }
    Value::List(out)
}

pub(super) fn is_callable_value(v: &Value) -> bool {
    match v {
        Value::Closure { .. } | Value::BuiltinFn(_) | Value::Inverse { .. } => true,
        Value::Map(m) => {
            m.contains_key("__call")
                || matches!(
                    m.get("__type").and_then(|t| t.as_str().ok()),
                    Some("GFField" | "ModRing")
                )
        }
        _ => false,
    }
}

fn is_composite_type_expr(ty: &TypeExpr, session: &EvalSession, depth: usize) -> bool {
    if depth > 8 {
        return false;
    }
    match ty {
        TypeExpr::Array { .. } | TypeExpr::Tuple(_) => true,
        TypeExpr::Named { path, .. } => {
            if let Some(name) = path.last() {
                if let Some(target) = session.type_aliases.get(name) {
                    return is_composite_type_expr(target, session, depth + 1);
                }
            }
            false
        }
        _ => false,
    }
}

pub(super) fn is_scalar_param_fn(func: &Value, session: &EvalSession) -> bool {
    match func {
        Value::BuiltinFn(tag) => {
            if let Some(fname) = tag.strip_prefix("fn:") {
                if let Some(def) = session.fns.get(fname) {
                    if let Some(first_param) = def.params.first() {
                        if let Some(ty) = &first_param.ty {
                            return !is_composite_type_expr(ty, session, 0);
                        }
                    }
                }
                false
            } else if tag.starts_with("sbox:") {
                true
            } else {
                matches!(tag.as_str(), "Byte" | "int" | "float" | "abs" | "str")
            }
        }
        Value::Inverse { target, .. } => match target.as_ref() {
            Value::BuiltinFn(tag) => {
                if let Some(fname) = tag.strip_prefix("fn:") {
                    if let Some(def) = session.fns.get(fname) {
                        if let Some(first_param) = def.params.first() {
                            if let Some(ty) = &first_param.ty {
                                return !is_composite_type_expr(ty, session, 0);
                            }
                        }
                    }
                    false
                } else if tag.starts_with("sbox:") {
                    true
                } else {
                    false
                }
            }
            Value::Closure { params, .. } => {
                if let Some(first_param) = params.first() {
                    if let Some(ty) = &first_param.ty {
                        return !is_composite_type_expr(ty, session, 0);
                    }
                }
                false
            }
            _ => false,
        },
        Value::Map(m) => {
            matches!(
                m.get("__type").and_then(|v| v.as_str().ok()),
                Some("GFField" | "ModRing")
            ) || matches!(m.get("__call").and_then(|v| v.as_str().ok()), Some("Byte"))
        }
        Value::Closure { params, .. } => {
            if let Some(first_param) = params.first() {
                if let Some(ty) = &first_param.ty {
                    return !is_composite_type_expr(ty, session, 0);
                }
            }
            false
        }
        _ => false,
    }
}

pub(super) fn map_deep_impl(v: &Value, func: &Value, session: &mut EvalSession) -> Result<Value, String> {
    match v {
        Value::List(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for item in xs {
                out.push(map_deep_impl(item, func, session)?);
            }
            Ok(Value::List(out))
        }
        Value::Bytes(bs) => {
            let mut out = Vec::with_capacity(bs.len());
            for &b in bs {
                out.push(session.invoke_value(
                    func,
                    vec![Value::Byte(b)],
                    Vec::new(),
                    Vec::new(),
                )?);
            }
            Ok(Value::List(out))
        }
        Value::Matrix {
            rows, cols, data, ..
        } => {
            let mut out = Vec::with_capacity(*rows);
            for r in 0..*rows {
                let mut row = Vec::with_capacity(*cols);
                for c in 0..*cols {
                    row.push(map_deep_impl(&data[r * cols + c], func, session)?);
                }
                out.push(Value::List(row));
            }
            Ok(Value::List(out))
        }
        leaf => session.invoke_value(func, vec![leaf.clone()], Vec::new(), Vec::new()),
    }
}

pub(super) fn map_shallow_impl(v: &Value, func: &Value, session: &mut EvalSession) -> Result<Value, String> {
    match v {
        Value::List(xs) => {
            let mut out = Vec::with_capacity(xs.len());
            for item in xs {
                out.push(session.invoke_value(
                    func,
                    vec![item.clone()],
                    Vec::new(),
                    Vec::new(),
                )?);
            }
            Ok(Value::List(out))
        }
        Value::Bytes(bs) => {
            let mut out = Vec::with_capacity(bs.len());
            for &b in bs {
                out.push(session.invoke_value(
                    func,
                    vec![Value::Byte(b)],
                    Vec::new(),
                    Vec::new(),
                )?);
            }
            Ok(Value::List(out))
        }
        Value::Matrix {
            rows, cols, data, ..
        } => {
            let mut out = Vec::with_capacity(*rows);
            for r in 0..*rows {
                let row = Value::List(data[r * cols..(r + 1) * cols].to_vec());
                out.push(session.invoke_value(func, vec![row], Vec::new(), Vec::new())?);
            }
            Ok(Value::List(out))
        }
        other => Err(format!(
            "map expects a list, bytes, or matrix, got {}",
            other.type_name()
        )),
    }
}

pub fn value_len(v: &Value) -> Result<usize, String> {
    match v {
        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => Ok(xs.len()),
        Value::Bytes(bs) => Ok(bs.len()),
        Value::Matrix { rows, .. } => Ok(*rows),
        Value::Str(s) => Ok(s.chars().count()),
        Value::Map(m) => {
            if dist::is_range_value(v) {
                let (start, end, inc, _rev) = dist::range_bounds(v)?;
                let count = dist::range_len(start, end, inc);
                return usize::try_from(count)
                    .map_err(|_| format!("range length {count} exceeds platform usize::MAX"));
            }
            Ok(m.keys().filter(|k| !k.starts_with("__")).count())
        }
        other => Err(format!("len() unsupported for {}", other.type_name())),
    }
}
