use crate::eval::EvalSession;
use crate::stdlib::{bigint_to_be_bytes_fixed, bigint_to_value, dist, value_to_bigint, value_to_f64};
use crate::value::Value;
use num_traits::{Signed, ToPrimitive};

pub(super) fn call(
    name: &str,
    pos_args: &[Value],
    _named_args: &[(String, Value)],
    _session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        "push" | "append" => (|| {
            if pos_args.len() != 2 {
                return Err(format!("{name}(list, elem) expects 2 arguments"));
            }
            let mut xs = match &pos_args[0] {
                Value::List(xs) => xs.clone(),
                _ => return Err(format!("{name} expects a list")),
            };
            xs.push(pos_args[1].clone());
            Ok(Value::List(xs))
        })(),
        "reversed" => (|| {
            match pos_args.first() {
                Some(v) if dist::is_range_value(v) => {
                    let mut toggled = v.clone();
                    if let Value::Map(m) = &mut toggled {
                        let cur = matches!(m.get("reversed"), Some(Value::Bool(true)));
                        m.insert("reversed".to_string(), Value::Bool(!cur));
                    }
                    Ok(toggled)
                }
                Some(Value::List(xs)) => {
                    let mut out = xs.clone();
                    out.reverse();
                    Ok(Value::List(out))
                }
                Some(Value::Bytes(bs)) => {
                    let mut out = bs.clone();
                    out.reverse();
                    Ok(Value::Bytes(out))
                }
                Some(Value::Str(s)) => Ok(Value::Str(s.chars().rev().collect())),
                _ => Err("reversed expects a range, list, bytes, or string".to_string()),
            }
        })(),
        "reverse" => (|| {
            match pos_args.first() {
                Some(Value::List(xs)) => {
                    let mut out = xs.clone();
                    out.reverse();
                    Ok(Value::List(out))
                }
                Some(Value::Bytes(bs)) => {
                    let mut out = bs.clone();
                    out.reverse();
                    Ok(Value::Bytes(out))
                }
                Some(Value::Str(s)) => Ok(Value::Str(s.chars().rev().collect())),
                _ => Err("reverse expects list, bytes, or string".to_string()),
            }
        })(),
        "sort" => (|| {
            let mut xs = match pos_args.first() {
                Some(Value::List(xs)) => xs.clone(),
                _ => return Err("sort expects a list".to_string()),
            };
            let mut sort_err: Option<String> = None;
            xs.sort_by(|a, b| {
                if sort_err.is_some() {
                    return std::cmp::Ordering::Equal;
                }
                match crate::eval::compare_values(a, b) {
                    Ok(ord) => ord,
                    Err(e) => {
                        sort_err = Some(format!("sort cannot order values: {e}"));
                        std::cmp::Ordering::Equal
                    }
                }
            });
            if let Some(e) = sort_err {
                return Err(e);
            }
            Ok(Value::List(xs))
        })(),
        "keys" => (|| match pos_args.first() {
            Some(Value::Map(m)) => Ok(Value::List(
                m.keys()
                    .filter(|k| !k.starts_with("__"))
                    .cloned()
                    .map(Value::Str)
                    .collect(),
            )),
            _ => Err("keys expects a map".to_string()),
        })(),
        "values" => (|| match pos_args.first() {
            Some(Value::Map(m)) => Ok(Value::List(
                m.iter()
                    .filter(|(k, _)| !k.starts_with("__"))
                    .map(|(_, v)| v.clone())
                    .collect(),
            )),
            _ => Err("values expects a map".to_string()),
        })(),
        "str" => (|| {
            if pos_args.len() != 1 {
                return Err(format!("str expects 1 argument, got {}", pos_args.len()));
            }
            Ok(Value::Str(match &pos_args[0] {
                Value::Str(s) => s.clone(),
                v => v.to_display_string(),
            }))
        })(),
        "int" => (|| match pos_args.first() {
            Some(v) => match v {
                Value::Float(x) => Ok(Value::Int(*x as i128)),
                Value::Str(s) => Ok(bigint_to_value(crate::stdlib::parse_raw_bigint(s.trim())?)),
                _ => Ok(bigint_to_value(value_to_bigint(v)?)),
            },
            None => Err("int expects 1 argument".to_string()),
        })(),
        "float" => (|| match pos_args.first() {
            Some(v) => Ok(Value::Float(value_to_f64(v)?)),
            None => Err("float expects 1 argument".to_string()),
        })(),
        "bytes" => (|| match pos_args.first() {
            Some(v) => Ok(Value::Bytes(v.as_bytes()?)),
            None => Err("bytes expects 1 argument".to_string()),
        })(),
        "bits" => (|| {
            if pos_args.len() < 2 {
                return Err("bits(x, n) expects 2 arguments".to_string());
            }
            let n_i = pos_args[1].as_i128()?;
            if n_i <= 0 || n_i > 65_536 {
                return Err(format!("bits(x, n) width must be in 1..=65536, got {n_i}"));
            }
            let n = n_i as usize;
            let b = value_to_bigint(&pos_args[0])?;
            if b.is_negative() {
                return Err("bits(x, n) expects a non-negative integer".to_string());
            }
            if b.bits() > n as u64 {
                return Err(format!(
                    "bits(x, n): {b} does not fit in {n} bits (no silent truncation; reduce x modulo 2^{n} first if truncation is intended)"
                ));
            }
            let masked = b;
            if n == 8 {
                Ok(Value::Int(masked.to_i128().unwrap_or(0)))
            } else {
                Ok(Value::Bytes(bigint_to_be_bytes_fixed(
                    &masked,
                    (n + 7) / 8,
                )))
            }
        })(),
        "set" => (|| match pos_args.first() {
            Some(Value::List(xs) | Value::Tuple(xs) | Value::Set(xs)) => {
                Ok(Value::Set(crate::stdlib::set_dedup(xs.clone())))
            }
            None => Ok(Value::Set(Vec::new())),
            _ => Err("set expects an iterable".to_string()),
        })(),
        "diff" | "set_diff" => (|| {
            if pos_args.len() != 2 {
                return Err(format!("{name}(A, B) expects 2 arguments"));
            }
            let (Value::Set(a) | Value::List(a), Value::Set(b) | Value::List(b)) =
                (&pos_args[0], &pos_args[1])
            else {
                return Err(format!("{name} expects sets or lists"));
            };
            Ok(Value::Set(crate::stdlib::set_diff_values(a, b)))
        })(),
        "sym_diff" => (|| {
            if pos_args.len() != 2 {
                return Err("sym_diff(A, B) expects 2 arguments".to_string());
            }
            let (Value::Set(a) | Value::List(a), Value::Set(b) | Value::List(b)) =
                (&pos_args[0], &pos_args[1])
            else {
                return Err("sym_diff expects sets or lists".to_string());
            };
            Ok(Value::Set(crate::stdlib::set_sym_diff_values(a, b)))
        })(),
        "is_subset" => (|| {
            if pos_args.len() != 2 {
                return Err("is_subset(A, B) expects 2 arguments".to_string());
            }
            let (Value::Set(a) | Value::List(a), Value::Set(b) | Value::List(b)) =
                (&pos_args[0], &pos_args[1])
            else {
                return Err("is_subset expects sets or lists".to_string());
            };
            Ok(Value::Bool(crate::stdlib::set_is_subset(a, b)))
        })(),
        "is_superset" => (|| {
            if pos_args.len() != 2 {
                return Err("is_superset(A, B) expects 2 arguments".to_string());
            }
            let (Value::Set(a) | Value::List(a), Value::Set(b) | Value::List(b)) =
                (&pos_args[0], &pos_args[1])
            else {
                return Err("is_superset expects sets or lists".to_string());
            };
            Ok(Value::Bool(crate::stdlib::set_is_subset(b, a)))
        })(),
        "list" => (|| match pos_args.first() {
            Some(v) if dist::is_range_value(v) => Ok(Value::List(dist::range_to_vec(v)?)),
            Some(Value::List(xs) | Value::Tuple(xs) | Value::Set(xs)) => Ok(Value::List(xs.clone())),
            Some(Value::Bytes(bs)) => Ok(Value::List(bs.iter().map(|b| Value::Byte(*b)).collect())),
            Some(Value::Matrix { rows, cols, data, .. }) => {
                let mut out = Vec::with_capacity(*rows);
                for r in 0..*rows {
                    out.push(Value::List(data[r * cols..(r + 1) * cols].to_vec()));
                }
                Ok(Value::List(out))
            }
            Some(Value::Str(s)) => Ok(Value::List(s.chars().map(|c| Value::Str(c.to_string())).collect())),
            None => Ok(Value::List(Vec::new())),
            _ => Err("list expects an iterable".to_string()),
        })(),
        _ => return None,
    };
    Some(res)
}
