use super::gf::{gf_rotl, gf_rotr};
use super::seq_ops::{
    flatten_collect, is_callable_value, is_scalar_param_fn, map_deep_impl, map_shallow_impl,
    reshape_recursive, value_len,
};
use crate::eval::EvalSession;
use crate::stdlib::{bigint_to_value, dist, value_to_bigint, value_to_f64};
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::{One, Zero};

pub(super) fn call(
    name: &str,
    pos_args: &[Value],
    _named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        "sum" => (|| {
            let xs = match pos_args.first() {
                Some(Value::List(xs) | Value::Tuple(xs) | Value::Set(xs)) => xs,
                _ => return Err("sum(xs) expects iterable".to_string()),
            };
            if xs.iter().any(|x| matches!(x, Value::Float(_))) {
                let mut acc = 0.0f64;
                for x in xs {
                    acc += value_to_f64(x)?;
                }
                Ok(Value::Float(acc))
            } else {
                let mut acc = BigInt::zero();
                for x in xs {
                    acc += value_to_bigint(x)?;
                }
                Ok(bigint_to_value(acc))
            }
        })(),
        "prod" => (|| {
            let xs = match pos_args.first() {
                Some(Value::List(xs) | Value::Tuple(xs) | Value::Set(xs)) => xs,
                _ => return Err("prod(xs) expects iterable".to_string()),
            };
            if xs.iter().any(|x| matches!(x, Value::Float(_))) {
                let mut acc = 1.0f64;
                for x in xs {
                    acc *= value_to_f64(x)?;
                }
                Ok(Value::Float(acc))
            } else {
                let mut acc = BigInt::one();
                for x in xs {
                    acc *= value_to_bigint(x)?;
                }
                Ok(bigint_to_value(acc))
            }
        })(),
        "zip" => (|| {
            if pos_args.len() != 2 {
                return Err("zip(a, b) expects 2 arguments".to_string());
            }
            let a = match &pos_args[0] {
                Value::List(xs) | Value::Tuple(xs) => xs,
                _ => return Err("zip expects lists".to_string()),
            };
            let b = match &pos_args[1] {
                Value::List(xs) | Value::Tuple(xs) => xs,
                _ => return Err("zip expects lists".to_string()),
            };
            Ok(Value::List(
                a.iter()
                    .zip(b.iter())
                    .map(|(x, y)| Value::Tuple(vec![x.clone(), y.clone()]))
                    .collect(),
            ))
        })(),
        "len" => value_len(match pos_args.first() {
            Some(v) => v,
            None => return Some(Err("len expects 1 argument".to_string())),
        })
        .map(|n| Value::Int(n as i128)),
        "map" => (|| {
            if pos_args.len() != 2 {
                return Err("map(xs, f) expects 2 arguments".to_string());
            }
            let (seq, func) = match (&pos_args[0], &pos_args[1]) {
                (s @ (Value::List(_) | Value::Bytes(_) | Value::Matrix { .. }), f)
                    if is_callable_value(f) =>
                {
                    (s, f)
                }
                (f, s @ (Value::List(_) | Value::Bytes(_) | Value::Matrix { .. }))
                    if is_callable_value(f) =>
                {
                    (s, f)
                }
                _ => return Err("map expects a list/bytes/matrix and a callable".to_string()),
            };
            if is_scalar_param_fn(func, session) {
                map_deep_impl(seq, func, session)
            } else {
                map_shallow_impl(seq, func, session)
            }
        })(),
        "map2d" => (|| {
            if pos_args.len() != 2 {
                return Err("map2d(m, f) expects 2 arguments".to_string());
            }
            let (seq, func) = match (&pos_args[0], &pos_args[1]) {
                (s @ (Value::List(_) | Value::Matrix { .. }), f) if is_callable_value(f) => (s, f),
                (f, s @ (Value::List(_) | Value::Matrix { .. })) if is_callable_value(f) => (s, f),
                _ => return Err("map2d expects a 2D list/matrix and a callable".to_string()),
            };
            match seq {
                Value::List(rows) => {
                    let mut out = Vec::with_capacity(rows.len());
                    for row in rows {
                        out.push(map_shallow_impl(row, func, session)?);
                    }
                    Ok(Value::List(out))
                }
                Value::Matrix {
                    rows, cols, data, ..
                } => {
                    let mut out = Vec::with_capacity(*rows);
                    for r in 0..*rows {
                        let mut row_out = Vec::with_capacity(*cols);
                        for c in 0..*cols {
                            row_out.push(session.invoke_value(
                                func,
                                vec![data[r * cols + c].clone()],
                                Vec::new(),
                                Vec::new(),
                            )?);
                        }
                        out.push(Value::List(row_out));
                    }
                    Ok(Value::List(out))
                }
                other => Err(format!(
                    "map2d expects a 2D list or matrix, got {}",
                    other.type_name()
                )),
            }
        })(),
        "map_deep" => (|| {
            if pos_args.len() != 2 {
                return Err("map_deep(xs, f) expects 2 arguments".to_string());
            }
            let (seq, func) = match (&pos_args[0], &pos_args[1]) {
                (s @ (Value::List(_) | Value::Bytes(_) | Value::Matrix { .. }), f)
                    if is_callable_value(f) =>
                {
                    (s, f)
                }
                (f, s @ (Value::List(_) | Value::Bytes(_) | Value::Matrix { .. }))
                    if is_callable_value(f) =>
                {
                    (s, f)
                }
                _ => return Err("map_deep expects a list/bytes/matrix and a callable".to_string()),
            };
            map_deep_impl(seq, func, session)
        })(),
        "flatten" => (|| {
            let v = pos_args.first().ok_or("flatten(xs) expects 1 argument")?;
            let mut leaves = Vec::new();
            flatten_collect(v, &mut leaves);
            if !leaves.is_empty()
                && leaves.iter().all(|x| {
                    matches!(
                        x,
                        Value::Byte(_) | Value::GfElem { deg: 8, .. }
                    )
                })
            {
                let bs: Vec<u8> = leaves
                    .into_iter()
                    .filter_map(|x| match x {
                        Value::Byte(b) => Some(b),
                        Value::GfElem { val, .. } => Some(val as u8),
                        _ => None,
                    })
                    .collect();
                Ok(Value::Bytes(bs))
            } else {
                Ok(Value::List(leaves))
            }
        })(),
        "reshape" => (|| {
            if pos_args.len() < 2 {
                return Err("reshape(xs, r, c) or reshape(xs, [dims...]) expects at least 2 arguments".to_string());
            }
            let mut flat = Vec::new();
            flatten_collect(&pos_args[0], &mut flat);
            let dims: Vec<usize> = if pos_args.len() == 2 {
                match &pos_args[1] {
                    Value::List(ds) | Value::Tuple(ds) => ds
                        .iter()
                        .map(|d| {
                            let n = d.as_i128()?;
                            if n < 0 {
                                Err("reshape dimension must be non-negative".to_string())
                            } else {
                                Ok(n as usize)
                            }
                        })
                        .collect::<Result<Vec<_>, _>>()?,
                    other => {
                        let n = other.as_i128()?;
                        if n < 0 {
                            return Err("reshape dimension must be non-negative".to_string());
                        }
                        vec![n as usize]
                    }
                }
            } else {
                pos_args[1..]
                    .iter()
                    .map(|d| {
                        let n = d.as_i128()?;
                        if n < 0 {
                            Err("reshape dimension must be non-negative".to_string())
                        } else {
                            Ok(n as usize)
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?
            };
            if dims.is_empty() {
                return Err("reshape requires at least one dimension".to_string());
            }
            let expected: usize = dims.iter().try_fold(1usize, |acc, &d| {
                acc.checked_mul(d)
                    .ok_or_else(|| "reshape dimensions overflow".to_string())
            })?;
            if expected != flat.len() {
                return Err(format!(
                    "reshape element count mismatch: cannot reshape {} elements into {:?}",
                    flat.len(),
                    dims
                ));
            }
            Ok(reshape_recursive(&flat, &dims))
        })(),
        "rotl" => (|| {
            if pos_args.len() != 2 {
                return Err("rotl(xs, k) expects 2 arguments".to_string());
            }
            let k = pos_args[1].as_i128()?;
            match &pos_args[0] {
                Value::List(xs) => {
                    if xs.is_empty() {
                        return Ok(Value::List(Vec::new()));
                    }
                    let shift = k.rem_euclid(xs.len() as i128) as usize;
                    let mut out = xs.clone();
                    out.rotate_left(shift);
                    Ok(Value::List(out))
                }
                Value::Bytes(bs) => {
                    if bs.is_empty() {
                        return Ok(Value::Bytes(Vec::new()));
                    }
                    let shift = k.rem_euclid(bs.len() as i128) as usize;
                    let mut out = bs.clone();
                    out.rotate_left(shift);
                    Ok(Value::Bytes(out))
                }
                Value::Byte(b) => {
                    let shift = k.rem_euclid(8) as u32;
                    Ok(Value::Byte(b.rotate_left(shift)))
                }
                Value::GfElem { val, deg, poly } => Ok(Value::GfElem {
                    val: gf_rotl(*val, *deg, k),
                    deg: *deg,
                    poly: *poly,
                }),
                Value::Int(n) => {
                    let shift = k.rem_euclid(64) as u32;
                    Ok(Value::Int(((*n as u64).rotate_left(shift)) as i128))
                }
                other => Err(format!("rotl unsupported for {}", other.type_name())),
            }
        })(),
        "rotr" => (|| {
            if pos_args.len() != 2 {
                return Err("rotr(xs, k) expects 2 arguments".to_string());
            }
            let k = pos_args[1].as_i128()?;
            match &pos_args[0] {
                Value::List(xs) => {
                    if xs.is_empty() {
                        return Ok(Value::List(Vec::new()));
                    }
                    let shift = k.rem_euclid(xs.len() as i128) as usize;
                    let mut out = xs.clone();
                    out.rotate_right(shift);
                    Ok(Value::List(out))
                }
                Value::Bytes(bs) => {
                    if bs.is_empty() {
                        return Ok(Value::Bytes(Vec::new()));
                    }
                    let shift = k.rem_euclid(bs.len() as i128) as usize;
                    let mut out = bs.clone();
                    out.rotate_right(shift);
                    Ok(Value::Bytes(out))
                }
                Value::Byte(b) => {
                    let shift = k.rem_euclid(8) as u32;
                    Ok(Value::Byte(b.rotate_right(shift)))
                }
                Value::GfElem { val, deg, poly } => Ok(Value::GfElem {
                    val: gf_rotr(*val, *deg, k),
                    deg: *deg,
                    poly: *poly,
                }),
                Value::Int(n) => {
                    let shift = k.rem_euclid(64) as u32;
                    Ok(Value::Int(((*n as u64).rotate_right(shift)) as i128))
                }
                other => Err(format!("rotr unsupported for {}", other.type_name())),
            }
        })(),
        "filter" => (|| {
            if pos_args.len() != 2 {
                return Err("filter(xs, f) expects 2 arguments".to_string());
            }
            let (list, func) = match (&pos_args[0], &pos_args[1]) {
                (Value::List(xs), f) if matches!(f, Value::Closure { .. } | Value::BuiltinFn(_)) => (xs, f),
                (f, Value::List(xs)) if matches!(f, Value::Closure { .. } | Value::BuiltinFn(_)) => (xs, f),
                _ => return Err("filter expects a list and a callable".to_string()),
            };
            let mut out = Vec::new();
            for item in list {
                if session
                    .invoke_value(func, vec![item.clone()], Vec::new(), Vec::new())?
                    .as_bool()?
                {
                    out.push(item.clone());
                }
            }
            Ok(Value::List(out))
        })(),
        "fold" => (|| {
            if pos_args.len() != 3 {
                return Err("fold(xs, init, f) expects 3 arguments".to_string());
            }
            let xs = match &pos_args[0] {
                Value::List(xs) => xs,
                _ => return Err("fold first arg must be a list".to_string()),
            };
            let mut acc = pos_args[1].clone();
            let func = &pos_args[2];
            for item in xs {
                acc = session.invoke_value(func, vec![acc, item.clone()], Vec::new(), Vec::new())?;
            }
            Ok(acc)
        })(),
        "range" => (|| {
            let max_len: u128 = if session.opts.max_steps > 0 {
                (session.opts.max_steps as u128).min(dist::MAX_RANGE_MATERIALIZE as u128)
            } else {
                dist::MAX_RANGE_MATERIALIZE as u128
            };
            match pos_args.len() {
                1 => {
                    let end = pos_args[0].as_i128()?;
                    let count = dist::range_len(0, end, false);
                    if count > max_len {
                        return Err(format!("range length {count} exceeds limit ({max_len})"));
                    }
                    Ok(Value::List((0..end).map(Value::Int).collect()))
                }
                2 => {
                    let start = pos_args[0].as_i128()?;
                    let end = pos_args[1].as_i128()?;
                    let count = dist::range_len(start, end, false);
                    if count > max_len {
                        return Err(format!("range length {count} exceeds limit ({max_len})"));
                    }
                    Ok(Value::List((start..end).map(Value::Int).collect()))
                }
                3 => {
                    let start = pos_args[0].as_i128()?;
                    let end = pos_args[1].as_i128()?;
                    let step = pos_args[2].as_i128()?;
                    if step == 0 {
                        return Err("range step cannot be 0".to_string());
                    }
                    let mut out = Vec::new();
                    let mut cur = start;
                    if step > 0 {
                        while cur < end {
                            if (out.len() as u128) >= max_len {
                                return Err(format!("range length exceeds limit ({max_len})"));
                            }
                            out.push(Value::Int(cur));
                            match cur.checked_add(step) {
                                Some(next) => cur = next,
                                None => break,
                            }
                        }
                    } else {
                        while cur > end {
                            if (out.len() as u128) >= max_len {
                                return Err(format!("range length exceeds limit ({max_len})"));
                            }
                            out.push(Value::Int(cur));
                            match cur.checked_add(step) {
                                Some(next) => cur = next,
                                None => break,
                            }
                        }
                    }
                    Ok(Value::List(out))
                }
                _ => Err("range expects 1..=3 arguments".to_string()),
            }
        })(),
        _ => return None,
    };
    Some(res)
}
