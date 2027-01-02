use super::{crypto, text_bytes};
use crate::value::Value;
use std::collections::BTreeSet;

fn push_len_prefixed(out: &mut String, part: &str) {
    use std::fmt::Write;
    let _ = write!(out, "{}:{part}", part.len());
}

fn format_key_string(v: &Value, strict_byte: bool) -> String {
    match v {
        Value::Unit => "u:".to_string(),
        Value::Bool(b) => format!("b:{b}"),
        Value::Int(n) => format!("i:{n}"),
        Value::Byte(b) => {
            if strict_byte {
                format!("u8:{b}")
            } else {
                format!("i:{b}")
            }
        }
        Value::BigInt(b) => format!("i:{b}"),
        Value::Float(x) => {
            let bits = if *x == 0.0 {
                0.0f64.to_bits()
            } else {
                x.to_bits()
            };
            format!("f:{bits:016x}")
        }
        Value::Str(s) => format!("s:{}:{s}", s.len()),
        Value::Bytes(bs) => format!("x:{}", text_bytes::hex_encode(bs)),
        Value::Bits { width, bytes } => {
            if !strict_byte && *width == bytes.len().saturating_mul(8) {
                format!("x:{}", text_bytes::hex_encode(bytes))
            } else {
                format!("bits:{width}:{}", text_bytes::hex_encode(bytes))
            }
        }
        Value::Struct { name, fields } => {
            let mut out = format!("struct:{}:{name}:{{", name.len());
            for (i, (k, val)) in fields.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_len_prefixed(&mut out, k);
                out.push('=');
                let vk = format_key_string(val, strict_byte);
                push_len_prefixed(&mut out, &vk);
            }
            out.push('}');
            out
        }
        Value::Range {
            start,
            end,
            inclusive,
            step,
        } => format!("range:{start}:{end}:{inclusive}:{step}"),
        Value::GfElem { val, deg, poly } => format!("gf:{deg}:{poly}:{val}"),
        Value::ModInt { val, modulus } => format!("zm:{modulus}:{val}"),
        Value::Lattice(lat) => {
            let h = proofoven_lattice::hnf(&lat.rows());
            let mut s = format!("lat:{}:{}:", lat.rank, lat.dim);
            for (r, row) in h.iter().enumerate() {
                if r > 0 {
                    s.push(';');
                }
                for (c, x) in row.iter().enumerate() {
                    if c > 0 {
                        s.push(',');
                    }
                    s.push_str(&x.to_string());
                }
            }
            s
        }
        Value::Matrix {
            rows, cols, data, ..
        } => {
            let mut out = format!("mat:{rows}:{cols}:[");
            for (i, item) in data.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let k = format_key_string(item, strict_byte);
                push_len_prefixed(&mut out, &k);
            }
            out.push(']');
            out
        }
        Value::List(xs) => {
            let mut out = String::from("l:[");
            for (i, item) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let k = format_key_string(item, strict_byte);
                push_len_prefixed(&mut out, &k);
            }
            out.push(']');
            out
        }
        Value::Tuple(xs) => {
            let mut out = String::from("t:(");
            for (i, item) in xs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let k = format_key_string(item, strict_byte);
                push_len_prefixed(&mut out, &k);
            }
            out.push(')');
            out
        }
        Value::Set(xs) => {
            let mut keys: Vec<String> = xs
                .iter()
                .map(|x| format_key_string(x, strict_byte))
                .collect();
            keys.sort();
            keys.dedup();
            let mut out = String::from("{");
            for (i, k) in keys.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_len_prefixed(&mut out, k);
            }
            out.push('}');
            out
        }
        Value::Map(m) => {
            if crypto::is_ec_point(v) {
                if let Ok(bs) = crypto::ec_point_to_bytes(v) {
                    return format!("ec:{}", text_bytes::hex_encode(&bs));
                }
            }
            let mut out = String::from("m:{");
            for (i, (k, val)) in m.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_len_prefixed(&mut out, k);
                out.push('=');
                let vk = format_key_string(val, strict_byte);
                push_len_prefixed(&mut out, &vk);
            }
            out.push('}');
            out
        }
        Value::Closure {
            params,
            body,
            captured,
        } => {
            let mut out = String::from("c:(");
            for (i, p) in params.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_len_prefixed(&mut out, &p.name);
            }
            out.push_str(")|");
            let body_dbg = format!("{body:?}");
            push_len_prefixed(&mut out, &body_dbg);
            out.push_str("|{");
            for (i, (k, val)) in captured.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_len_prefixed(&mut out, k);
                out.push('=');
                let vk = format_key_string(val, strict_byte);
                push_len_prefixed(&mut out, &vk);
            }
            out.push('}');
            out
        }
        Value::BuiltinFn(name) => format!("fn:{}:{name}", name.len()),
        Value::Inverse {
            target,
            wrt,
            remap,
            display,
        } => {
            let tk = format_key_string(target, strict_byte);
            let wk = wrt.clone().unwrap_or_default();
            let rk = remap
                .as_ref()
                .map(|r| r.iter().map(|i| i.to_string()).collect::<Vec<_>>().join(","))
                .unwrap_or_default();
            format!("inv:{}:{tk}:{}:{wk}:{}:{rk}:{}:{display}", tk.len(), wk.len(), rk.len(), display.len())
        }
        Value::ProtocolRef(name) => format!("proto:{}:{name}", name.len()),
        Value::PartyViewVal(pv) => {
            let dbg = format!("{pv:?}");
            format!("pv:{}:{dbg}", dbg.len())
        }
    }
}

pub(super) fn strict_value_key_string(v: &Value) -> String {
    format_key_string(v, true)
}

pub fn set_dedup(items: Vec<Value>) -> Vec<Value> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        if seen.insert(value_key_string(&item)) {
            out.push(item);
        }
    }
    out
}

pub fn set_diff_values(a: &[Value], b: &[Value]) -> Vec<Value> {
    let b_keys: BTreeSet<String> = b.iter().map(value_key_string).collect();
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for x in a {
        let k = value_key_string(x);
        if !b_keys.contains(&k) && seen.insert(k) {
            out.push(x.clone());
        }
    }
    out
}

pub fn set_sym_diff_values(a: &[Value], b: &[Value]) -> Vec<Value> {
    let a_keys: BTreeSet<String> = a.iter().map(value_key_string).collect();
    let b_keys: BTreeSet<String> = b.iter().map(value_key_string).collect();
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for x in a {
        let k = value_key_string(x);
        if !b_keys.contains(&k) && seen.insert(k) {
            out.push(x.clone());
        }
    }
    for y in b {
        let k = value_key_string(y);
        if !a_keys.contains(&k) && seen.insert(k) {
            out.push(y.clone());
        }
    }
    out
}

pub fn set_is_subset(a: &[Value], b: &[Value]) -> bool {
    if a.is_empty() {
        return true;
    }
    let b_keys: BTreeSet<String> = b.iter().map(value_key_string).collect();
    a.iter().all(|x| b_keys.contains(&value_key_string(x)))
}

pub fn set_is_proper_subset(a: &[Value], b: &[Value]) -> bool {
    let a_keys: BTreeSet<String> = a.iter().map(value_key_string).collect();
    let b_keys: BTreeSet<String> = b.iter().map(value_key_string).collect();
    a_keys.len() < b_keys.len() && a_keys.iter().all(|k| b_keys.contains(k))
}

pub fn value_key_string(v: &Value) -> String {
    format_key_string(v, false)
}
