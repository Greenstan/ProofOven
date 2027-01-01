use super::crypto;
use crate::value::Value;
use num_bigint::{BigInt, Sign};
use num_traits::{Signed, ToPrimitive, Zero};
use std::collections::BTreeMap;


/// Default 256-bit prime used for generic `F_p` / Shamir / Poseidon2 when no explicit prime is passed.
/// This is the BN254 scalar field prime (widely used in ZK circuits).
pub fn default_field_prime() -> BigInt {
    static P: std::sync::OnceLock<BigInt> = std::sync::OnceLock::new();
    P.get_or_init(|| {
        parse_raw_bigint(
            "21888242871839275222246405745257275088548364400416034343698204186575808495617",
        )
        .unwrap()
    })
    .clone()
}

pub fn parse_raw_bigint(raw: &str) -> Result<BigInt, String> {
    let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
    if let Some(neg) = cleaned.strip_prefix('-') {
        return Ok(-parse_raw_bigint(neg)?);
    }
    if let Some(hex) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
        BigInt::parse_bytes(hex.as_bytes(), 16)
            .ok_or_else(|| format!("invalid hex integer: {raw}"))
    } else if let Some(bin) = cleaned.strip_prefix("0b").or_else(|| cleaned.strip_prefix("0B")) {
        BigInt::parse_bytes(bin.as_bytes(), 2)
            .ok_or_else(|| format!("invalid binary integer: {raw}"))
    } else if let Some(oct) = cleaned.strip_prefix("0o").or_else(|| cleaned.strip_prefix("0O")) {
        BigInt::parse_bytes(oct.as_bytes(), 8)
            .ok_or_else(|| format!("invalid octal integer: {raw}"))
    } else {
        BigInt::parse_bytes(cleaned.as_bytes(), 10)
            .ok_or_else(|| format!("invalid integer: {raw}"))
    }
}

pub fn value_to_bigint(v: &Value) -> Result<BigInt, String> {
    match v {
        Value::Int(n) => Ok(BigInt::from(*n)),
        Value::Byte(b) => Ok(BigInt::from(*b)),
        Value::BigInt(b) => Ok(b.clone()),
        Value::GfElem { val, .. } => Ok(BigInt::from(*val)),
        Value::ModInt { val, .. } => Ok(val.clone()),
        Value::Bool(b) => Ok(BigInt::from(if *b { 1 } else { 0 })),
        Value::Bytes(bs) => Ok(BigInt::from_bytes_be(Sign::Plus, bs)),
        other => Err(format!("expected integer/bytes, got {}", other.type_name())),
    }
}

pub fn bigint_to_value(b: BigInt) -> Value {
    if let Some(n) = b.to_i128() {
        Value::Int(n)
    } else {
        Value::BigInt(b)
    }
}

pub fn bigint_to_be_bytes_fixed(b: &BigInt, len: usize) -> Vec<u8> {
    let non_neg = if b.is_negative() { -b } else { b.clone() };
    let (_, raw) = non_neg.to_bytes_be();
    if raw.len() >= len {
        raw[raw.len() - len..].to_vec()
    } else {
        let mut out = vec![0u8; len - raw.len()];
        out.extend_from_slice(&raw);
        out
    }
}

pub fn bigint_to_le_bytes_fixed(b: &BigInt, len: usize) -> Vec<u8> {
    let non_neg = if b.is_negative() { -b } else { b.clone() };
    let (_, raw) = non_neg.to_bytes_le();
    if raw.len() >= len {
        raw[..len].to_vec()
    } else {
        let mut out = raw;
        out.resize(len, 0u8);
        out
    }
}

pub fn value_to_f64(v: &Value) -> Result<f64, String> {
    match v {
        Value::Float(x) => Ok(*x),
        Value::Int(n) => Ok(*n as f64),
        Value::Byte(b) => Ok(*b as f64),
        Value::GfElem { val, .. } => Ok(*val as f64),
        Value::ModInt { val, .. } => val
            .to_f64()
            .ok_or_else(|| format!("ModInt {val} cannot convert to Float")),
        Value::BigInt(b) => b
            .to_f64()
            .ok_or_else(|| format!("BigInt {b} cannot convert to Float")),
        other => Err(format!("expected numeric value, got {}", other.type_name())),
    }
}

pub fn value_to_bytes_compact(v: &Value) -> Result<Vec<u8>, String> {
    match v {
        Value::Bytes(bs) => Ok(bs.clone()),
        Value::Byte(b) => Ok(vec![*b]),
        Value::Str(s) => Ok(s.as_bytes().to_vec()),
        Value::GfElem { val, deg, .. } => {
            let len = ((*deg as usize) + 7) / 8;
            Ok(bigint_to_be_bytes_fixed(&BigInt::from(*val), len.max(1)))
        }
        Value::ModInt { val, .. } => {
            if val.is_zero() {
                Ok(vec![0])
            } else {
                let (_, bs) = val.abs().to_bytes_be();
                Ok(bs)
            }
        }
        Value::Matrix { data, .. } => {
            let mut out = Vec::new();
            for x in data {
                out.extend_from_slice(&value_to_bytes_compact(x)?);
            }
            Ok(out)
        }
        Value::Lattice(lat) => {
            let mut out = Vec::new();
            for x in &lat.basis {
                if x.is_zero() {
                    out.push(0);
                } else {
                    let (_, bs) = x.abs().to_bytes_be();
                    out.extend_from_slice(&bs);
                }
            }
            Ok(out)
        }
        Value::Int(n) => {
            if *n == 0 {
                Ok(vec![0])
            } else if *n >= 0 && *n <= 0xff {
                Ok(vec![*n as u8])
            } else {
                let (_, bs) = BigInt::from(*n).to_bytes_be();
                Ok(bs)
            }
        }
        Value::BigInt(b) => {
            if b.is_zero() {
                Ok(vec![0])
            } else {
                let (_, bs) = b.abs().to_bytes_be();
                Ok(bs)
            }
        }
        Value::Bool(b) => Ok(vec![if *b { 1 } else { 0 }]),
        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => {
            let mut out = Vec::new();
            for x in xs {
                out.extend_from_slice(&value_to_bytes_compact(x)?);
            }
            Ok(out)
        }
        Value::Map(m) => {
            if crypto::is_ec_point(v) {
                return crypto::ec_point_to_bytes(v);
            }
            let mut out = Vec::new();
            for (k, val) in m {
                if k.starts_with("__") {
                    continue;
                }
                out.extend_from_slice(k.as_bytes());
                out.push(b':');
                out.extend_from_slice(&value_to_bytes_compact(val)?);
                out.push(b';');
            }
            Ok(out)
        }
        Value::Unit => Ok(Vec::new()),
        other => Ok(other.to_display_string().into_bytes()),
    }
}

pub fn make_assumption_descriptor(name: &str) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("Assumption".to_string()));
    m.insert("name".to_string(), Value::Str(name.to_string()));
    Value::Map(m)
}

pub fn make_builtin_fn(name: &str) -> Value {
    Value::BuiltinFn(name.to_string())
}

/// Wrap a namespace value so every builtin member dispatches through a deprecated
/// alias path (STD-30 one-release warnings). Data fields are preserved.
pub(super) fn alias_namespace_value(alias_prefix: &str, mut value: Value) -> Value {
    if let Value::Map(m) = &mut value {
        for (k, v) in m.iter_mut() {
            if k == "__call" {
                if let Value::Str(target) = v {
                    *target = alias_prefix.to_string();
                }
                continue;
            }
            if k.starts_with("__") {
                continue;
            }
            if let Value::BuiltinFn(name) = v {
                *name = format!("{alias_prefix}.{k}");
            }
        }
    }
    value
}

pub fn make_namespace(tag: &str, entries: Vec<(&str, Value)>) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("Namespace".to_string()));
    m.insert("__name".to_string(), Value::Str(tag.to_string()));
    for (k, v) in entries {
        m.insert(k.to_string(), v);
    }
    Value::Map(m)
}

pub fn make_domain(kind: &str, modulus: Option<BigInt>) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("Domain".to_string()));
    m.insert("kind".to_string(), Value::Str(kind.to_string()));
    if let Some(p) = modulus {
        m.insert("modulus".to_string(), bigint_to_value(p));
    }
    Value::Map(m)
}

pub fn make_array_domain(elem: Value, len: usize) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("ArrayDomain".to_string()));
    m.insert("elem".to_string(), elem);
    m.insert("len".to_string(), Value::Int(len as i128));
    Value::Map(m)
}

pub fn is_domain(v: &Value) -> bool {
    matches!(
        v,
        Value::Map(m) if matches!(
            m.get("__type"),
            Some(Value::Str(t)) if matches!(
                t.as_str(),
                "Domain" | "ArrayDomain" | "BitsDomain" | "SetDomain" | "ModRing" | "GFField"
            )
        )
    )
}
