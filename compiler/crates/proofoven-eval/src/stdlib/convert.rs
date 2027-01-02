use super::crypto;
use crate::value::Value;
use num_bigint::{BigInt, Sign};
use num_traits::{Signed, ToPrimitive};
use std::collections::BTreeMap;


/// Default 256-bit prime used for generic `F_p` / Shamir / Poseidon2 when no explicit prime is passed.
/// This is the BN254 scalar field prime (widely used in ZK circuits).
pub fn default_field_prime() -> BigInt {
    static P: std::sync::OnceLock<BigInt> = std::sync::OnceLock::new();
    // BN254 scalar field prime: 0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001
    const BN254_FR_BE: [u8; 32] = [
        0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29,
        0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58, 0x5d,
        0x28, 0x33, 0xe8, 0x48, 0x79, 0xb9, 0x70, 0x91,
        0x43, 0xe1, 0xf5, 0x93, 0xf0, 0x00, 0x00, 0x01,
    ];
    P.get_or_init(|| BigInt::from_bytes_be(Sign::Plus, &BN254_FR_BE))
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
        Value::Bits { bytes, .. } => Ok(BigInt::from_bytes_be(Sign::Plus, bytes)),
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

/// Injective canonical serialization with explicit type tag, sign byte, and length framing.
/// Used for multi-arg hashing, structured/integer values, `transcript_encode`, and `merkle_root`.
pub fn value_to_bytes_compact_tagged(v: &Value) -> Result<Vec<u8>, String> {
    fn push_len_bytes(out: &mut Vec<u8>, tag: u8, bytes: &[u8]) {
        out.push(tag);
        out.extend_from_slice(&(bytes.len() as u64).to_be_bytes());
        out.extend_from_slice(bytes);
    }
    fn push_signed_bigint(out: &mut Vec<u8>, tag: u8, b: &BigInt) {
        let (sign, mag) = b.to_bytes_be();
        out.push(tag);
        out.push(if sign == Sign::Minus { 0x01 } else { 0x00 });
        out.extend_from_slice(&(mag.len() as u64).to_be_bytes());
        out.extend_from_slice(&mag);
    }
    let mut out = Vec::new();
    match v {
        Value::Unit => out.push(0x00),
        Value::Bool(b) => {
            out.push(0x01);
            out.push(if *b { 1 } else { 0 });
        }
        Value::Byte(b) => {
            out.push(0x02);
            out.push(*b);
        }
        Value::Int(n) => push_signed_bigint(&mut out, 0x03, &BigInt::from(*n)),
        Value::BigInt(b) => push_signed_bigint(&mut out, 0x03, b),
        Value::Float(x) => {
            let bits = if *x == 0.0 {
                0.0f64.to_bits()
            } else {
                x.to_bits()
            };
            out.push(0x04);
            out.extend_from_slice(&bits.to_be_bytes());
        }
        Value::Bytes(bs) => push_len_bytes(&mut out, 0x05, bs),
        Value::Bits { width, bytes } => {
            out.push(0x11);
            out.extend_from_slice(&(*width as u64).to_be_bytes());
            out.extend_from_slice(&(bytes.len() as u64).to_be_bytes());
            out.extend_from_slice(bytes);
        }
        Value::Struct { name, fields } => {
            out.push(0x12);
            push_len_bytes(&mut out, 0x06, name.as_bytes());
            out.extend_from_slice(&(fields.len() as u64).to_be_bytes());
            for (k, val) in fields {
                push_len_bytes(&mut out, 0x06, k.as_bytes());
                let enc = value_to_bytes_compact_tagged(val)?;
                out.extend_from_slice(&(enc.len() as u64).to_be_bytes());
                out.extend_from_slice(&enc);
            }
        }
        Value::Range {
            start,
            end,
            inclusive,
            step,
        } => {
            out.push(0x13);
            out.extend_from_slice(&start.to_be_bytes());
            out.extend_from_slice(&end.to_be_bytes());
            out.push(if *inclusive { 1 } else { 0 });
            out.extend_from_slice(&step.to_be_bytes());
        }
        Value::Str(s) => push_len_bytes(&mut out, 0x06, s.as_bytes()),
        Value::GfElem { val, deg, poly } => {
            out.push(0x07);
            out.push(*deg);
            out.extend_from_slice(&poly.to_be_bytes());
            out.extend_from_slice(&val.to_be_bytes());
        }
        Value::ModInt { val, modulus } => {
            push_signed_bigint(&mut out, 0x08, val);
            push_signed_bigint(&mut out, 0x08, modulus);
        }
        Value::Matrix {
            rows, cols, data, ..
        } => {
            out.push(0x09);
            out.extend_from_slice(&(*rows as u64).to_be_bytes());
            out.extend_from_slice(&(*cols as u64).to_be_bytes());
            for item in data {
                let enc = value_to_bytes_compact_tagged(item)?;
                out.extend_from_slice(&(enc.len() as u64).to_be_bytes());
                out.extend_from_slice(&enc);
            }
        }
        Value::Lattice(lat) => {
            out.push(0x0a);
            out.extend_from_slice(&(lat.rank as u64).to_be_bytes());
            out.extend_from_slice(&(lat.dim as u64).to_be_bytes());
            for item in &lat.basis {
                push_signed_bigint(&mut out, 0x03, item);
            }
        }
        Value::List(xs) => {
            out.push(0x0b);
            out.extend_from_slice(&(xs.len() as u64).to_be_bytes());
            for item in xs {
                let enc = value_to_bytes_compact_tagged(item)?;
                out.extend_from_slice(&(enc.len() as u64).to_be_bytes());
                out.extend_from_slice(&enc);
            }
        }
        Value::Tuple(xs) => {
            out.push(0x0c);
            out.extend_from_slice(&(xs.len() as u64).to_be_bytes());
            for item in xs {
                let enc = value_to_bytes_compact_tagged(item)?;
                out.extend_from_slice(&(enc.len() as u64).to_be_bytes());
                out.extend_from_slice(&enc);
            }
        }
        Value::Set(xs) => {
            let mut items = Vec::with_capacity(xs.len());
            for item in xs {
                items.push(value_to_bytes_compact_tagged(item)?);
            }
            items.sort();
            items.dedup();
            out.push(0x0d);
            out.extend_from_slice(&(items.len() as u64).to_be_bytes());
            for enc in items {
                out.extend_from_slice(&(enc.len() as u64).to_be_bytes());
                out.extend_from_slice(&enc);
            }
        }
        Value::Map(m) => {
            if crypto::is_ec_point(v) {
                let pt_bytes = crypto::ec_point_to_bytes(v)?;
                let curve = crypto::ec_curve_name(v).unwrap_or("");
                out.push(0x0e);
                push_len_bytes(&mut out, 0x06, curve.as_bytes());
                push_len_bytes(&mut out, 0x05, &pt_bytes);
                return Ok(out);
            }
            out.push(0x0f);
            let type_tag = m.get("__type");
            out.push(if type_tag.is_some() { 1 } else { 0 });
            if let Some(t) = type_tag {
                let enc = value_to_bytes_compact_tagged(t)?;
                out.extend_from_slice(&(enc.len() as u64).to_be_bytes());
                out.extend_from_slice(&enc);
            }
            let entries: Vec<_> = m.iter().filter(|(k, _)| !k.starts_with("__")).collect();
            out.extend_from_slice(&(entries.len() as u64).to_be_bytes());
            for (k, val) in entries {
                push_len_bytes(&mut out, 0x06, k.as_bytes());
                let enc = value_to_bytes_compact_tagged(val)?;
                out.extend_from_slice(&(enc.len() as u64).to_be_bytes());
                out.extend_from_slice(&enc);
            }
        }
        other => {
            let s = other.to_display_string();
            push_len_bytes(&mut out, 0x10, s.as_bytes());
        }
    }
    Ok(out)
}

pub fn value_to_bytes_compact(v: &Value) -> Result<Vec<u8>, String> {
    match v {
        // Preserve raw bytes for top-level Bytes/Str so standard RFC/NIST KATs hash exact input bytes.
        Value::Bytes(bs) => Ok(bs.clone()),
        Value::Bits { bytes, .. } => Ok(bytes.clone()),
        Value::Byte(b) => Ok(vec![*b]),
        Value::Str(s) => Ok(s.as_bytes().to_vec()),
        Value::Map(_) if crypto::is_ec_point(v) => crypto::ec_point_to_bytes(v),
        // Preserve explicit sign byte, type tag, and length framing for integers and structured values.
        other => value_to_bytes_compact_tagged(other),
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
