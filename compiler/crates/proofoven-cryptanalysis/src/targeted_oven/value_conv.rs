//! Conversion between evaluated `.oven` `Value`s, JSON, and concrete targets.

use crate::targeted::{
    parse_bigint, ConcreteTarget, CustomSBoxTarget, DiscreteLogTarget, EcdsaHnpTarget,
    EcdsaPublicKey, EcdsaSample, RsaBroadcastTarget, RsaCommonModulusTarget, RsaCongruence,
    RsaKeyTarget, RsaModuliTarget, SmallLweTarget,
};
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use proofoven_eval::Value;
use serde_json::Value as JsonValue;
use std::collections::BTreeMap;

pub fn value_to_json(v: &Value) -> JsonValue {
    match v {
        Value::Unit => JsonValue::Null,
        Value::Bool(b) => JsonValue::Bool(*b),
        Value::Byte(b) => JsonValue::from(*b),
        Value::Int(n) => serde_json::json!(n),
        Value::BigInt(b) => JsonValue::String(format!("0x{:x}", b)),
        Value::Float(f) => serde_json::json!(f),
        Value::Str(s) => JsonValue::String(s.clone()),
        Value::Bytes(bs) | Value::Bits { bytes: bs, .. } => {
            let mut s = String::from("0x");
            for b in bs {
                s.push_str(&format!("{b:02x}"));
            }
            JsonValue::String(s)
        }
        Value::GfElem { val, .. } => serde_json::json!(val),
        Value::ModInt { val, .. } => JsonValue::String(format!("0x{:x}", val)),
        Value::Matrix {
            rows,
            cols,
            data,
            ..
        } => {
            let mut out = Vec::with_capacity(*rows);
            for r in 0..*rows {
                let mut row = Vec::with_capacity(*cols);
                for c in 0..*cols {
                    if let Some(x) = data.get(r * cols + c) {
                        row.push(value_to_json(x));
                    }
                }
                out.push(JsonValue::Array(row));
            }
            JsonValue::Array(out)
        }
        Value::Lattice(lat) => {
            let rows: Vec<JsonValue> = lat
                .rows()
                .into_iter()
                .map(|r| {
                    JsonValue::Array(
                        r.into_iter()
                            .map(|x| JsonValue::String(x.to_string()))
                            .collect(),
                    )
                })
                .collect();
            let mut obj = serde_json::Map::new();
            obj.insert("rank".to_string(), serde_json::json!(lat.rank));
            obj.insert("dim".to_string(), serde_json::json!(lat.dim));
            if let Some(q) = &lat.modulus {
                obj.insert("modulus".to_string(), JsonValue::String(q.to_string()));
            }
            obj.insert("basis".to_string(), JsonValue::Array(rows));
            JsonValue::Object(obj)
        }
        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => {
            JsonValue::Array(xs.iter().map(value_to_json).collect())
        }
        Value::Map(m) => {
            let mut obj = serde_json::Map::new();
            for (k, val) in m {
                if k == "__type" {
                    continue;
                }
                obj.insert(k.clone(), value_to_json(val));
            }
            JsonValue::Object(obj)
        }
        Value::Struct { name, fields } => {
            let mut obj = serde_json::Map::new();
            obj.insert("__struct".to_string(), JsonValue::String(name.clone()));
            for (k, val) in fields {
                obj.insert(k.clone(), value_to_json(val));
            }
            JsonValue::Object(obj)
        }
        Value::Range {
            start,
            end,
            inclusive,
            step,
        } => serde_json::json!({
            "start": start.to_string(),
            "end": end.to_string(),
            "inclusive": inclusive,
            "step": step.to_string(),
        }),
        Value::PartyViewVal(_)
        | Value::Closure { .. }
        | Value::BuiltinFn(_)
        | Value::Inverse { .. }
        | Value::ProtocolRef(_) => JsonValue::Null,
    }
}

pub(super) fn map_big(map: &BTreeMap<String, Value>, key: &str) -> Option<BigInt> {
    match map.get(key)? {
        Value::BigInt(b) => Some(b.clone()),
        Value::Int(n) => Some(BigInt::from(*n)),
        Value::Byte(b) => Some(BigInt::from(*b)),
        Value::Str(s) => parse_bigint(s).ok(),
        Value::ModInt { val, .. } => Some(val.clone()),
        _ => None,
    }
}

fn map_str<'a>(map: &'a BTreeMap<String, Value>, key: &str) -> Option<&'a str> {
    match map.get(key)? {
        Value::Str(s) => Some(s.as_str()),
        _ => None,
    }
}

fn partial_hint_from_value(v: &Value) -> Option<crate::targeted::PartialPrimeHint> {
    let Value::Map(m) = v else { return None };
    Some(crate::targeted::PartialPrimeHint {
        bits: map_big(m, "bits").and_then(|b| b.to_usize())?,
        value: map_big(m, "value")?,
        p_bits: map_big(m, "p_bits").and_then(|b| b.to_usize()),
    })
}

fn ecdsa_hnp_from_map(m: &BTreeMap<String, Value>) -> Option<EcdsaHnpTarget> {
    let q = map_big(m, "curve_order_q").or_else(|| map_big(m, "q"))?;
    let items = match m.get("samples").or_else(|| m.get("signatures"))? {
        Value::List(items) => items,
        _ => return None,
    };
    let samples: Vec<EcdsaSample> = items
        .iter()
        .filter_map(ecdsa_sample_from_value)
        .collect();
    if samples.is_empty() {
        return None;
    }
    let mut public_key = None;
    if let Some(Value::Map(pm)) = m.get("public_key") {
        public_key = Some(EcdsaPublicKey {
            curve: map_str(pm, "curve").unwrap_or("P256").to_string(),
            x: map_big(pm, "x"),
            y: map_big(pm, "y"),
            exp: map_big(pm, "exp"),
            inf: matches!(pm.get("inf"), Some(Value::Bool(true))),
        });
    }
    Some(EcdsaHnpTarget {
        label: map_str(m, "label").map(str::to_string),
        curve_order_q: q,
        samples,
        leaked_msb_bits: map_big(m, "leaked_msb_bits").and_then(|b| b.to_usize()),
        leaked_lsb_bits: map_big(m, "leaked_lsb_bits").and_then(|b| b.to_usize()),
        public_key,
        bkz_block_size: map_big(m, "bkz_block_size").and_then(|b| b.to_usize()),
    })
}

fn rsa_key_from_map(m: &BTreeMap<String, Value>) -> Option<RsaKeyTarget> {
    let n = map_big(m, "n")?;
    let e = map_big(m, "e")?;
    let mut t = RsaKeyTarget::public(n, e);
    t.label = map_str(m, "label").map(str::to_string);
    t.c = map_big(m, "c");
    t.p = map_big(m, "p");
    t.q = map_big(m, "q");
    t.d = map_big(m, "d");
    t.dp = map_big(m, "dp");
    t.dq = map_big(m, "dq");
    t.qinv = map_big(m, "qinv");
    if let Some(Value::List(items)) = m.get("primes").or_else(|| m.get("factors")) {
        t.primes = items.iter().filter_map(bigint_from_value).collect();
    }
    t.partial_p_msb = m.get("partial_p_msb").and_then(partial_hint_from_value);
    t.partial_p_lsb = m.get("partial_p_lsb").and_then(partial_hint_from_value);
    t.partial_d_msb = m.get("partial_d_msb").and_then(partial_hint_from_value);
    t.partial_d_lsb = m.get("partial_d_lsb").and_then(partial_hint_from_value);
    t.partial_dp_msb = m.get("partial_dp_msb").and_then(partial_hint_from_value);
    t.partial_dp_lsb = m.get("partial_dp_lsb").and_then(partial_hint_from_value);
    t.partial_dq_msb = m.get("partial_dq_msb").and_then(partial_hint_from_value);
    t.partial_dq_lsb = m.get("partial_dq_lsb").and_then(partial_hint_from_value);
    t.faulty_signature = map_big(m, "faulty_signature").or_else(|| map_big(m, "faulty_s"));
    t.signature = map_big(m, "signature").or_else(|| map_big(m, "s"));
    t.message = map_big(m, "message").or_else(|| map_big(m, "m"));
    t.related_c = map_big(m, "related_c").or_else(|| map_big(m, "c2"));
    t.related_delta = map_big(m, "related_delta").or_else(|| map_big(m, "delta"));
    t.pad_bits = map_big(m, "pad_bits").and_then(|b| b.to_usize());
    t.message_prefix = map_big(m, "message_prefix").or_else(|| map_big(m, "prefix"));
    t.message_prefix_shift = map_big(m, "message_prefix_shift")
        .or_else(|| map_big(m, "prefix_shift"))
        .and_then(|b| b.to_usize());
    Some(t)
}

fn rsa_broadcast_from_map(m: &BTreeMap<String, Value>) -> Option<RsaBroadcastTarget> {
    let e = map_big(m, "e")?.to_u32()?;
    let items = match m.get("pairs")? {
        Value::List(xs) => xs,
        _ => return None,
    };
    let mut pairs = Vec::new();
    for item in items {
        let Value::Map(pm) = item else { return None };
        pairs.push(RsaCongruence {
            c: map_big(pm, "c")?,
            n: map_big(pm, "n")?,
            a: map_big(pm, "a"),
            b: map_big(pm, "b"),
        });
    }
    Some(RsaBroadcastTarget {
        label: map_str(m, "label").map(str::to_string),
        e,
        pairs,
    })
}

fn rsa_common_modulus_from_map(m: &BTreeMap<String, Value>) -> Option<RsaCommonModulusTarget> {
    Some(RsaCommonModulusTarget {
        label: map_str(m, "label").map(str::to_string),
        n: map_big(m, "n")?,
        c1: map_big(m, "c1")?,
        e1: map_big(m, "e1")?,
        c2: map_big(m, "c2")?,
        e2: map_big(m, "e2")?,
    })
}

/// Try to interpret an evaluated `.oven` value as a concrete target.
pub fn target_from_value(v: &Value) -> Option<ConcreteTarget> {
    let Value::Map(m) = v else {
        return None;
    };
    if let Some(kind) = map_str(m, "kind") {
        return match kind {
            "rsa_key" => rsa_key_from_map(m).map(ConcreteTarget::RsaKey),
            "rsa_broadcast" => rsa_broadcast_from_map(m).map(ConcreteTarget::RsaBroadcast),
            "rsa_common_modulus" => {
                rsa_common_modulus_from_map(m).map(ConcreteTarget::RsaCommonModulus)
            }
            "rsa_moduli" => {
                let moduli = bigint_list_from_value(m.get("moduli")?)?;
                Some(ConcreteTarget::RsaModuli(RsaModuliTarget {
                    label: map_str(m, "label").map(str::to_string),
                    moduli,
                }))
            }
            "discrete_log" => Some(ConcreteTarget::DiscreteLog(DiscreteLogTarget {
                label: map_str(m, "label").map(str::to_string),
                g: map_big(m, "g")?,
                h: map_big(m, "h")?,
                p: map_big(m, "p")?,
                order: map_big(m, "order"),
                order_bound: map_big(m, "order_bound").and_then(|b| b.to_u64()),
            })),
            "ecdsa_hnp" => ecdsa_hnp_from_map(m).map(ConcreteTarget::EcdsaHnp),
            "small_lwe" => {
                let a = bigint_matrix_from_value(m.get("a")?)?;
                let b = bigint_list_from_value(m.get("b")?)?;
                Some(ConcreteTarget::SmallLwe(SmallLweTarget {
                    label: map_str(m, "label").map(str::to_string),
                    a,
                    b,
                    q: map_big(m, "q")?,
                    error_bound: map_big(m, "error_bound"),
                    secret_bound: map_big(m, "secret_bound"),
                    block_size: map_big(m, "block_size").and_then(|x| x.to_usize()),
                }))
            }
            "custom_sbox" => {
                let Value::List(table_vals) = m.get("table")? else {
                    return None;
                };
                let table: Option<Vec<u8>> = table_vals
                    .iter()
                    .map(|x| bigint_from_value(x).and_then(|b| b.to_u8()))
                    .collect();
                let table = table?;
                if table.len() < 4 {
                    return None;
                }
                Some(ConcreteTarget::CustomSBox(CustomSBoxTarget {
                    label: map_str(m, "label").map(str::to_string),
                    name: map_str(m, "name").unwrap_or("custom_sbox").to_string(),
                    table,
                    rounds: map_big(m, "rounds").and_then(|x| x.to_usize()),
                    branch_number: map_big(m, "branch_number").and_then(|x| x.to_usize()),
                }))
            }
            _ => None,
        };
    }
    // Inferred shapes.
    if let Some(t) = rsa_common_modulus_from_map(m) {
        return Some(ConcreteTarget::RsaCommonModulus(t));
    }
    if let Some(t) = rsa_broadcast_from_map(m) {
        return Some(ConcreteTarget::RsaBroadcast(t));
    }
    if let Some(moduli_val) = m.get("moduli")
        && let Some(moduli) = bigint_list_from_value(moduli_val)
    {
        return Some(ConcreteTarget::RsaModuli(RsaModuliTarget {
            label: map_str(m, "label").map(str::to_string),
            moduli,
        }));
    }
    if let Some(t) = rsa_key_from_map(m) {
        return Some(ConcreteTarget::RsaKey(t));
    }
    if let (Some(g), Some(h), Some(p)) = (map_big(m, "g"), map_big(m, "h"), map_big(m, "p")) {
        return Some(ConcreteTarget::DiscreteLog(DiscreteLogTarget {
            label: map_str(m, "label").map(str::to_string),
            g,
            h,
            p,
            order: map_big(m, "order"),
            order_bound: map_big(m, "order_bound").and_then(|b| u64::try_from(&b).ok()),
        }));
    }
    if let Some(t) = ecdsa_hnp_from_map(m) {
        return Some(ConcreteTarget::EcdsaHnp(t));
    }
    if let (Some(a_val), Some(b_val), Some(q)) =
        (m.get("a"), m.get("b"), map_big(m, "q"))
    {
        let a = bigint_matrix_from_value(a_val)?;
        let b = bigint_list_from_value(b_val)?;
        return Some(ConcreteTarget::SmallLwe(SmallLweTarget {
            label: map_str(m, "label").map(str::to_string),
            a,
            b,
            q,
            error_bound: map_big(m, "error_bound"),
            secret_bound: map_big(m, "secret_bound"),
            block_size: map_big(m, "block_size").and_then(|x| usize::try_from(&x).ok()),
        }));
    }
    if let Some(Value::List(table)) = m.get("table") {
        let bytes: Option<Vec<u8>> = table
            .iter()
            .map(|x| {
                let n = match x {
                    Value::Int(i) => u8::try_from(*i).ok(),
                    Value::Byte(b) => Some(*b),
                    _ => None,
                };
                n
            })
            .collect();
        if let Some(table) = bytes
            && table.len() >= 4
        {
            return Some(ConcreteTarget::CustomSBox(CustomSBoxTarget {
                label: map_str(m, "label").map(str::to_string),
                name: map_str(m, "name").unwrap_or("custom_sbox").to_string(),
                table,
                rounds: map_big(m, "rounds").and_then(|x| usize::try_from(&x).ok()),
                branch_number: map_big(m, "branch_number")
                    .and_then(|x| usize::try_from(&x).ok()),
            }));
        }
    }
    None
}

pub(super) fn ecdsa_sample_from_value(v: &Value) -> Option<EcdsaSample> {
    let Value::Map(m) = v else {
        return None;
    };
    let r = map_big(m, "r")?;
    let s = map_big(m, "s")?;
    let z = map_big(m, "z").or_else(|| map_big(m, "h"))?;
    let leaked_value = map_big(m, "leaked_value")
        .or_else(|| map_big(m, "leak"))
        .or_else(|| map_big(m, "leaked"))
        .or_else(|| map_big(m, "known"));
    Some(EcdsaSample {
        r,
        s,
        z,
        leaked_value,
    })
}

fn bigint_list_from_value(v: &Value) -> Option<Vec<BigInt>> {
    match v {
        Value::List(xs) => xs.iter().map(bigint_from_value).collect(),
        _ => None,
    }
}

fn bigint_matrix_from_value(v: &Value) -> Option<Vec<Vec<BigInt>>> {
    match v {
        Value::List(rows) => rows
            .iter()
            .map(|r| bigint_list_from_value(r))
            .collect(),
        _ => None,
    }
}

pub(super) fn bigint_from_value(v: &Value) -> Option<BigInt> {
    match v {
        Value::BigInt(b) => Some(b.clone()),
        Value::Int(n) => Some(BigInt::from(*n)),
        Value::Byte(b) => Some(BigInt::from(*b)),
        Value::Str(s) => parse_bigint(s).ok(),
        Value::ModInt { val, .. } => Some(val.clone()),
        _ => None,
    }
}

