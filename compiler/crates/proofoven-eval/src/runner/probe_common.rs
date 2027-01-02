use super::probe_auth::{probe_mac_negative, probe_sig_negative};
use super::probe_hash_commit::{probe_commitment_negative, probe_hash_negative};
use super::probe_pke_kem::{probe_kem_negative, probe_pke_negative};
use super::probe_symenc::probe_symenc_negative;
use super::scheme_helpers::{
    bind_output_into_params, build_method_args, call_scheme_method, destructure_pair,
    sample_canon_type, sample_missing_params,
};
use crate::eval::EvalSession;
use crate::stdlib;
use crate::value::Value;
use num_bigint::BigInt;
use proofoven_ir::schemes::{InferredRoles, SchemeInfo, SchemeKind, SchemeMethodInfo};
use proofoven_ir::type_canon::CanonType;
use rand::RngCore;
use std::collections::BTreeMap;

// ===========================================================================
// Negative / Forgery / Tampering / Collision / Key-Independence Probes
// ===========================================================================

/// Mutate `val` into a guaranteed-distinct value of the same runtime type and shape.
pub(super) fn tamper_value(val: &Value) -> Option<Value> {
    match val {
        Value::Bool(b) => Some(Value::Bool(!b)),
        Value::Byte(b) => Some(Value::Byte(b ^ 0x01)),
        Value::Int(n) => Some(Value::Int(n ^ 1)),
        Value::BigInt(b) => Some(Value::BigInt(b + BigInt::from(1))),
        Value::Bytes(bs) => {
            let mut out = bs.clone();
            if let Some(last) = out.last_mut() {
                *last ^= 0x01;
            } else {
                out.push(0x01);
            }
            Some(Value::Bytes(out))
        }
        Value::Bits { width, bytes } => {
            if *width == 0 {
                return None;
            }
            let mut out = bytes.clone();
            if let Some(last) = out.last_mut() {
                *last ^= 0x01;
            }
            Value::mask_bits_msb(*width, &mut out);
            Some(Value::Bits {
                width: *width,
                bytes: out,
            })
        }
        Value::Struct { name, fields } => {
            for (k, v) in fields {
                if let Some(mutated) = tamper_value(v) {
                    let mut out = fields.clone();
                    out.insert(k.clone(), mutated);
                    return Some(Value::Struct {
                        name: name.clone(),
                        fields: out,
                    });
                }
            }
            None
        }
        Value::Str(s) => {
            if s.is_empty() {
                Some(Value::Str("x".to_string()))
            } else {
                let mut chars: Vec<char> = s.chars().collect();
                chars[0] = if chars[0] == 'a' { 'b' } else { 'a' };
                Some(Value::Str(chars.into_iter().collect()))
            }
        }
        Value::ModInt { val, modulus } => {
            if *modulus > BigInt::from(1) {
                Some(Value::ModInt {
                    val: (val + BigInt::from(1)) % modulus,
                    modulus: modulus.clone(),
                })
            } else {
                None
            }
        }
        Value::GfElem { val, deg, poly } => Some(Value::GfElem {
            val: val ^ 1,
            deg: *deg,
            poly: *poly,
        }),
        Value::List(xs) => {
            for (idx, item) in xs.iter().enumerate() {
                if let Some(mutated) = tamper_value(item) {
                    let mut out = xs.clone();
                    out[idx] = mutated;
                    return Some(Value::List(out));
                }
            }
            None
        }
        Value::Tuple(xs) => {
            for (idx, item) in xs.iter().enumerate() {
                if let Some(mutated) = tamper_value(item) {
                    let mut out = xs.clone();
                    out[idx] = mutated;
                    return Some(Value::Tuple(out));
                }
            }
            None
        }
        _ => None,
    }
}

/// Produce distinct tampered variants for `val`. For tuples with `>= 2` elements
/// (such as AEAD `(ct, tag)`), yields both a ciphertext-tampered and a tag-tampered variant.
pub(super) fn tamper_value_variants(val: &Value) -> Vec<(String, Value)> {
    if let Value::Tuple(xs) = val {
        if xs.len() >= 2 {
            let mut variants = Vec::new();
            if let Some(m0) = tamper_value(&xs[0]) {
                let mut t = xs.clone();
                t[0] = m0;
                variants.push(("tampered_elem0".to_string(), Value::Tuple(t)));
            }
            let last_idx = xs.len() - 1;
            if let Some(ml) = tamper_value(&xs[last_idx]) {
                let mut t = xs.clone();
                t[last_idx] = ml;
                variants.push((format!("tampered_elem{last_idx}"), Value::Tuple(t)));
            }
            if !variants.is_empty() {
                return variants;
            }
        }
    }
    tamper_value(val)
        .map(|v| vec![("tampered".to_string(), v)])
        .unwrap_or_default()
}

/// Sample a value of type `ty` guaranteed distinct from `original` (falling back to `tamper_value`).
pub(super) fn sample_distinct_value(
    ty: &CanonType,
    original: &Value,
    session: &mut EvalSession,
) -> Option<Value> {
    for _ in 0..16 {
        let sampled = match (ty, original) {
            (CanonType::Bytes, Value::Bytes(bs)) if !bs.is_empty() => {
                let mut buf = vec![0u8; bs.len()];
                session.rng.fill_bytes(&mut buf);
                Ok(Value::Bytes(buf))
            }
            _ => sample_canon_type(ty, session),
        };
        if let Ok(cand) = sampled {
            if !stdlib::values_strict_equal(&cand, original) {
                return Some(cand);
            }
        }
    }
    tamper_value(original)
}

/// Returns `true` when an authentication tag or signature value has enough width (>= 32 bits
/// or composite) that a single false acceptance cannot be a random 1-byte collision.
pub(super) fn is_large_auth_value(val: &Value) -> bool {
    match val {
        Value::Bytes(bs) => bs.len() >= 4,
        Value::Bits { width, .. } => *width >= 32,
        Value::Str(s) => s.len() >= 4,
        Value::BigInt(_) => true,
        Value::Tuple(xs) | Value::List(xs) => xs.len() >= 2 || xs.iter().any(is_large_auth_value),
        _ => false,
    }
}

pub(super) fn call_sym_decrypt(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    enc: &SchemeMethodInfo,
    dec: &SchemeMethodInfo,
    roles: &InferredRoles,
    msg_name: &str,
    bindings: &BTreeMap<String, Value>,
    ct: &Value,
) -> Result<Value, String> {
    if dec.is_alias {
        let mut dec_bindings = bindings.clone();
        dec_bindings.insert(msg_name.to_string(), ct.clone());
        let args = build_method_args(enc, &dec_bindings)?;
        let qname = format!("{}.{}", scheme.qualified_name, dec.name);
        session.call_fn(&qname, args)
    } else {
        let mut dec_bindings = bindings.clone();
        bind_output_into_params(ct, &roles.ct, &mut dec_bindings)?;
        call_scheme_method(session, scheme, dec, &dec_bindings)
    }
}

pub(super) fn generate_distinct_sym_key(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    kg: Option<&SchemeMethodInfo>,
    key_param: Option<&proofoven_ir::schemes::MethodParamInfo>,
    k1: &Value,
) -> Option<Value> {
    if let Some(kg_m) = kg {
        for _ in 0..8 {
            let mut kg_bindings = BTreeMap::new();
            let mut dummy_trace = Vec::new();
            if sample_missing_params(kg_m, &mut kg_bindings, &mut dummy_trace, session).is_ok() {
                if let Ok(k2) = call_scheme_method(session, scheme, kg_m, &kg_bindings) {
                    if !stdlib::values_strict_equal(&k2, k1) {
                        return Some(k2);
                    }
                }
            }
        }
    }
    if let Some(kp) = key_param {
        if let Some(k2) = sample_distinct_value(&kp.canon_ty, k1, session) {
            return Some(k2);
        }
    }
    tamper_value(k1)
}

pub(super) fn generate_distinct_keypair(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    kg: &SchemeMethodInfo,
    pk1: &Value,
    sk1: &Value,
    require_distinct_pk: bool,
) -> Option<(Value, Value)> {
    for _ in 0..8 {
        let mut kg_bindings = BTreeMap::new();
        let mut dummy_trace = Vec::new();
        if sample_missing_params(kg, &mut kg_bindings, &mut dummy_trace, session).is_ok() {
            if let Ok(val) = call_scheme_method(session, scheme, kg, &kg_bindings) {
                if let Ok((pk2, sk2)) = destructure_pair(val, "keygen()") {
                    let distinct = if require_distinct_pk {
                        !stdlib::values_strict_equal(&pk2, pk1)
                    } else {
                        !stdlib::values_strict_equal(&sk2, sk1)
                    };
                    if distinct {
                        return Some((pk2, sk2));
                    }
                }
            }
        }
    }
    None
}

pub(super) fn run_scheme_negative_probes(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    kind: SchemeKind,
    roles: &InferredRoles,
    has_delta: bool,
    base_seed: u64,
) -> Result<(), (u64, String, Vec<(String, Value)>)> {
    match kind {
        SchemeKind::SymEnc | SchemeKind::BlockCipher => {
            probe_symenc_negative(session, scheme, kind, roles, has_delta, base_seed)
        }
        SchemeKind::MAC => probe_mac_negative(session, scheme, roles, base_seed),
        SchemeKind::Sig => probe_sig_negative(session, scheme, roles, base_seed),
        SchemeKind::PKE => probe_pke_negative(session, scheme, roles, has_delta, base_seed),
        SchemeKind::KEM => probe_kem_negative(session, scheme, roles, base_seed),
        SchemeKind::Hash => probe_hash_negative(session, scheme, base_seed),
        SchemeKind::Commitment => probe_commitment_negative(session, scheme, roles, base_seed),
        SchemeKind::Codec => Ok(()),
    }
}

fn value_is_trivial_key(key: &Value) -> bool {
    match key {
        Value::Unit | Value::Bool(_) => true,
        Value::Byte(b) => *b <= 1,
        Value::Int(n) => *n == 0 || *n == 1 || *n == -1,
        Value::BigInt(b) => {
            *b == BigInt::from(0) || *b == BigInt::from(1) || *b == BigInt::from(-1)
        }
        Value::ModInt { val, .. } => *val == BigInt::from(0) || *val == BigInt::from(1),
        Value::Bytes(bs) => bs.is_empty() || (bs.len() == 1 && bs[0] <= 1),
        Value::Str(s) => s.is_empty(),
        _ => false,
    }
}

/// Returns `true` when `out` directly or structurally exposes a non-trivial secret `key`:
/// either any recursive sub-value equals `key`, or `key` is a `>= 4`-byte `Value::Bytes`
/// appearing as a contiguous slice inside an output `Value::Bytes`.
pub(super) fn output_exposes_secret_key(out: &Value, key: &Value) -> bool {
    if value_is_trivial_key(key) {
        return false;
    }
    if stdlib::values_strict_equal(out, key) {
        return true;
    }
    match out {
        Value::Tuple(elems) | Value::List(elems) => {
            elems.iter().any(|elem| output_exposes_secret_key(elem, key))
        }
        Value::Map(map) => map
            .iter()
            .filter(|(k, _)| !k.starts_with("__"))
            .any(|(_, v)| output_exposes_secret_key(v, key)),
        Value::Bytes(out_bs) => {
            if let Value::Bytes(key_bs) = key {
                key_bs.len() >= 4
                    && out_bs.len() >= key_bs.len()
                    && out_bs.windows(key_bs.len()).any(|w| w == key_bs.as_slice())
            } else {
                false
            }
        }
        _ => false,
    }
}

pub(super) fn record_key_exposure(
    exposed_keys: &mut Vec<Value>,
    first: &mut Option<(u64, Vec<(String, Value)>)>,
    key: &Value,
    trial_seed: u64,
    trace: &[(String, Value)],
    out_label: &str,
    out_val: &Value,
) {
    if !exposed_keys
        .iter()
        .any(|prev| stdlib::values_strict_equal(prev, key))
    {
        exposed_keys.push(key.clone());
    }
    if first.is_none() {
        let mut tv = trace.to_vec();
        tv.push((out_label.to_string(), out_val.clone()));
        *first = Some((trial_seed, tv));
    }
}
