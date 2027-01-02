use super::scheme_auto::SchemeAutoResult;
use crate::eval::EvalSession;
use crate::stdlib::{self, dist};
use crate::value::Value;
use num_bigint::{BigInt, Sign};
use proofoven_ir::schemes::{InferredRoles, SchemeInfo, SchemeKind, SchemeMethodInfo};
use proofoven_ir::type_canon::{CanonType, ModSpec};
use rand::{Rng, RngCore};
use std::collections::BTreeMap;

pub(super) fn find_method_by_role<'a>(
    scheme: &'a SchemeInfo,
    role: &str,
) -> Option<&'a SchemeMethodInfo> {
    scheme
        .methods
        .iter()
        .find(|m| m.role_key.as_deref() == Some(role))
}

fn resolve_symbolic_modulus(sym: &str, session: &EvalSession) -> Option<BigInt> {
    match session.lookup_var(sym)? {
        Value::Int(k) if k > 0 => Some(BigInt::from(k)),
        Value::BigInt(b) if b > BigInt::from(0) => Some(b),
        _ => None,
    }
}

fn can_sample_canon_type(ty: &CanonType, session: &EvalSession) -> bool {
    match ty {
        CanonType::Int
        | CanonType::Nat
        | CanonType::Bool
        | CanonType::Byte
        | CanonType::Bytes
        | CanonType::Str
        | CanonType::Unit
        | CanonType::Bits(None)
        | CanonType::Word(None) => true,
        CanonType::Bits(Some(w)) | CanonType::Word(Some(w)) => *w > 0 && *w <= 65_536,
        CanonType::ZMod(ModSpec::Const(n)) | CanonType::Field(ModSpec::Const(n)) => *n > 0,
        CanonType::ZMod(ModSpec::Symbolic(sym)) | CanonType::Field(ModSpec::Symbolic(sym)) => {
            resolve_symbolic_modulus(sym, session).is_some()
        }
        CanonType::Array(elem, Some(len)) => *len <= 4096 && can_sample_canon_type(elem, session),
        CanonType::Array(elem, None) => can_sample_canon_type(elem, session),
        CanonType::Tuple(elems) => elems.iter().all(|e| can_sample_canon_type(e, session)),
        _ => false,
    }
}

pub(super) fn sample_canon_type(ty: &CanonType, session: &mut EvalSession) -> Result<Value, String> {
    match ty {
        CanonType::ZMod(ModSpec::Const(n)) | CanonType::Field(ModSpec::Const(n)) => {
            if *n == 0 {
                return Err("cannot sample from modulus 0".to_string());
            }
            let modulus = BigInt::from(*n);
            let val = dist::sample_bigint_below(&modulus, session);
            Ok(Value::ModInt { val, modulus })
        }
        CanonType::ZMod(ModSpec::Symbolic(sym)) | CanonType::Field(ModSpec::Symbolic(sym)) => {
            let modulus = resolve_symbolic_modulus(sym, session)
                .ok_or_else(|| format!("uninstantiated symbolic modulus `{sym}`"))?;
            let val = dist::sample_bigint_below(&modulus, session);
            Ok(Value::ModInt { val, modulus })
        }
        CanonType::Byte | CanonType::Bits(Some(8)) => Ok(Value::Byte(session.rng.r#gen::<u8>())),
        CanonType::Bits(Some(w)) => {
            let bits = *w as usize;
            let nbytes = (bits + 7) / 8;
            let mut buf = vec![0u8; nbytes];
            session.rng.fill_bytes(&mut buf);
            let rem = bits % 8;
            if rem != 0 && !buf.is_empty() {
                buf[0] &= (1u8 << rem) - 1;
            }
            Ok(Value::Bytes(buf))
        }
        CanonType::Bits(None) => {
            let mut buf = vec![0u8; 16];
            session.rng.fill_bytes(&mut buf);
            Ok(Value::Bytes(buf))
        }
        CanonType::Word(Some(w)) => {
            let bits = *w as usize;
            let nbytes = (bits + 7) / 8;
            let mut buf = vec![0u8; nbytes];
            session.rng.fill_bytes(&mut buf);
            let rem = bits % 8;
            if rem != 0 && !buf.is_empty() {
                buf[0] &= (1u8 << rem) - 1;
            }
            Ok(stdlib::bigint_to_value(BigInt::from_bytes_be(
                Sign::Plus,
                &buf,
            )))
        }
        CanonType::Word(None) => Ok(Value::Int(session.rng.next_u64() as i128)),
        CanonType::Bytes => {
            let len = (dist::sample_u32_below(32, session) as usize) + 1;
            let mut buf = vec![0u8; len];
            session.rng.fill_bytes(&mut buf);
            Ok(Value::Bytes(buf))
        }
        CanonType::Array(elem, Some(len)) if elem.is_byte_like() => {
            // Uniform sampling of `Byte[n]` produces the same `Value::Bytes`
            // representation returned by stdlib byte-slice primitives, avoiding
            // false-positive List-vs-Bytes auto-correctness mismatches.
            let n = *len as usize;
            let mut buf = vec![0u8; n];
            session.rng.fill_bytes(&mut buf);
            Ok(Value::Bytes(buf))
        }
        CanonType::Array(elem, Some(len)) => {
            let n = *len as usize;
            // Byte[n] values are represented as Value::Bytes so they match
            // stdlib byte-slice primitives (e.g. AES128.decrypt -> Bytes).
            if elem.is_byte_like() {
                let mut buf = vec![0u8; n];
                session.rng.fill_bytes(&mut buf);
                return Ok(Value::Bytes(buf));
            }
            let mut out = Vec::with_capacity(n);
            for _ in 0..n {
                out.push(sample_canon_type(elem, session)?);
            }
            Ok(Value::List(out))
        }
        CanonType::Array(elem, None) => {
            let n = (dist::sample_u32_below(16, session) as usize) + 1;
            if elem.is_byte_like() {
                let mut buf = vec![0u8; n];
                session.rng.fill_bytes(&mut buf);
                return Ok(Value::Bytes(buf));
            }
            let mut out = Vec::with_capacity(n);
            for _ in 0..n {
                out.push(sample_canon_type(elem, session)?);
            }
            Ok(Value::List(out))
        }
        CanonType::Bool => Ok(Value::Bool(session.rng.r#gen::<bool>())),
        // Keep generated Int/Nat samples within the common small-domain decrypt
        // bound (256) used by stdlib schemes such as ElGamal.
        CanonType::Nat | CanonType::Int => Ok(Value::Int((session.rng.next_u64() % 256) as i128)),
        CanonType::Str => {
            let n = (dist::sample_u32_below(16, session) as usize) + 1;
            let mut s = String::with_capacity(n);
            for _ in 0..n {
                let ch = (b'a' + dist::sample_u32_below(26, session) as u8) as char;
                s.push(ch);
            }
            Ok(Value::Str(s))
        }
        CanonType::Tuple(elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for elem in elems {
                out.push(sample_canon_type(elem, session)?);
            }
            Ok(Value::Tuple(out))
        }
        CanonType::Unit => Ok(Value::Unit),
        other => Err(format!("cannot sample from abstract/untyped domain `{other}`")),
    }
}

pub(super) fn check_params_sampleable(
    scheme: &SchemeInfo,
    method: &SchemeMethodInfo,
    skip_names: &[&str],
    session: &EvalSession,
) -> Result<(), String> {
    for p in &method.params {
        if p.has_default || skip_names.contains(&p.name.as_str()) {
            continue;
        }
        if !can_sample_canon_type(&p.canon_ty, session) {
            return Err(format!(
                "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` method `{}` parameter `{}: {}` has untyped or abstract domain (skipped auto-correctness check)",
                scheme.qualified_name, method.name, p.name, p.canon_ty
            ));
        }
    }
    Ok(())
}

fn sample_bytes_for_scheme_role(
    kind: SchemeKind,
    roles: &InferredRoles,
    param_name: &str,
    session: &mut EvalSession,
) -> Option<Value> {
    if kind != SchemeKind::BlockCipher {
        return None;
    }
    let len = if roles.key.as_deref() == Some(param_name) {
        // Default unsized block-cipher keys to 16 bytes (never 8): valid for
        // 16-byte block ciphers and 16/24-byte TripleDES.
        16usize
    } else if roles.msg.as_deref() == Some(param_name) {
        // Default unsized block-cipher plaintexts to 16 or 32 bytes so both
        // 8-byte and 16-byte block ciphers receive block-aligned inputs.
        16usize * ((dist::sample_u32_below(2, session) as usize) + 1)
    } else {
        return None;
    };
    let mut buf = vec![0u8; len];
    session.rng.fill_bytes(&mut buf);
    Some(Value::Bytes(buf))
}

pub(super) fn sample_scheme_missing_params(
    kind: SchemeKind,
    roles: &InferredRoles,
    method: &SchemeMethodInfo,
    bindings: &mut BTreeMap<String, Value>,
    trace_vars: &mut Vec<(String, Value)>,
    session: &mut EvalSession,
) -> Result<(), String> {
    for p in &method.params {
        if p.has_default || bindings.contains_key(&p.name) {
            continue;
        }
        let val = if matches!(p.canon_ty, CanonType::Bytes) {
            match sample_bytes_for_scheme_role(kind, roles, &p.name, session) {
                Some(v) => v,
                None => sample_canon_type(&p.canon_ty, session)?,
            }
        } else {
            sample_canon_type(&p.canon_ty, session)?
        };
        bindings.insert(p.name.clone(), val.clone());
        trace_vars.push((p.name.clone(), val));
    }
    Ok(())
}

pub(super) fn sample_missing_params(
    method: &SchemeMethodInfo,
    bindings: &mut BTreeMap<String, Value>,
    trace_vars: &mut Vec<(String, Value)>,
    session: &mut EvalSession,
) -> Result<(), String> {
    for p in &method.params {
        if p.has_default || bindings.contains_key(&p.name) {
            continue;
        }
        let val = sample_canon_type(&p.canon_ty, session)?;
        bindings.insert(p.name.clone(), val.clone());
        trace_vars.push((p.name.clone(), val));
    }
    Ok(())
}

pub(super) fn build_method_args(
    method: &SchemeMethodInfo,
    bindings: &BTreeMap<String, Value>,
) -> Result<Vec<Value>, String> {
    let last_needed = method
        .params
        .iter()
        .rposition(|p| !p.has_default || bindings.contains_key(&p.name));
    let Some(last_idx) = last_needed else {
        return Ok(Vec::new());
    };
    let mut args = Vec::with_capacity(last_idx + 1);
    for p in &method.params[..=last_idx] {
        let v = bindings
            .get(&p.name)
            .ok_or_else(|| format!("missing bound argument `{}` for `{}`", p.name, method.name))?;
        args.push(v.clone());
    }
    Ok(args)
}

pub(super) fn bind_output_into_params(
    out_val: &Value,
    param_names: &[String],
    bindings: &mut BTreeMap<String, Value>,
) -> Result<(), String> {
    if param_names.is_empty() {
        return Err("partner method has no parameter bound for output".to_string());
    }
    if param_names.len() == 1 {
        bindings.insert(param_names[0].clone(), out_val.clone());
        return Ok(());
    }
    match out_val {
        Value::Tuple(elems) if elems.len() == param_names.len() => {
            for (name, elem) in param_names.iter().zip(elems.iter()) {
                bindings.insert(name.clone(), elem.clone());
            }
            Ok(())
        }
        other => Err(format!(
            "expected {}-tuple for destructured parameters ({}), got {} ({})",
            param_names.len(),
            param_names.join(", "),
            other.to_display_string(),
            other.type_name()
        )),
    }
}

pub(super) fn method_is_callable(
    session: &EvalSession,
    scheme: &SchemeInfo,
    method: &SchemeMethodInfo,
) -> bool {
    let qname = format!("{}.{}", scheme.qualified_name, method.name);
    session.has_callable(&qname)
        || method
            .alias_target
            .as_deref()
            .is_some_and(|t| session.has_callable(t))
}

pub(super) fn call_scheme_method(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    method: &SchemeMethodInfo,
    bindings: &BTreeMap<String, Value>,
) -> Result<Value, String> {
    let args = build_method_args(method, bindings)?;
    let qname = format!("{}.{}", scheme.qualified_name, method.name);
    if session.has_callable(&qname) {
        session.call_fn(&qname, args)
    } else if let Some(target) = method.alias_target.as_deref() {
        session.call_fn(target, args)
    } else {
        session.call_fn(&qname, args)
    }
}

pub(super) fn check_hash_fixed_width(ret_ty: &CanonType, digest: &Value) -> Result<(), String> {
    match ret_ty {
        CanonType::Bits(Some(bits)) => {
            let expected_bytes = ((*bits as usize) + 7) / 8;
            let ok = match digest {
                Value::Byte(_) => *bits == 8,
                Value::Bits { width, .. } => *width == (*bits as usize),
                Value::Bytes(bs) => bs.len() == expected_bytes,
                Value::List(xs) => xs.len() == expected_bytes,
                _ => false,
            };
            if !ok {
                return Err(format!(
                    "hash output width mismatch: expected {expected_bytes} byte(s) for {ret_ty}, got {} ({})",
                    digest.to_display_string(),
                    digest.type_name()
                ));
            }
            Ok(())
        }
        CanonType::Array(elem, Some(len)) if elem.is_byte_like() => {
            let expected = *len as usize;
            let ok = match digest {
                Value::Bytes(bs) => bs.len() == expected,
                Value::List(xs) => xs.len() == expected,
                _ => false,
            };
            if !ok {
                return Err(format!(
                    "hash output length mismatch: expected {expected} byte(s) for {ret_ty}, got {} ({})",
                    digest.to_display_string(),
                    digest.type_name()
                ));
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

pub(super) fn collect_verify_aux_params(
    verify: &SchemeMethodInfo,
    excluded: &[&str],
    fallback: Option<&str>,
) -> Vec<String> {
    let mut out: Vec<String> = verify
        .params
        .iter()
        .filter(|p| !p.has_default && !excluded.contains(&p.name.as_str()))
        .map(|p| p.name.clone())
        .collect();
    if out.is_empty() {
        if let Some(fb) = fallback {
            out.push(fb.to_string());
        }
    }
    out
}

pub(super) fn format_bound_trace(trace_vars: &[(String, Value)]) -> String {
    trace_vars
        .iter()
        .map(|(k, v)| format!("{k} = {}", v.to_display_string()))
        .collect::<Vec<_>>()
        .join(", ")
}


pub(super) fn require_callable_method<'a>(
    base: &EvalSession,
    scheme: &'a SchemeInfo,
    role: &str,
) -> Result<&'a SchemeMethodInfo, SchemeAutoResult> {
    let Some(m) = find_method_by_role(scheme, role) else {
        return Err(SchemeAutoResult::SkipSilent);
    };
    if !method_is_callable(base, scheme, m) {
        return Err(SchemeAutoResult::SkipUntestable(format!(
            "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` method `{}` is not callable at runtime",
            scheme.qualified_name, m.name
        )));
    }
    Ok(m)
}


pub(super) fn destructure_pair(val: Value, label: &str) -> Result<(Value, Value), String> {
    match val {
        Value::Tuple(mut elems) if elems.len() == 2 => {
            let second = elems
                .pop()
                .ok_or_else(|| format!("{label} missing second tuple element"))?;
            let first = elems
                .pop()
                .ok_or_else(|| format!("{label} missing first tuple element"))?;
            Ok((first, second))
        }
        other => Err(format!(
            "{label} must return a 2-tuple, got {} ({})",
            other.to_display_string(),
            other.type_name()
        )),
    }
}
