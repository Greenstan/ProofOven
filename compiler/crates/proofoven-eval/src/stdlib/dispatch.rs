use super::convert::make_domain;
use super::{
    crypto, dist, frontier, lattice, legacy, math, pk_sym_extra, self_hosted, text_bytes,
    trace_primitives,
};
use crate::eval::EvalSession;
use crate::value::Value;
use std::collections::BTreeMap;

fn push_deprecation_warning(session: &mut EvalSession, warning: String) {
    if !session.warnings.contains(&warning) {
        session.warnings.push(warning);
    }
}

/// Emit the one-release deprecation warning for a deprecated stdlib alias call.
pub fn warn_deprecated_alias(canonical: &str, session: &mut EvalSession) {
    if let Some(alias) = proofoven_ir::stdlib_api::lookup_deprecated_alias_path(canonical) {
        push_deprecation_warning(
            session,
            format!(
                "W_DEPRECATED_ATTR: deprecated stdlib alias `{}` was called; use `{}` instead",
                alias.alias, alias.canonical
            ),
        );
    }
}

/// Resolve a deprecated alias path to its canonical implementation name,
/// preserving any trailing namespace member (e.g. `Curve.P256.order` ->
/// `P256.order`). Operator replacements (`xor`, `<=`, `>=`) keep the legacy
/// function name for dispatch because operators are syntax, not builtins.
pub fn resolve_alias_canonical(name: &str) -> Option<String> {
    let alias = proofoven_ir::stdlib_api::lookup_deprecated_alias_path(name)?;
    if matches!(alias.canonical, "xor" | "<=" | ">=") {
        return None;
    }
    let suffix = name
        .strip_prefix(alias.alias)
        .filter(|rest| rest.starts_with('.'))
        .unwrap_or("");
    Some(format!("{}{}", alias.canonical, suffix))
}

fn normalize_stdlib_arg_order(
    canonical: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
    preordered: bool,
) -> Option<Result<(Vec<Value>, Vec<(String, Value)>), String>> {
    use proofoven_ir::stdlib_api::{ArgOrderMode, canonical_named_param, lookup_arg_order};
    let spec = lookup_arg_order(canonical)?;
    let fixit = spec
        .params
        .iter()
        .map(|p| format!("{p} = ..."))
        .collect::<Vec<_>>()
        .join(", ");
    if spec.mode == ArgOrderMode::AmbiguousPositional {
        if preordered && named_args.is_empty() {
            // VM compilation lowers explicit named arguments into canonical positional
            // order; dispatch receives that already-normalized argument list.
            return None;
        }
        if !pos_args.is_empty() {
            return Some(Err(format!(
                "E_AMBIGUOUS_ARG_ORDER: `{}` positional arguments are ambiguous during the deprecation release; use named arguments: {}({})",
                spec.canonical, spec.canonical, fixit
            )));
        }
        if named_args.is_empty() {
            return Some(Ok((Vec::new(), Vec::new())));
        }
    } else if spec.mode == ArgOrderMode::PreferredKeyFirst && named_args.is_empty() {
        return None;
    }

    let mut resolved: BTreeMap<&'static str, Value> = BTreeMap::new();
    for (name, value) in named_args {
        let Some(param) = canonical_named_param(spec, name) else {
            return Some(Err(format!(
                "E_TYPE_ARITY_MISMATCH: {} got unknown named argument `{name}` (expected: {})",
                spec.canonical,
                spec.params.join(", ")
            )));
        };
        if resolved.insert(param, value.clone()).is_some() {
            return Some(Err(format!(
                "E_TYPE_ARITY_MISMATCH: duplicate argument for `{}` parameter `{param}`",
                spec.canonical
            )));
        }
    }
    let mut values = Vec::with_capacity(spec.params.len());
    for (idx, param) in spec.params.iter().enumerate() {
        if let Some(v) = resolved.remove(param) {
            values.push(v);
        } else if let Some(v) = pos_args.get(idx) {
            if spec.mode == ArgOrderMode::AmbiguousPositional {
                return Some(Err(format!(
                    "E_AMBIGUOUS_ARG_ORDER: `{}` uses positional arguments during the deprecation release; use named arguments: {}({})",
                    spec.canonical, spec.canonical, fixit
                )));
            }
            values.push(v.clone());
        } else {
            return Some(Err(format!(
                "E_TYPE_ARITY_MISMATCH: {} is missing required argument `{param}`",
                spec.canonical
            )));
        }
    }
    if spec.mode == ArgOrderMode::AmbiguousPositional && !pos_args.is_empty() {
        return Some(Err(format!(
            "E_AMBIGUOUS_ARG_ORDER: `{}` positional arguments are ambiguous during the deprecation release; use named arguments: {}({})",
            spec.canonical, spec.canonical, fixit
        )));
    }
    if spec.mode == ArgOrderMode::LegacyShim {
        push_deprecation_warning(
            session,
            format!(
                "W_DEPRECATED_ARG_ORDER: `{}` was called with a deprecated legacy argument order",
                spec.canonical
            ),
        );
    }
    Some(Ok((values, Vec::new())))
}

pub fn call_builtin(
    name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Result<Value, String> {
    call_builtin_impl(name, pos_args, named_args, session, false)
}

/// VM entry point: explicit named arguments were already lowered to canonical
/// positional order at compile time, so ambiguous-positional diagnostics are not
/// re-applied to the synthesized positional list.
pub fn call_builtin_ordered(
    name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Result<Value, String> {
    call_builtin_impl(name, pos_args, named_args, session, true)
}

fn validate_builtin_arity(
    canonical: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
) -> Result<(), String> {
    if !named_args.is_empty() {
        if canonical.starts_with("Lattice.")
            || matches!(
                canonical,
                "Lattice"
                    | "Matrix"
                    | "uniform"
                    | "bernoulli"
                    | "cbd"
                    | "discrete_gauss"
                    | "laplace"
                    | "choose"
                    | "tvd"
                    | "shannon_entropy"
                    | "entropy"
                    | "min_entropy"
                    | "hist"
            )
        {
            // These dispatchers validate their own domain-specific named options.
        } else {
            let allowed: &[&str] = match canonical {
                "merkle_root" | "batch_ec_mul" | "ntt" | "intt" => &["device"],
                "inv" => &["wrt"],
                "RSA_OAEP.keygen" | "RSA_PSS.keygen" => &["bits", "allow_insecure_bits"],
                "RSA_OAEP.encrypt" | "RSA_OAEP.decrypt" => &["label"],
                "RSA_PSS.sign" | "RSA_PSS.verify" => &["salt_len"],
                "LatticeTLP.setup" => &["n", "q"],
                "LatticeTLP.lock" => &["td"],
                _ => &[],
            };
            for (k, _) in named_args {
                if !allowed.contains(&k.as_str()) {
                    return Err(format!(
                        "E_TYPE_ARITY_MISMATCH: `{canonical}` got unexpected named argument `{k}`"
                    ));
                }
            }
        }
    }
    let exact_one = matches!(
        canonical,
        "str"
            | "int"
            | "float"
            | "bytes"
            | "abs"
            | "len"
            | "sort"
            | "sum"
            | "prod"
            | "keys"
            | "values"
            | "reverse"
            | "reversed"
            | "is_prime"
            | "totient"
            | "transpose"
            | "flatten"
            | "Byte"
            | "BitsType"
            | "BytesType"
            | "Hex.decode"
            | "Hex.encode"
            | "Utf8.encode"
            | "Utf8.decode"
            | "Alpha26.encode"
            | "Alpha26.lossy"
            | "Alpha26.decode"
            | "from_bytes_be"
            | "from_bytes_le"
            | "to_bits"
            | "from_bits"
            | "unpad_pkcs7"
            | "transcript_encode"
            | "merkle_root"
    );
    if exact_one && pos_args.len() != 1 {
        return Err(format!(
            "E_TYPE_ARITY_MISMATCH: `{canonical}` expects 1 argument, got {}",
            pos_args.len()
        ));
    }
    if matches!(canonical, "det" | "inv" | "rref") && !(1..=2).contains(&pos_args.len()) {
        return Err(format!(
            "E_TYPE_ARITY_MISMATCH: `{canonical}` expects 1 or 2 arguments, got {}",
            pos_args.len()
        ));
    }
    if matches!(canonical, "list" | "set") && pos_args.len() > 1 {
        return Err(format!(
            "E_TYPE_ARITY_MISMATCH: `{canonical}` expects at most 1 argument, got {}",
            pos_args.len()
        ));
    }
    Ok(())
}

fn call_builtin_impl(
    name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
    preordered: bool,
) -> Result<Value, String> {
    if name.starts_with("__l0_") {
        if let Some(res) = self_hosted::call_l0_helper(name, pos_args, session) {
            return res;
        }
    }
    let (is_l1_tag, raw_canonical) = match name.strip_prefix("self_hosted:") {
        Some(c) => (true, c),
        None => (false, name),
    };
    warn_deprecated_alias(raw_canonical, session);
    let redirected = resolve_alias_canonical(raw_canonical);
    let canonical = redirected.as_deref().unwrap_or(raw_canonical);
    let mut resolved_pos: Vec<Value> = Vec::new();
    let mut resolved_named: Vec<(String, Value)> = Vec::new();
    let use_resolved = match normalize_stdlib_arg_order(
        canonical,
        pos_args,
        named_args,
        session,
        preordered,
    ) {
        Some(Ok((p, n))) => {
            resolved_pos = p;
            resolved_named = n;
            true
        }
        Some(Err(e)) => return Err(e),
        None => false,
    };
    let (pos_args, named_args) = if use_resolved {
        (resolved_pos.as_slice(), resolved_named.as_slice())
    } else {
        (pos_args, named_args)
    };
    validate_builtin_arity(canonical, pos_args, named_args)?;
    if is_l1_tag || self_hosted::is_self_hosted_builtin(canonical) {
        match self_hosted::current_mode() {
            self_hosted::SelfHostedMode::SelfHosted => {
                if let Some(res) = self_hosted::call(canonical, pos_args, named_args, session) {
                    return res;
                }
            }
            self_hosted::SelfHostedMode::RustReference => {
                if let Some(res) =
                    self_hosted::call_rust_reference(canonical, pos_args, named_args, session)
                {
                    return res;
                }
            }
        }
    }
    if let Some(res) = text_bytes::call(canonical, pos_args, named_args, session) {
        return res;
    }
    if let Some(res) = math::call(canonical, pos_args, named_args, session) {
        return res;
    }
    if let Some(res) = lattice::call(canonical, pos_args, named_args, session) {
        return res;
    }
    if let Some(res) = dist::call(canonical, pos_args, named_args, session) {
        return res;
    }
    if let Some(res) = crypto::call(canonical, pos_args, named_args, session) {
        return res;
    }
    if let Some(res) = frontier::call(canonical, pos_args, named_args, session) {
        return res;
    }
    if let Some(res) = pk_sym_extra::call(canonical, pos_args, named_args, session) {
        return res;
    }
    if let Some(res) = trace_primitives::call(canonical, pos_args, named_args, session) {
        return res;
    }
    if let Some(res) = legacy::call(canonical, pos_args, named_args, session) {
        return res;
    }
    // Type/domain helpers
    match name {
        "Byte" => {
            let v = pos_args.first().ok_or("Byte(x) expects 1 argument")?;
            Ok(Value::Byte(v.as_u8()?))
        }
        "BitsType" => {
            let bits = pos_args
                .first()
                .ok_or("Bits(n) expects 1 argument")?
                .as_i128()?;
            let _ = dist::checked_bits_width(bits)?;
            let mut m = BTreeMap::new();
            m.insert("__type".to_string(), Value::Str("BitsDomain".to_string()));
            m.insert("width".to_string(), Value::Int(bits));
            Ok(Value::Map(m))
        }
        "BytesType" => {
            let nbytes = pos_args
                .first()
                .ok_or("Bytes(n) expects 1 argument")?
                .as_i128()?;
            let max_bytes = (dist::MAX_CONCRETE_BITS / 8) as i128;
            if nbytes < 0 || nbytes > max_bytes {
                return Err(format!(
                    "Bytes(n) length out of range: {nbytes} (must be in 0..={max_bytes})"
                ));
            }
            let width = nbytes
                .checked_mul(8)
                .ok_or_else(|| format!("Bytes(n) width overflow: {nbytes}"))?;
            let _ = dist::checked_bits_width(width)?;
            let mut m = BTreeMap::new();
            m.insert("__type".to_string(), Value::Str("BitsDomain".to_string()));
            m.insert("width".to_string(), Value::Int(width));
            Ok(Value::Map(m))
        }
        "SetType" => {
            let elem = pos_args.first().cloned().unwrap_or(make_domain("Elem", None));
            let k_raw = pos_args.get(1).and_then(|v| v.as_i128().ok()).unwrap_or(4);
            let k = dist::checked_domain_len(k_raw, "SetType")?;
            let mut m = BTreeMap::new();
            m.insert("__type".to_string(), Value::Str("SetDomain".to_string()));
            m.insert("elem".to_string(), elem);
            m.insert("count".to_string(), Value::Int(k as i128));
            Ok(Value::Map(m))
        }
        "abort" => {
            let msg = pos_args
                .first()
                .map(|v| match v {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                })
                .unwrap_or_else(|| "abort".to_string());
            Err(format!("ABORT:{msg}"))
        }
        "assert" => {
            let cond = pos_args
                .first()
                .ok_or("assert expects condition")?
                .as_bool()?;
            if !cond {
                let msg = pos_args
                    .get(1)
                    .map(|v| match v {
                        Value::Str(s) => s.clone(),
                        other => other.to_display_string(),
                    })
                    .unwrap_or_else(|| "assertion failed".to_string());
                return Err(format!("assertion failed: {msg}"));
            }
            Ok(Value::Unit)
        }
        "print" => {
            let line = pos_args
                .iter()
                .map(|v| match v {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                })
                .collect::<Vec<_>>()
                .join(" ");
            session.prints.push(line);
            Ok(Value::Unit)
        }
        "log" => {
            let line = pos_args
                .iter()
                .map(|v| match v {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                })
                .collect::<Vec<_>>()
                .join(" ");
            session.logs.push(line);
            Ok(Value::Unit)
        }
        _ => Err(format!("unknown builtin function: {name}")),
    }
}
