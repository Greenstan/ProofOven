use super::session::EvalSession;
use crate::stdlib::{bigint_to_value, math, value_to_bigint};
use crate::value::Value;
use num_bigint::BigInt;
use proofoven_syntax::Expr;
use std::collections::BTreeMap;

pub(super) fn make_enum_variant(enum_name: &str, variant_name: &str, args: Vec<Value>) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("Variant".to_string()));
    m.insert("__enum".to_string(), Value::Str(enum_name.to_string()));
    m.insert("__name".to_string(), Value::Str(variant_name.to_string()));
    m.insert("args".to_string(), Value::List(args));
    Value::Map(m)
}

pub(super) fn is_enum_variant(v: &Value) -> bool {
    matches!(v, Value::Map(m) if matches!(m.get("__type"), Some(Value::Str(t)) if t == "Variant"))
}

pub(super) fn make_bound_protocol(
    name: &str,
    params: BTreeMap<String, Value>,
    using: BTreeMap<String, Value>,
) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("BoundProtocol".to_string()));
    m.insert("__name".to_string(), Value::Str(name.to_string()));
    m.insert("params".to_string(), Value::Map(params));
    m.insert("using".to_string(), Value::Map(using));
    Value::Map(m)
}

pub(super) fn is_sample_descriptor(v: &Value) -> bool {
    matches!(v, Value::Range { .. })
        || matches!(
            v,
            Value::Map(m) if matches!(
                m.get("__type"),
                Some(Value::Str(t)) if matches!(
                    t.as_str(),
                    "Dist"
                        | "ModRing"
                        | "GFField"
                        | "Domain"
                        | "BitsDomain"
                        | "ArrayDomain"
                        | "SetDomain"
                        | "Range"
                )
            )
        )
}

fn resolve_type_alias<'a>(
    ty: &'a proofoven_syntax::TypeExpr,
    type_aliases: &'a BTreeMap<String, proofoven_syntax::TypeExpr>,
    depth: usize,
) -> &'a proofoven_syntax::TypeExpr {
    if depth >= 16 {
        return ty;
    }
    if let proofoven_syntax::TypeExpr::Named { path, args } = ty {
        if args.is_empty() && path.len() == 1 {
            if let Some(target) = type_aliases.get(&path[0]) {
                return resolve_type_alias(target, type_aliases, depth + 1);
            }
        }
    }
    ty
}

pub(crate) fn is_scalar_byte_type_with_aliases(
    ty: Option<&proofoven_syntax::TypeExpr>,
    type_aliases: &BTreeMap<String, proofoven_syntax::TypeExpr>,
) -> bool {
    let Some(t) = ty else {
        return false;
    };
    let resolved = resolve_type_alias(t, type_aliases, 0);
    match resolved {
        proofoven_syntax::TypeExpr::Named { path, args } => {
            args.is_empty() && path.last().map(|s| s.as_str()) == Some("Byte")
        }
        proofoven_syntax::TypeExpr::Bits(Some(width_expr)) => {
            matches!(width_expr.node, Expr::Int(8))
        }
        _ => false,
    }
}

pub(crate) fn is_bits8_type_with_aliases(
    ty: Option<&proofoven_syntax::TypeExpr>,
    type_aliases: &BTreeMap<String, proofoven_syntax::TypeExpr>,
) -> bool {
    let Some(t) = ty else {
        return false;
    };
    matches!(
        resolve_type_alias(t, type_aliases, 0),
        proofoven_syntax::TypeExpr::Bits(Some(width_expr)) if matches!(width_expr.node, Expr::Int(8))
    )
}

pub(crate) fn type_needs_non_byte_coercion(
    ty: Option<&proofoven_syntax::TypeExpr>,
    type_aliases: &BTreeMap<String, proofoven_syntax::TypeExpr>,
) -> bool {
    let Some(t) = ty else {
        return false;
    };
    if is_scalar_byte_type_with_aliases(Some(t), type_aliases) {
        return false;
    }
    let resolved = resolve_type_alias(t, type_aliases, 0);
    match resolved {
        proofoven_syntax::TypeExpr::Named { path, args } => {
            let last = path.last().map(|s| s.as_str()).unwrap_or("");
            if args.is_empty() {
                last.starts_with("Z_") || last.starts_with("F_")
            } else {
                last == "Z" && args.len() == 1
            }
        }
        proofoven_syntax::TypeExpr::Bits(Some(_)) => true,
        proofoven_syntax::TypeExpr::Word(_) => true,
        proofoven_syntax::TypeExpr::Array { elem, .. } => {
            is_scalar_byte_type_with_aliases(Some(elem), type_aliases)
                || type_needs_non_byte_coercion(Some(elem), type_aliases)
        }
        proofoven_syntax::TypeExpr::Tuple(elems) => elems.iter().any(|e| {
            is_scalar_byte_type_with_aliases(Some(e), type_aliases)
                || type_needs_non_byte_coercion(Some(e), type_aliases)
        }),
        _ => false,
    }
}

pub(crate) fn coerce_for_type_expr(
    val: Value,
    ty: Option<&proofoven_syntax::TypeExpr>,
    session: &mut EvalSession,
) -> Result<Value, String> {
    let Some(raw_ty) = ty else {
        return Ok(val);
    };
    // Clone the resolved alias target so we can borrow `session` mutably if needed.
    let resolved = resolve_type_alias(raw_ty, &session.type_aliases, 0).clone();
    match &resolved {
        proofoven_syntax::TypeExpr::Named { path, args } => {
            let last = path.last().map(|s| s.as_str()).unwrap_or("");
            if args.is_empty() && last == "Byte" {
                return Ok(Value::Byte(val.as_u8()?));
            }
            if args.is_empty() && (last.starts_with("Z_") || last.starts_with("F_")) {
                if matches!(val, Value::Bool(_)) {
                    return Err(format!("cannot coerce Bool to {last}"));
                }
                let modulus = if let Some(Value::Map(m)) = session.resolve_dynamic_mod_ring(last) {
                    m.get("modulus").and_then(|v| value_to_bigint(v).ok())
                } else if let Some(Value::Map(m)) = session.lookup_var(last) {
                    m.get("modulus").and_then(|v| value_to_bigint(v).ok())
                } else {
                    None
                };
                if let Some(m) = modulus {
                    return math::coerce_to_mod_int(&val, &m);
                }
                return Ok(val);
            }
            if last == "Z" && args.len() == 1 {
                if matches!(val, Value::Bool(_)) {
                    return Err("cannot coerce Bool to Z(n)".to_string());
                }
                if let proofoven_syntax::TypeArg::Expr(mod_expr) = &args[0] {
                    let mv = session
                        .eval_expr_cf(mod_expr)
                        .map_err(|e| e.into_error_string())?;
                    let m = value_to_bigint(&mv)?;
                    return math::coerce_to_mod_int(&val, &m);
                }
            }
            Ok(val)
        }
        proofoven_syntax::TypeExpr::Bits(Some(width_expr)) => {
            let wv = session
                .eval_expr_cf(width_expr)
                .map_err(|e| e.into_error_string())?;
            if wv.as_i128().ok() == Some(8) {
                return Ok(Value::Byte(val.as_u8_wrapping()?));
            }
            Ok(val)
        }
        proofoven_syntax::TypeExpr::Word(width_expr) => {
            if matches!(val, Value::Bool(_)) {
                return Err("cannot coerce Bool to Word(w)".to_string());
            }
            let wv = session
                .eval_expr_cf(width_expr)
                .map_err(|e| e.into_error_string())?;
            let w_i = wv.as_i128()?;
            if w_i <= 0 || w_i > 65_536 {
                return Err(format!("invalid Word width: {w_i}"));
            }
            let w = w_i as usize;
            let b = value_to_bigint(&val)?;
            let modulus = BigInt::from(1u8) << w;
            Ok(bigint_to_value(math::mod_norm(&b, &modulus)))
        }
        proofoven_syntax::TypeExpr::Array { elem, .. } => {
            let byte_elem = is_scalar_byte_type_with_aliases(Some(elem), &session.type_aliases);
            if !byte_elem
                && !type_needs_non_byte_coercion(Some(elem), &session.type_aliases)
            {
                return Ok(val);
            }
            match val {
                Value::List(xs) if byte_elem => {
                    // Normalize Byte[n] values to the canonical Value::Bytes representation.
                    let mut out = Vec::with_capacity(xs.len());
                    for x in xs {
                        out.push(x.as_u8()?);
                    }
                    Ok(Value::Bytes(out))
                }
                Value::List(xs) => {
                    let mut out = Vec::with_capacity(xs.len());
                    for x in xs {
                        out.push(coerce_for_type_expr(x, Some(elem), session)?);
                    }
                    Ok(Value::List(out))
                }
                // Preserve Value::Bytes for Byte[*] / Byte[n]
                other => Ok(other),
            }
        }
        proofoven_syntax::TypeExpr::Tuple(elem_tys) => match val {
            Value::Tuple(xs) if xs.len() == elem_tys.len() => {
                let mut out = Vec::with_capacity(xs.len());
                for (x, et) in xs.into_iter().zip(elem_tys.iter()) {
                    out.push(coerce_for_type_expr(x, Some(et), session)?);
                }
                Ok(Value::Tuple(out))
            }
            other => Ok(other),
        },
        _ => Ok(val),
    }
}
