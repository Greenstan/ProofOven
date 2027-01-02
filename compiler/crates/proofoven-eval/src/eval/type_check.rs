use super::session::EvalSession;
use super::value_helpers::{coerce_for_type_expr, is_scalar_byte_type_with_aliases};
use crate::stdlib::{math, value_to_bigint};
use crate::value::Value;
use num_traits::{Signed, ToPrimitive};
use proofoven_ir::names::display_from_any_internal;
use proofoven_syntax::{Expr, TypeArg, TypeExpr};
use std::collections::BTreeMap;

fn resolve_alias_chain<'a>(
    ty: &'a TypeExpr,
    type_aliases: &'a BTreeMap<String, TypeExpr>,
    depth: usize,
) -> &'a TypeExpr {
    if depth >= 16 {
        return ty;
    }
    if let TypeExpr::Named { path, args } = ty {
        if args.is_empty() && path.len() == 1 {
            if let Some(target) = type_aliases.get(&path[0]) {
                return resolve_alias_chain(target, type_aliases, depth + 1);
            }
        }
    }
    ty
}

/// Returns `true` when a declared parameter type requires runtime validation or coercion
/// in VM-compiled functions (KI-03).
pub(crate) fn type_needs_runtime_check_with_aliases(
    ty: Option<&TypeExpr>,
    type_aliases: &BTreeMap<String, TypeExpr>,
) -> bool {
    let Some(t) = ty else {
        return false;
    };
    if is_scalar_byte_type_with_aliases(Some(t), type_aliases) {
        return false;
    }
    let resolved = resolve_alias_chain(t, type_aliases, 0);
    match resolved {
        TypeExpr::Named { path, .. } => {
            let last = path.last().map(String::as_str).unwrap_or("");
            !matches!(last, "Any" | "Self" | "")
        }
        TypeExpr::Bits(_)
        | TypeExpr::Word(_)
        | TypeExpr::Array { .. }
        | TypeExpr::Tuple(_)
        | TypeExpr::Fn { .. } => true,
        _ => false,
    }
}

/// Enforce call-time / struct-field runtime type checking and coercion for declared types (KI-03).
pub(crate) fn coerce_and_check_type(
    val: Value,
    ty: Option<&TypeExpr>,
    session: &mut EvalSession,
) -> Result<Value, String> {
    let Some(raw_ty) = ty else {
        return Ok(val);
    };
    let resolved = resolve_alias_chain(raw_ty, &session.type_aliases, 0).clone();
    match &resolved {
        TypeExpr::Bits(Some(width_expr)) => {
            let wv = session
                .eval_expr_cf(width_expr)
                .map_err(|e| e.into_error_string())?;
            let w = wv.as_i128()?;
            if w == 8 {
                return coerce_for_type_expr(val, Some(&resolved), session);
            }
            if w <= 0 {
                return Err(format!("invalid Bits width: {w}"));
            }
            let wu = usize::try_from(w).map_err(|_| format!("invalid Bits width: {w}"))?;
            let expected_bytes = Value::checked_bits_byte_len(wu)?;
            match &val {
                Value::Bits { width, .. } if *width == wu => return Ok(val),
                Value::Bytes(bs) if bs.len() == expected_bytes => {
                    let rem = wu % 8;
                    if rem != 0 {
                        let max_top = (1u8 << rem) - 1;
                        if let Some(&msb) = bs.first() {
                            if msb > max_top {
                                return Err(format!(
                                    "type error: Bytes value has non-zero padding bits above width {wu} (msb 0x{msb:02x} > 0x{max_top:02x})"
                                ));
                            }
                        }
                    }
                    return Ok(val);
                }
                Value::Bits { width, .. } => {
                    return Err(format!(
                        "type error: expected Bits({wu}), got Bits({width})"
                    ));
                }
                Value::Bytes(bs) => {
                    return Err(format!(
                        "type error: expected Bits({wu}) ({expected_bytes} byte(s)), got Bytes({})",
                        bs.len()
                    ));
                }
                other => {
                    return Err(format!(
                        "type error: expected Bits({wu}), got {}",
                        other.type_name()
                    ));
                }
            }
        }
        TypeExpr::Bits(None) => {
            return match val {
                Value::Bits { .. } | Value::Bytes(_) | Value::Byte(_) => Ok(val),
                other => Err(format!("type error: expected Bits, got {}", other.type_name())),
            };
        }
        TypeExpr::Named { path, args } => {
            let last = path.last().map(String::as_str).unwrap_or("");
            if args.is_empty() {
                match last {
                    "Any" | "Self" | "" => return Ok(val),
                    "Unit" => {
                        return if matches!(val, Value::Unit) {
                            Ok(val)
                        } else {
                            Err(format!("type error: expected Unit, got {}", val.type_name()))
                        };
                    }
                    "Bool" => {
                        return if matches!(val, Value::Bool(_)) {
                            Ok(val)
                        } else {
                            Err(format!("type error: expected Bool, got {}", val.type_name()))
                        };
                    }
                    "Int" => {
                        return match val {
                            Value::Int(_) | Value::BigInt(_) | Value::Byte(_) => Ok(val),
                            other => Err(format!(
                                "type error: expected Int, got {}",
                                other.type_name()
                            )),
                        };
                    }
                    "Nat" => {
                        let ok = match &val {
                            Value::Int(n) => *n >= 0,
                            Value::BigInt(b) => !b.is_negative(),
                            Value::Byte(_) => true,
                            _ => false,
                        };
                        return if ok {
                            Ok(val)
                        } else {
                            Err(format!(
                                "type error: expected Nat (non-negative integer), got {} ({})",
                                val.to_display_string(),
                                val.type_name()
                            ))
                        };
                    }
                    "Float" => {
                        return match val {
                            Value::Float(_) | Value::Int(_) | Value::BigInt(_) | Value::Byte(_) => {
                                Ok(val)
                            }
                            other => Err(format!(
                                "type error: expected Float, got {}",
                                other.type_name()
                            )),
                        };
                    }
                    "Str" => {
                        return if matches!(val, Value::Str(_)) {
                            Ok(val)
                        } else {
                            Err(format!("type error: expected Str, got {}", val.type_name()))
                        };
                    }
                    "Bytes" => {
                        return match val {
                            Value::Bytes(_) | Value::Bits { .. } => Ok(val),
                            other => Err(format!(
                                "type error: expected Bytes, got {}",
                                other.type_name()
                            )),
                        };
                    }
                    "Map" => {
                        return if matches!(val, Value::Map(_)) {
                            Ok(val)
                        } else {
                            Err(format!("type error: expected Map, got {}", val.type_name()))
                        };
                    }
                    "Set" => {
                        return if matches!(val, Value::Set(_)) {
                            Ok(val)
                        } else {
                            Err(format!("type error: expected Set, got {}", val.type_name()))
                        };
                    }
                    "List" => {
                        return if matches!(val, Value::List(_)) {
                            Ok(val)
                        } else {
                            Err(format!("type error: expected List, got {}", val.type_name()))
                        };
                    }
                    "Fn" => {
                        return match val {
                            Value::Closure { .. }
                            | Value::BuiltinFn(_)
                            | Value::Inverse { .. } => Ok(val),
                            other => Err(format!("type error: expected Fn, got {}", other.type_name())),
                        };
                    }
                    "Range" => {
                        return if val.is_range() {
                            Ok(val)
                        } else {
                            Err(format!("type error: expected Range, got {}", val.type_name()))
                        };
                    }
                    "Lattice" => {
                        return if matches!(val, Value::Lattice(_)) {
                            Ok(val)
                        } else {
                            Err(format!(
                                "type error: expected Lattice, got {}",
                                val.type_name()
                            ))
                        };
                    }
                    "Matrix" => {
                        return if matches!(val, Value::Matrix { .. }) {
                            Ok(val)
                        } else {
                            Err(format!(
                                "type error: expected Matrix, got {}",
                                val.type_name()
                            ))
                        };
                    }
                    "Byte" => return coerce_for_type_expr(val, Some(&resolved), session),
                    _ if last.starts_with("Z_") || last.starts_with("F_") => {
                        if matches!(
                            val,
                            Value::Bool(_)
                                | Value::Str(_)
                                | Value::Bytes(_)
                                | Value::Bits { .. }
                                | Value::Struct { .. }
                                | Value::Range { .. }
                                | Value::Map(_)
                                | Value::List(_)
                        ) {
                            return Err(format!("type error: cannot coerce {} to {last}", val.type_name()));
                        }
                        return coerce_for_type_expr(val, Some(&resolved), session);
                    }
                    _ => {
                        // Enforce declared struct / enum names strictly.
                        let expected_disp = display_from_any_internal(last);
                        let expected_short =
                            expected_disp.rsplit('.').next().unwrap_or(&expected_disp);
                        let is_struct = session.structs.keys().any(|k| {
                            k == last || display_from_any_internal(k) == expected_disp
                        });
                        if is_struct {
                            return match &val {
                                Value::Struct { name, .. } => {
                                    let val_disp = display_from_any_internal(name);
                                    if name == last
                                        || val_disp == expected_disp
                                        || (name == &val_disp && val_disp == expected_short)
                                    {
                                        Ok(val)
                                    } else {
                                        Err(format!(
                                            "type error: expected struct '{expected_disp}', got Struct({val_disp})"
                                        ))
                                    }
                                }
                                other => Err(format!(
                                    "type error: expected struct '{expected_disp}', got {}",
                                    other.type_name()
                                )),
                            };
                        }
                        let is_enum = session.enums.keys().any(|k| {
                            k == last || display_from_any_internal(k) == expected_disp
                        });
                        if is_enum {
                            return match &val {
                                Value::Map(m)
                                    if matches!(m.get("__type"), Some(Value::Str(t)) if t == "Variant")
                                        && matches!(m.get("__enum"), Some(Value::Str(e)) if {
                                            let val_disp = display_from_any_internal(e);
                                            e == last
                                                || val_disp == expected_disp
                                                || (e == &val_disp && val_disp == expected_short)
                                        }) =>
                                {
                                    Ok(val)
                                }
                                other => Err(format!(
                                    "type error: expected enum '{expected_disp}', got {}",
                                    other.type_name()
                                )),
                            };
                        }
                        return Ok(val);
                    }
                }
            }
            if last == "Z" && args.len() == 1 {
                if matches!(
                    val,
                    Value::Bool(_)
                        | Value::Str(_)
                        | Value::Bytes(_)
                        | Value::Bits { .. }
                        | Value::Struct { .. }
                        | Value::Range { .. }
                        | Value::Map(_)
                        | Value::List(_)
                ) {
                    return Err(format!("type error: cannot coerce {} to Z(n)", val.type_name()));
                }
                return coerce_for_type_expr(val, Some(&resolved), session);
            }
            if last == "GF" && (args.len() == 1 || args.len() == 2) {
                let order = if let TypeArg::Expr(e) = &args[0] {
                    session
                        .eval_expr_cf(e)
                        .map_err(|e| e.into_error_string())?
                        .as_i128()?
                } else {
                    return Err("type error: GF order must be a value expression".to_string());
                };
                if order < 2 || (order & (order - 1)) != 0 {
                    return Err(format!(
                        "type error: GF order must be a power of 2 >= 2, got {order}"
                    ));
                }
                let deg_u32 = 127 - order.leading_zeros();
                if deg_u32 == 0 || deg_u32 > 64 {
                    return Err(format!(
                        "type error: GF(2^n) supports 1 <= n <= 64, got n = {deg_u32}"
                    ));
                }
                let deg = deg_u32 as u8;
                let expected_poly: Option<u64> = if let Some(p_arg) = args.get(1) {
                    let TypeArg::Expr(pe) = p_arg else {
                        return Err(
                            "type error: GF polynomial must be a value expression".to_string()
                        );
                    };
                    let pv = session
                        .eval_expr_cf(pe)
                        .map_err(|e| e.into_error_string())?;
                    let p_big = value_to_bigint(&pv)?;
                    let p_u128 = p_big.to_u128().ok_or_else(|| {
                        format!("type error: GF(2^{deg}) polynomial out of range: {p_big}")
                    })?;
                    if !math::gf_poly_is_irreducible_full(deg, p_u128)? {
                        return Err(format!(
                            "type error: GF(2^{deg}) polynomial 0x{p_u128:x} is reducible over GF(2)"
                        ));
                    }
                    let top = 1u128 << deg;
                    let low = (p_u128 - top) as u64;
                    Some(if deg < 64 { (1u64 << deg) | low } else { low })
                } else {
                    None
                };
                return match &val {
                    Value::GfElem {
                        deg: vdeg,
                        poly: vpoly,
                        ..
                    } => {
                        if *vdeg != deg {
                            return Err(format!(
                                "type error: expected GF(2^{deg}), got GF(2^{vdeg})"
                            ));
                        }
                        if let Some(ep) = expected_poly {
                            let mask = math::gf_mask(deg);
                            if (*vpoly & mask) != (ep & mask) {
                                return Err(format!(
                                    "type error: expected GF(2^{deg}, 0x{ep:x}), got GF(2^{vdeg}, 0x{vpoly:x})"
                                ));
                            }
                        }
                        Ok(val)
                    }
                    other => Err(format!(
                        "type error: expected GF(2^{deg}) element, got {}",
                        other.type_name()
                    )),
                };
            }
            if last == "Option" && args.len() == 1 {
                if matches!(val, Value::Unit) {
                    return Ok(Value::Unit);
                }
                if let TypeArg::Type(inner) = &args[0] {
                    return coerce_and_check_type(val, Some(inner), session);
                }
            }
            if last == "Secret" && args.len() == 1 {
                if let TypeArg::Type(inner) = &args[0] {
                    return coerce_and_check_type(val, Some(inner), session);
                }
            }
            Ok(val)
        }
        TypeExpr::Word(width_expr) => {
            if let Value::Bits { width, .. } = &val {
                let wv = session
                    .eval_expr_cf(width_expr)
                    .map_err(|e| e.into_error_string())?;
                let w_i = wv.as_i128()?;
                if w_i <= 0 || w_i > 65_536 {
                    return Err(format!("invalid Word width: {w_i}"));
                }
                let wu = w_i as usize;
                if *width != wu {
                    return Err(format!(
                        "type error: expected Word({wu}), got Bits({width})"
                    ));
                }
                return coerce_for_type_expr(val, Some(&resolved), session);
            }
            if matches!(
                val,
                Value::Bool(_)
                    | Value::Str(_)
                    | Value::Bytes(_)
                    | Value::Struct { .. }
                    | Value::Range { .. }
                    | Value::Map(_)
                    | Value::List(_)
            ) {
                return Err(format!("type error: cannot coerce {} to Word(w)", val.type_name()));
            }
            coerce_for_type_expr(val, Some(&resolved), session)
        }
        TypeExpr::Array { elem, len } => {
            let expected_len = if let Some(len_expr) = len {
                let lv = session
                    .eval_expr_cf(len_expr)
                    .map_err(|e| e.into_error_string())?;
                let li = lv.as_i128()?;
                if li < 0 {
                    return Err(format!("type error: negative array length {li}"));
                }
                Some(
                    usize::try_from(li)
                        .map_err(|_| format!("type error: array length out of range: {li}"))?,
                )
            } else {
                None
            };
            let byte_elem = is_scalar_byte_type_with_aliases(Some(elem), &session.type_aliases);
            match val {
                Value::List(xs) if byte_elem => {
                    if let Some(el) = expected_len {
                        if xs.len() != el {
                            return Err(format!(
                                "type error: expected array of length {el}, got length {}",
                                xs.len()
                            ));
                        }
                    }
                    let mut out = Vec::with_capacity(xs.len());
                    for x in xs {
                        out.push(x.as_u8()?);
                    }
                    Ok(Value::Bytes(out))
                }
                Value::List(xs) => {
                    if let Some(el) = expected_len {
                        if xs.len() != el {
                            return Err(format!(
                                "type error: expected array of length {el}, got length {}",
                                xs.len()
                            ));
                        }
                    }
                    let mut out = Vec::with_capacity(xs.len());
                    for x in xs {
                        out.push(coerce_and_check_type(x, Some(elem), session)?);
                    }
                    Ok(Value::List(out))
                }
                Value::Bytes(ref bs) if byte_elem => {
                    if let Some(el) = expected_len {
                        if bs.len() != el {
                            return Err(format!(
                                "type error: expected Byte[{el}], got Bytes({})",
                                bs.len()
                            ));
                        }
                    }
                    Ok(val)
                }
                Value::Bits { ref bytes, .. } if byte_elem => {
                    if let Some(el) = expected_len {
                        if bytes.len() != el {
                            return Err(format!(
                                "type error: expected Byte[{el}], got {} byte(s)",
                                bytes.len()
                            ));
                        }
                    }
                    Ok(val)
                }
                other => Err(format!(
                    "type error: expected array, got {}",
                    other.type_name()
                )),
            }
        }
        TypeExpr::Tuple(elem_tys) => match val {
            Value::Tuple(xs) => {
                if xs.len() != elem_tys.len() {
                    return Err(format!(
                        "type error: expected {}-tuple, got {}-tuple",
                        elem_tys.len(),
                        xs.len()
                    ));
                }
                let mut out = Vec::with_capacity(xs.len());
                for (x, et) in xs.into_iter().zip(elem_tys.iter()) {
                    out.push(coerce_and_check_type(x, Some(et), session)?);
                }
                Ok(Value::Tuple(out))
            }
            other => Err(format!(
                "type error: expected tuple, got {}",
                other.type_name()
            )),
        },
        TypeExpr::Fn { .. } => match val {
            Value::Closure { .. } | Value::BuiltinFn(_) | Value::Inverse { .. } => Ok(val),
            other => Err(format!("type error: expected Fn, got {}", other.type_name())),
        },
        _ => coerce_for_type_expr(val, Some(&resolved), session),
    }
}

/// Unused-import-safe helper to verify modular integer coercion errors remain clean.
#[allow(dead_code)]
fn _unused_mod_check(v: &Value, m: &num_bigint::BigInt) -> Result<Value, String> {
    let b = value_to_bigint(v)?;
    Ok(Value::ModInt {
        val: math::mod_norm(&b, m),
        modulus: m.clone(),
    })
}

/// Check whether an AST expression statically guarantees a `Bool` or integer literal for typing.
#[allow(dead_code)]
pub(crate) fn is_numeric_expr_node(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(_) | Expr::BigInt(_) | Expr::Float(_))
}
