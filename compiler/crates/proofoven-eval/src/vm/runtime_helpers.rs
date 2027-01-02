use super::builtin_dispatch::with_value_ref;
use super::types::{VmVal, MAX_LUT_FUNCTIONS};
use crate::eval::{
    checked_seq_index, eval_bin_cmp, eval_bin_cmp_with_literal, eval_try_values_equal,
    eval_values_equal_with_literal, try_call_builtin_override, EvalSession,
};
use crate::stdlib::{self, math};
use crate::value::Value;
use num_bigint::BigInt;
use proofoven_syntax::BinOp;
use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

static STDLIB_VM_GLOBALS: OnceLock<BTreeMap<String, VmVal>> = OnceLock::new();

fn lookup_stdlib_vmval(name: &str) -> Option<VmVal> {
    let map = STDLIB_VM_GLOBALS.get_or_init(|| {
        stdlib::stdlib_entries()
            .iter()
            .map(|(k, v)| (k.clone(), VmVal::from_value_ref(v)))
            .collect()
    });
    map.get(name).cloned()
}

#[cold]
#[inline(never)]
pub(super) fn call_bin_val_fallback(
    stack: &mut Vec<VmVal>,
    lv: VmVal,
    rv: VmVal,
    func: fn(Value, Value) -> Result<Value, crate::eval::ControlFlow>,
) -> Result<(), String> {
    match func(lv.into_value(), rv.into_value()) {
        Ok(v) => {
            stack.push(VmVal::from_value(v));
            Ok(())
        }
        Err(cf) => Err(cf.into_error_string()),
    }
}

#[cold]
#[inline(never)]
pub(super) fn call_cmp_fallback(
    stack: &mut Vec<VmVal>,
    lv: VmVal,
    rv: VmVal,
    op: BinOp,
) -> Result<(), String> {
    match with_value_ref(&lv, |l| with_value_ref(&rv, |r| eval_bin_cmp(op, l, r))) {
        Ok(v) => {
            stack.push(VmVal::from_value(v));
            Ok(())
        }
        Err(cf) => Err(cf.into_error_string()),
    }
}

pub(super) fn call_cmp_literal_fallback(
    stack: &mut Vec<VmVal>,
    lv: VmVal,
    rv: VmVal,
    op: BinOp,
) -> Result<(), String> {
    match with_value_ref(&lv, |l| with_value_ref(&rv, |r| eval_bin_cmp_with_literal(op, l, r))) {
        Ok(v) => {
            stack.push(VmVal::from_value(v));
            Ok(())
        }
        Err(cf) => Err(cf.into_error_string()),
    }
}

pub(super) fn vm_eq_fallback(lv: &VmVal, rv: &VmVal, literal: bool) -> Result<bool, String> {
    with_value_ref(lv, |l| {
        with_value_ref(rv, |r| {
            if literal {
                eval_values_equal_with_literal(l, r)
            } else {
                eval_try_values_equal(l, r)
            }
        })
    })
}

#[cold]
#[inline(never)]
pub(super) fn call_bin_fallback(
    stack: &mut Vec<VmVal>,
    lv: VmVal,
    rv: VmVal,
    func: fn(&Value, &Value) -> Result<Value, crate::eval::ControlFlow>,
) -> Result<(), String> {
    match with_value_ref(&lv, |l| with_value_ref(&rv, |r| func(l, r))) {
        Ok(v) => {
            stack.push(VmVal::from_value(v));
            Ok(())
        }
        Err(cf) => Err(cf.into_error_string()),
    }
}

#[inline]
pub(super) fn val_from_index(container: &Value, idx: i128, raw_index: Option<&Value>) -> Result<VmVal, String> {
    match container {
        Value::Struct { name, .. } => Err(format!(
            "cannot index into Struct '{name}' (use field access '.field')"
        )),
        Value::Range { .. } => Err("cannot index into Range".to_string()),
        Value::List(xs) | Value::Tuple(xs) => {
            let i = checked_seq_index(xs.len(), idx)?;
            xs.get(i)
                .map(VmVal::from_value_ref)
                .ok_or_else(|| format!("index {idx} out of bounds (len {})", xs.len()))
        }
        Value::Bytes(bs) => {
            let i = checked_seq_index(bs.len(), idx)?;
            bs.get(i)
                .map(|b| VmVal::Byte(*b))
                .ok_or_else(|| format!("byte index {idx} out of bounds (len {})", bs.len()))
        }
        Value::Bits { width, bytes } => {
            let i = checked_seq_index(*width, idx)?;
            if i >= *width {
                return Err(format!(
                    "bit index {idx} out of bounds for {width}-bit value"
                ));
            }
            let bit_pos_from_lsb = (*width - 1) - i;
            let byte_idx = bytes.len() - 1 - (bit_pos_from_lsb / 8);
            let bit = (bytes[byte_idx] >> (bit_pos_from_lsb % 8)) & 1;
            Ok(VmVal::Int(bit as i64))
        }
        Value::Matrix {
            rows, cols, data, ..
        } => {
            let i = checked_seq_index(*rows, idx)?;
            if i >= *rows {
                return Err(format!(
                    "matrix row index {idx} out of bounds (rows {})",
                    *rows
                ));
            }
            Ok(VmVal::Shared(Arc::new(Value::List(
                data[i * *cols..(i + 1) * *cols].to_vec(),
            ))))
        }
        Value::Str(s) => {
            let chars: Vec<char> = s.chars().collect();
            let i = checked_seq_index(chars.len(), idx)?;
            chars
                .get(i)
                .map(|c| VmVal::Shared(Arc::new(Value::Str(c.to_string()))))
                .ok_or_else(|| format!("string index {idx} out of bounds"))
        }
        Value::Map(m) => {
            let k = match raw_index {
                Some(Value::Str(s)) => s.clone(),
                Some(other) => other.to_display_string(),
                None => idx.to_string(),
            };
            m.get(&k)
                .map(VmVal::from_value_ref)
                .ok_or_else(|| format!("map key '{k}' not found"))
        }
        Value::Int(n) => {
            if idx < 0 || idx >= 128 {
                return Err(format!("bit index {idx} out of bounds for Int (0..128)"));
            }
            Ok(VmVal::from_i128((n >> (idx as u32)) & 1))
        }
        other => Err(format!("cannot index into {}", other.type_name())),
    }
}

#[inline]
pub(super) fn lookup_global_ref<'a>(session: &'a EvalSession, name: &str) -> Option<&'a Value> {
    for u in session.using_stack.iter().rev() {
        if let Some(v) = u.get(name) {
            return Some(v);
        }
    }
    if let Some(v) = session.scopes.first().and_then(|s| s.get(name)) {
        return Some(v);
    }
    stdlib::lookup_stdlib(name)
}

#[inline]
pub(super) fn lookup_global_in_session(session: &EvalSession, name: &str) -> Option<Value> {
    for u in session.using_stack.iter().rev() {
        if let Some(v) = u.get(name) {
            return Some(v.clone());
        }
    }
    if let Some(v) = session.scopes.first().and_then(|s| s.get(name)) {
        return Some(v.clone());
    }
    if let Some(v) = session.resolve_dynamic_mod_ring(name) {
        return Some(v);
    }
    if let Some(v) = stdlib::lookup_stdlib(name).cloned() {
        return Some(v);
    }
    if name == "declassify" {
        return Some(Value::BuiltinFn("declassify".to_string()));
    }
    None
}

#[inline]
pub(super) fn classify_global_callee(session: &EvalSession, name: &str) -> Option<BorrowedCallee> {
    for u in session.using_stack.iter().rev() {
        if let Some(v) = u.get(name) {
            return Some(classify_callee_ref(v));
        }
    }
    if let Some(v) = session.scopes.first().and_then(|s| s.get(name)) {
        return Some(classify_callee_ref(v));
    }
    if let Some(v) = session.resolve_dynamic_mod_ring(name) {
        return Some(classify_callee_ref(&v));
    }
    if let Some(v) = stdlib::lookup_stdlib(name) {
        return Some(classify_callee_ref(v));
    }
    if name == "declassify" {
        return Some(BorrowedCallee::Builtin("declassify".to_string()));
    }
    None
}

pub(super) enum BorrowedCallee {
    Builtin(String),
    UserFn(String),
    GfField { deg: u8, poly: u64 },
    ModRing(BigInt),
    Other(Value),
}

pub(super) fn classify_callee_ref(callee: &Value) -> BorrowedCallee {
    match callee {
        Value::BuiltinFn(s) => {
            if let Some(fname) = s.strip_prefix("fn:") {
                BorrowedCallee::UserFn(fname.to_string())
            } else if !s.contains(':') {
                BorrowedCallee::Builtin(s.clone())
            } else {
                BorrowedCallee::Other(callee.clone())
            }
        }
        Value::Map(m) => {
            if let Some(Value::Str(target)) = m.get("__call") {
                return BorrowedCallee::Builtin(target.clone());
            }
            if matches!(m.get("__type"), Some(Value::Str(t)) if t == "GFField") {
                if let (Some(deg), Some(poly)) = (
                    m.get("deg").and_then(|v| v.as_i128().ok()),
                    m.get("poly").and_then(|v| v.as_i128().ok()),
                ) {
                    return BorrowedCallee::GfField {
                        deg: deg as u8,
                        poly: poly as u64,
                    };
                }
            }
            if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ModRing") {
                if let Some(Ok(modulus)) = m.get("modulus").map(stdlib::value_to_bigint) {
                    return BorrowedCallee::ModRing(modulus);
                }
            }
            BorrowedCallee::Other(callee.clone())
        }
        _ => BorrowedCallee::Other(callee.clone()),
    }
}

#[inline]
pub(super) fn invoke_borrowed_value(
    session: &mut EvalSession,
    callee: &Value,
    arg_buf: &mut Vec<Value>,
) -> Result<Value, String> {
    match callee {
        Value::BuiltinFn(s) => {
            if let Some(fname) = s.strip_prefix("fn:") {
                session.exec_user_fn(fname, arg_buf, &[])
            } else if !s.contains(':') {
                if let Some(res) = try_call_builtin_override(s, arg_buf, &[], session) {
                    return res;
                }
                stdlib::call_builtin_ordered(s, arg_buf, &[], session)
            } else if let Some(oracle_name) = s.strip_prefix("RO:") {
                let out = stdlib::call_builtin_ordered(s, arg_buf, &[], session)?;
                if session.stub_returns_byte.contains(oracle_name) {
                    if let Value::Bytes(bs) = out {
                        return Ok(Value::Byte(bs.first().copied().unwrap_or(0)));
                    }
                }
                Ok(out)
            } else {
                let owned: Vec<Value> = arg_buf.drain(..).collect();
                session.invoke_value(callee, owned, Vec::new(), Vec::new())
            }
        }
        Value::Map(m) => {
            if let Some(Value::Str(target)) = m.get("__call") {
                return stdlib::call_builtin_ordered(target, arg_buf, &[], session);
            }
            if matches!(m.get("__type"), Some(Value::Str(t)) if t == "LatticeMethod") {
                let method = m
                    .get("__method")
                    .and_then(|v| v.as_str().ok())
                    .ok_or("invalid LatticeMethod: missing __method")?;
                let Some(Value::Lattice(lat)) = m.get("__self") else {
                    return Err("invalid LatticeMethod: missing __self Lattice".to_string());
                };
                return stdlib::lattice::call_method(lat, method, arg_buf, &[], session);
            }
            if matches!(m.get("__type"), Some(Value::Str(t)) if t == "GFField") {
                let arg = arg_buf
                    .first()
                    .ok_or("GF field constructor expects 1 argument")?;
                let deg = m.get("deg").ok_or("GFField missing deg")?.as_i128()? as u8;
                let poly = m.get("poly").ok_or("GFField missing poly")?.as_i128()? as u64;
                return math::coerce_to_gf(arg, deg, poly);
            }
            if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ModRing") {
                let arg = arg_buf
                    .first()
                    .ok_or("Z(n) ring constructor expects 1 argument")?;
                let modulus = stdlib::value_to_bigint(
                    m.get("modulus").ok_or("ModRing missing modulus")?,
                )?;
                return math::coerce_to_mod_int(arg, &modulus);
            }
            let owned: Vec<Value> = arg_buf.drain(..).collect();
            session.invoke_value(callee, owned, Vec::new(), Vec::new())
        }
        _ => {
            let owned: Vec<Value> = arg_buf.drain(..).collect();
            session.invoke_value(callee, owned, Vec::new(), Vec::new())
        }
    }
}

#[inline]
pub(super) fn invoke_classified_callee(
    session: &mut EvalSession,
    classified: BorrowedCallee,
    arg_buf: &mut Vec<Value>,
) -> Result<Value, String> {
    match classified {
        BorrowedCallee::Builtin(b) => {
            if let Some(res) = try_call_builtin_override(&b, arg_buf, &[], session) {
                return res;
            }
            stdlib::call_builtin_ordered(&b, arg_buf, &[], session)
        }
        BorrowedCallee::UserFn(f) => session.exec_user_fn(&f, arg_buf, &[]),
        BorrowedCallee::GfField { deg, poly } => {
            let arg = arg_buf
                .first()
                .ok_or("GF field constructor expects 1 argument")?;
            math::coerce_to_gf(arg, deg, poly)
        }
        BorrowedCallee::ModRing(modulus) => {
            let arg = arg_buf
                .first()
                .ok_or("Z(n) ring constructor expects 1 argument")?;
            math::coerce_to_mod_int(arg, &modulus)
        }
        BorrowedCallee::Other(v) => {
            let owned: Vec<Value> = arg_buf.drain(..).collect();
            session.invoke_value(&v, owned, Vec::new(), Vec::new())
        }
    }
}

#[inline]
pub(super) fn eval_field_borrowed(base: &Value, field: &str) -> Option<Result<VmVal, String>> {
    if field == "T" && matches!(base, Value::List(_) | Value::Matrix { .. }) {
        return Some(math::transpose_value(base).map(VmVal::from_value));
    }
    match base {
        Value::Matrix { rows, cols, .. } => Some(match field {
            "len" | "rows" => Ok(VmVal::from_i128(*rows as i128)),
            "cols" => Ok(VmVal::from_i128(*cols as i128)),
            other => Err(format!("unknown Matrix field '{other}'")),
        }),
        Value::Lattice(lat) => {
            Some(stdlib::lattice::get_field(lat, field).map(VmVal::from_value))
        }
        Value::Struct { name, fields } => Some(
            fields
                .get(field)
                .map(VmVal::from_value_ref)
                .ok_or_else(|| format!("struct '{name}' has no field '{field}'")),
        ),
        Value::Range {
            start,
            end,
            inclusive,
            step,
        } => Some(match field {
            "len" => {
                let count = Value::range_len(*start, *end, *inclusive, *step);
                usize::try_from(count)
                    .map(|n| VmVal::from_i128(n as i128))
                    .map_err(|_| format!("range length {count} exceeds platform usize::MAX"))
            }
            other => Err(format!("unknown Range field '{other}'")),
        }),
        Value::Bits { width, bytes } => Some(match field {
            "len" => Ok(VmVal::from_i128(*width as i128)),
            "to_hex" => Ok(VmVal::Shared(Arc::new(Value::Str(
                stdlib::text_bytes::hex_encode(bytes),
            )))),
            other => Err(format!("unknown Bits field '{other}'")),
        }),
        Value::Map(m) => {
            if let Some(v) = m.get(field) {
                return Some(Ok(VmVal::from_value_ref(v)));
            }
            if field == "len" {
                return Some(Ok(VmVal::from_i128(
                    m.keys().filter(|k| !k.starts_with("__")).count() as i128,
                )));
            }
            if field == "to_hex" && stdlib::crypto::is_ec_point(base) {
                return Some(
                    stdlib::crypto::ec_point_to_hex(base)
                        .map(|s| VmVal::Shared(Arc::new(Value::Str(s)))),
                );
            }
            Some(Err(format!("field '{field}' not found on map")))
        }
        Value::PartyViewVal(_) | Value::Inverse { .. } => None,
        Value::Bytes(bs) => Some(match field {
            "len" => Ok(VmVal::from_i128(bs.len() as i128)),
            "to_hex" => Ok(VmVal::Shared(Arc::new(Value::Str(
                stdlib::text_bytes::hex_encode(bs),
            )))),
            other => Err(format!("unknown Bytes field '{other}'")),
        }),
        Value::Tuple(xs) => {
            if field == "len" {
                return Some(Ok(VmVal::from_i128(xs.len() as i128)));
            }
            if let Ok(idx) = field.parse::<usize>() {
                return Some(xs.get(idx).map(VmVal::from_value_ref).ok_or_else(|| {
                    format!("tuple index '.{idx}' out of bounds (len {})", xs.len())
                }));
            }
            Some(Err(format!("field access '.{field}' unsupported on Tuple")))
        }
        Value::List(xs) => Some(match field {
            "len" => Ok(VmVal::from_i128(xs.len() as i128)),
            other => Err(format!("unknown List field '{other}'")),
        }),
        Value::Str(s) => Some(match field {
            "len" => Ok(VmVal::from_i128(s.chars().count() as i128)),
            "to_hex" => Ok(VmVal::Shared(Arc::new(Value::Str(
                stdlib::text_bytes::hex_encode(s.as_bytes()),
            )))),
            other => Err(format!("unknown Str field '{other}'")),
        }),
        other => Some(Err(format!(
            "field access '.{field}' unsupported on {}",
            other.type_name()
        ))),
    }
}

#[inline]
pub(super) fn lookup_global_vmval(session: &EvalSession, name: &str) -> Option<VmVal> {
    for u in session.using_stack.iter().rev() {
        if let Some(v) = u.get(name) {
            return Some(VmVal::from_value_ref(v));
        }
    }
    if let Some(v) = session.scopes.first().and_then(|s| s.get(name)) {
        return Some(VmVal::from_value_ref(v));
    }
    if let Some(v) = session.resolve_dynamic_mod_ring(name) {
        return Some(VmVal::from_value(v));
    }
    if let Some(v) = lookup_stdlib_vmval(name) {
        return Some(v);
    }
    if name == "declassify" {
        return Some(VmVal::Shared(Arc::new(Value::BuiltinFn(
            "declassify".to_string(),
        ))));
    }
    None
}

#[inline]
pub(super) fn using_overrides_name(session: &EvalSession, name: &str) -> bool {
    for u in session.using_stack.iter().rev() {
        if u.contains_key(name) {
            return true;
        }
    }
    false
}

#[inline]
pub(super) fn store_byte_lut(session: &mut EvalSession, fn_id: usize, input: u8, output: u8) {
    if !session.using_stack.is_empty() {
        return;
    }
    if fn_id < session.vm_byte_luts.len() {
        if let Some(lut) = session.vm_byte_luts[fn_id].as_mut() {
            lut[input as usize] = Some(output);
            return;
        }
    }
    if session.vm_lut_count >= MAX_LUT_FUNCTIONS {
        return;
    }
    if fn_id >= session.vm_byte_luts.len() {
        session.vm_byte_luts.resize_with(fn_id + 1, || None);
    }
    let mut table = Box::new([None; 256]);
    table[input as usize] = Some(output);
    session.vm_byte_luts[fn_id] = Some(table);
    session.vm_lut_count += 1;
}
