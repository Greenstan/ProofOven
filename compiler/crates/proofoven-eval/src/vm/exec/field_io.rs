use super::VmState;
use crate::eval::{
    assign_struct_field_checked, coerce_and_check_type, value_len_extended, EvalSession,
};
use crate::value::Value;
use crate::vm::builtin_dispatch::with_value_ref;
use crate::vm::runtime_helpers::eval_field_borrowed;
use crate::vm::types::{BytecodeChunk, VmVal, NO_MSG};
use std::sync::Arc;

#[inline]
pub(super) fn exec_to_byte(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let v = vm.pop_stack()?;
    match v.as_u8() {
        Ok(b) => vm.stack.push(VmVal::Byte(b)),
        Err(e) => return Err(e),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_to_byte_lossy(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let v = vm.pop_stack()?;
    match v.as_u8_wrapping() {
        Ok(b) => vm.stack.push(VmVal::Byte(b)),
        Err(e) => return Err(e),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_coerce_type(vm: &mut VmState, session: &mut EvalSession, cur_chunk: &BytecodeChunk, ty_idx: u32, next_pc: usize) -> Result<(), String> {
    let v = vm.pop_stack()?.into_value();
    let ty = &cur_chunk.type_exprs[ty_idx as usize];
    vm.flush_budget(session);
    let res = coerce_and_check_type(v, Some(ty), session);
    vm.reload_budget(session);
    match res {
        Ok(coerced) => vm.stack.push(VmVal::from_value(coerced)),
        Err(e) => return Err(e),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_field_get(vm: &mut VmState, session: &mut EvalSession, cur_chunk: &BytecodeChunk, field_idx: u32, next_pc: usize) -> Result<(), String> {
    let bv = vm.pop_stack()?;
    let field = &cur_chunk.names[field_idx as usize];
    let fast = with_value_ref(&bv, |base| eval_field_borrowed(base, field));
    match fast {
        Some(Ok(v)) => vm.stack.push(v),
        Some(Err(e)) => return Err(e),
        None => match session.eval_field(bv.into_value(), field) {
            Ok(v) => vm.stack.push(VmVal::from_value(v)),
            Err(cf) => return Err(cf.into_error_string()),
        },
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_field_set_local(vm: &mut VmState, session: &mut EvalSession, cur_chunk: &BytecodeChunk, slot: u32, field_idx: u32, next_pc: usize) -> Result<(), String> {
    let val = vm.pop_stack()?.into_value();
    let field = &cur_chunk.names[field_idx as usize];
    vm.flush_budget(session);
    let idx = vm.local_base + slot as usize;
    let res = match &mut vm.locals[idx] {
        VmVal::Shared(arc) => match Arc::make_mut(arc) {
            Value::Struct { name, fields } => {
                assign_struct_field_checked(name, fields, field, val, session)
            }
            Value::Map(m) => {
                crate::eval::assign_map_field(m, field, val, &session.structs)
            }
            other => Err(format!("cannot field-assign on {}", other.type_name())),
        },
        other => Err(format!("cannot field-assign on {}", other.type_name())),
    };
    vm.reload_budget(session);
    res?;
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_slice(vm: &mut VmState, session: &mut EvalSession, has_start: bool, has_end: bool, inclusive: bool, next_pc: usize) -> Result<(), String> {
    let end = if has_end {
        match vm.pop_stack()?.as_i128() {
            Ok(n) => Some(n),
            Err(e) => return Err(e),
        }
    } else {
        None
    };
    let start = if has_start {
        match vm.pop_stack()?.as_i128() {
            Ok(n) => Some(n),
            Err(e) => return Err(e),
        }
    } else {
        None
    };
    let bv = vm.pop_stack()?;
    let res = with_value_ref(&bv, |base| session.eval_slice(base, start, end, inclusive));
    match res {
        Ok(v) => vm.stack.push(VmVal::from_value(v)),
        Err(cf) => return Err(cf.into_error_string()),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_len(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let Some(top) = vm.stack.last_mut() else {
        return Err("VM stack underflow".to_string());
    };
    match with_value_ref(top, value_len_extended) {
        Ok(n) => *top = VmVal::from_i128(n as i128),
        Err(e) => return Err(e),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_len_local(vm: &mut VmState, slot: u32, next_pc: usize) -> Result<(), String> {
    let res = match &vm.locals[vm.local_base + slot as usize] {
        VmVal::Shared(arc) => value_len_extended(arc.as_ref()),
        other => Err(format!("len() unsupported for {}", other.type_name())),
    };
    match res {
        Ok(n) => vm.stack.push(VmVal::from_i128(n as i128)),
        Err(e) => return Err(e),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_unpack_tuple(vm: &mut VmState, n: u32, next_pc: usize) -> Result<(), String> {
    let raw = vm.pop_stack()?;
    match raw {
        VmVal::Shared(arc) => match Arc::try_unwrap(arc) {
            Ok(Value::Tuple(items) | Value::List(items)) => {
                if items.len() != n as usize {
                    return Err(format!(
                        "tuple destructuring length mismatch: expected {n}, got {}",
                        items.len()
                    ));
                }
                for item in items.into_iter().rev() {
                    vm.stack.push(VmVal::from_value(item));
                }
            }
            Ok(other) => return Err(format!(
                "cannot destructure {} into tuple pattern",
                other.type_name()
            )),
            Err(arc) => match arc.as_ref() {
                Value::Tuple(items) | Value::List(items) => {
                    if items.len() != n as usize {
                        return Err(format!(
                            "tuple destructuring length mismatch: expected {n}, got {}",
                            items.len()
                        ));
                    }
                    for item in items.iter().rev() {
                        vm.stack.push(VmVal::from_value_ref(item));
                    }
                }
                other => return Err(format!(
                    "cannot destructure {} into tuple pattern",
                    other.type_name()
                )),
            },
        },
        other => return Err(format!(
            "cannot destructure {} into tuple pattern",
            other.type_name()
        )),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_assert(vm: &mut VmState, cur_chunk: &BytecodeChunk, msg_idx: u32, next_pc: usize) -> Result<(), String> {
    let cond = vm.pop_stack()?;
    let ok = match cond.as_bool() {
        Ok(b) => b,
        Err(e) => return Err(e),
    };
    if !ok {
        let m = if msg_idx == NO_MSG {
            "assertion failed"
        } else {
            cur_chunk.names[msg_idx as usize].as_str()
        };
        return Err(format!("assertion failed: {m}"));
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_print(vm: &mut VmState, session: &mut EvalSession, n: u32, next_pc: usize) -> Result<(), String> {
    let n_usize = n as usize;
    let start = vm.stack.len().saturating_sub(n_usize);
    let mut parts = Vec::with_capacity(n_usize);
    for v in vm.stack.drain(start..) {
        parts.push(match v.into_value() {
            Value::Str(s) => s,
            other => other.to_display_string(),
        });
    }
    session.prints.push(parts.join(" "));
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_log(vm: &mut VmState, session: &mut EvalSession, n: u32, next_pc: usize) -> Result<(), String> {
    let n_usize = n as usize;
    let start = vm.stack.len().saturating_sub(n_usize);
    if session.suppress_logs {
        vm.stack.truncate(start);
    } else {
        let mut parts = Vec::with_capacity(n_usize);
        for v in vm.stack.drain(start..) {
            parts.push(match v.into_value() {
                Value::Str(s) => s,
                other => other.to_display_string(),
            });
        }
        let line = parts.join(" ");
        session.logs.push(line.clone());
        session.record_trace("log", line);
    }
    vm.pc = next_pc;
    Ok(())
}
