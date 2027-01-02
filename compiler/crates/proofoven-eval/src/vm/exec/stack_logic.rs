use super::VmState;
use crate::eval::{
    eval_bin_concat, eval_bin_in, eval_bin_inter, eval_bin_union, eval_unary_bitnot,
    eval_unary_neg, EvalSession,
};
use crate::stdlib::values_equal;
use crate::value::Value;
use crate::vm::builtin_dispatch::with_value_ref;
use crate::vm::runtime_helpers::{call_bin_fallback, lookup_global_vmval};
use crate::vm::types::{BytecodeChunk, VmVal};
use std::sync::Arc;

#[inline]
pub(super) fn exec_load_local(vm: &mut VmState, slot: u32, next_pc: usize) -> Result<(), String> {
    let v = match &vm.locals[vm.local_base + slot as usize] {
        VmVal::Int(n) => VmVal::Int(*n),
        VmVal::Byte(b) => VmVal::Byte(*b),
        VmVal::Bool(b) => VmVal::Bool(*b),
        VmVal::Unit => VmVal::Unit,
        VmVal::Uninit => return Err(format!("undefined local variable at slot {slot}")),
        VmVal::BigInt128(b) => VmVal::BigInt128(b.clone()),
        VmVal::Shared(arc) => VmVal::Shared(Arc::clone(arc)),
    };
    vm.stack.push(v);
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_load_local_or_global(vm: &mut VmState, session: &mut EvalSession, cur_chunk: &BytecodeChunk, slot: u32, name_idx: u32, next_pc: usize) -> Result<(), String> {
    let v = match &vm.locals[vm.local_base + slot as usize] {
        VmVal::Int(n) => VmVal::Int(*n),
        VmVal::Byte(b) => VmVal::Byte(*b),
        VmVal::Bool(b) => VmVal::Bool(*b),
        VmVal::Unit => VmVal::Unit,
        VmVal::BigInt128(b) => VmVal::BigInt128(b.clone()),
        VmVal::Shared(arc) => VmVal::Shared(Arc::clone(arc)),
        VmVal::Uninit => {
            let name = &cur_chunk.names[name_idx as usize];
            match lookup_global_vmval(session, name) {
                Some(gv) => gv,
                None => return Err(format!("undefined identifier: {name}")),
            }
        }
    };
    vm.stack.push(v);
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_store_local(vm: &mut VmState, slot: u32, next_pc: usize) -> Result<(), String> {
    let v = vm.pop_stack()?;
    let dst = &mut vm.locals[vm.local_base + slot as usize];
    match (&mut *dst, v) {
        (VmVal::Int(d), VmVal::Int(s)) => *d = s,
        (VmVal::Byte(d), VmVal::Byte(s)) => *d = s,
        (VmVal::Bool(d), VmVal::Bool(s)) => *d = s,
        (d, val) => *d = val,
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_take_local(vm: &mut VmState, slot: u32, next_pc: usize) -> Result<(), String> {
    let v = std::mem::replace(&mut vm.locals[vm.local_base + slot as usize], VmVal::Unit);
    vm.stack.push(v);
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_load_global(vm: &mut VmState, session: &mut EvalSession, cur_chunk: &BytecodeChunk, name_idx: u32, next_pc: usize) -> Result<(), String> {
    let name = &cur_chunk.names[name_idx as usize];
    match lookup_global_vmval(session, name) {
        Some(v) => vm.stack.push(v),
        None => return Err(format!("undefined identifier: {name}")),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_load_global_or_ident_str(vm: &mut VmState, session: &mut EvalSession, cur_chunk: &BytecodeChunk, name_idx: u32, next_pc: usize) -> Result<(), String> {
    let name = &cur_chunk.names[name_idx as usize];
    let key_str = match lookup_global_vmval(session, name) {
        Some(v) => match v.into_value() {
            Value::Str(s) => s,
            other => other.to_display_string(),
        },
        None => name.clone(),
    };
    vm.stack.push(VmVal::Shared(Arc::new(Value::Str(key_str))));
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_dup(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    if let Some(v) = vm.stack.last().cloned() {
        vm.stack.push(v);
    } else {
        return Err("VM stack underflow on Dup".to_string());
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_concat(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let rv = vm.pop_stack()?;
    let lv = vm.pop_stack()?;
    match (lv, rv) {
        (VmVal::Shared(mut l_arc), VmVal::Shared(r_arc)) => {
            let done = match (Arc::get_mut(&mut l_arc), r_arc.as_ref()) {
                (Some(Value::Bytes(lb)), Value::Bytes(rb)) => {
                    lb.extend_from_slice(rb);
                    true
                }
                (Some(Value::List(la)), Value::List(rb)) => {
                    la.extend_from_slice(rb);
                    true
                }
                _ => false,
            };
            if done {
                vm.stack.push(VmVal::Shared(l_arc));
            } else {
                match (l_arc.as_ref(), r_arc.as_ref()) {
                    (Value::Bytes(lb), Value::Bytes(rb)) => {
                        let mut out = Vec::with_capacity(lb.len() + rb.len());
                        out.extend_from_slice(lb);
                        out.extend_from_slice(rb);
                        vm.stack.push(VmVal::Shared(Arc::new(Value::Bytes(out))));
                    }
                    (Value::Bytes(lb), Value::List(xs))
                        if xs.iter().all(|x| {
                            matches!(x, Value::Byte(_))
                                || matches!(x, Value::Int(n) if (0..=255).contains(n))
                        }) =>
                    {
                        let mut out = Vec::with_capacity(lb.len() + xs.len());
                        out.extend_from_slice(lb);
                        for x in xs {
                            match x {
                                Value::Byte(b) => out.push(*b),
                                Value::Int(n) => out.push(*n as u8),
                                _ => {}
                            }
                        }
                        vm.stack.push(VmVal::Shared(Arc::new(Value::Bytes(out))));
                    }
                    _ => {
                        call_bin_fallback(&mut vm.stack, 
                            VmVal::Shared(l_arc),
                            VmVal::Shared(r_arc),
                            eval_bin_concat
                        )?;
                    }
                }
            }
        }
        (lv, rv) => {
            call_bin_fallback(&mut vm.stack, lv, rv, eval_bin_concat)?;
        }
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_inter(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let rv = vm.pop_stack()?;
    let lv = vm.pop_stack()?;
    call_bin_fallback(&mut vm.stack, lv, rv, eval_bin_inter)?;
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_union(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let rv = vm.pop_stack()?;
    let lv = vm.pop_stack()?;
    call_bin_fallback(&mut vm.stack, lv, rv, eval_bin_union)?;
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_in(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let rv = vm.pop_stack()?;
    let lv = vm.pop_stack()?;
    call_bin_fallback(&mut vm.stack, lv, rv, eval_bin_in)?;
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_implies(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let rv = vm.pop_stack()?;
    let lv = vm.pop_stack()?;
    let l = match lv.as_bool() {
        Ok(b) => b,
        Err(e) => return Err(e),
    };
    let r = match rv.as_bool() {
        Ok(b) => b,
        Err(e) => return Err(e),
    };
    vm.stack.push(VmVal::Bool(!l || r));
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_iff(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let rv = vm.pop_stack()?;
    let lv = vm.pop_stack()?;
    let l = match lv.as_bool() {
        Ok(b) => b,
        Err(e) => return Err(e),
    };
    let r = match rv.as_bool() {
        Ok(b) => b,
        Err(e) => return Err(e),
    };
    vm.stack.push(VmVal::Bool(l == r));
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_indist(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let rv = vm.pop_stack()?;
    let lv = vm.pop_stack()?;
    let eq = match (&lv, &rv) {
        (VmVal::Int(a), VmVal::Int(b)) => a == b,
        (VmVal::Bool(a), VmVal::Bool(b)) => a == b,
        _ => with_value_ref(&lv, |l| with_value_ref(&rv, |r| values_equal(l, r))),
    };
    vm.stack.push(VmVal::Bool(eq));
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_tensor(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let rv = vm.pop_stack()?;
    let lv = vm.pop_stack()?;
    vm.stack.push(VmVal::Shared(Arc::new(Value::Tuple(vec![
        lv.into_value(),
        rv.into_value(),
    ]))));
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_neg(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let v = vm.pop_stack()?;
    match v {
        VmVal::Int(n) => {
            if let Some(r) = n.checked_neg() {
                vm.stack.push(VmVal::Int(r));
            } else {
                vm.stack.push(VmVal::from_i128(-(n as i128)));
            }
        }
        VmVal::Byte(b) => vm.stack.push(VmVal::Int(-(b as i64))),
        other => match eval_unary_neg(other.into_value()) {
            Ok(r) => vm.stack.push(VmVal::from_value(r)),
            Err(cf) => return Err(cf.into_error_string()),
        },
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_bit_not(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let v = vm.pop_stack()?;
    match v {
        VmVal::Int(n) => vm.stack.push(VmVal::Int(!n)),
        VmVal::Byte(b) => vm.stack.push(VmVal::Byte(!b)),
        other => match eval_unary_bitnot(other.into_value()) {
            Ok(r) => vm.stack.push(VmVal::from_value(r)),
            Err(cf) => return Err(cf.into_error_string()),
        },
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_not(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let v = vm.pop_stack()?;
    match v.as_bool() {
        Ok(b) => vm.stack.push(VmVal::Bool(!b)),
        Err(e) => return Err(e),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_ensure_bool(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let v = vm.pop_stack()?;
    let b = v.as_bool()?;
    vm.stack.push(VmVal::Bool(b));
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_inv(vm: &mut VmState, session: &mut EvalSession, next_pc: usize) -> Result<(), String> {
    let v = vm.pop_stack()?;
    let val = v.into_value();
    match session.eval_inverse_value(val) {
        Ok(r) => vm.stack.push(VmVal::from_value(r)),
        Err(cf) => return Err(cf.into_error_string()),
    }
    vm.pc = next_pc;
    Ok(())
}
