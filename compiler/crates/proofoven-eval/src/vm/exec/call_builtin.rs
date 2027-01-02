use super::VmState;
use crate::eval::{try_call_builtin_override, value_len_extended, EvalSession};
use crate::stdlib;
use crate::value::Value;
use crate::vm::builtin_dispatch::{dispatch_stdlib_builtin, is_heavy_to_clone, with_value_ref};
use crate::vm::runtime_helpers::{invoke_borrowed_value, lookup_global_in_session};
use crate::vm::types::{BuiltinCallSite, BuiltinDispatch, BytecodeChunk, VmVal};
use std::sync::Arc;

#[inline]
pub(super) fn site_fast_ok(
    vm: &mut VmState,
    session: &EvalSession,
    site: &BuiltinCallSite,
    site_idx: u32,
) -> bool {
    if !session.using_stack.is_empty() {
        return false;
    }
    if site_idx < 64 {
        let bit = 1u64 << site_idx;
        if (vm.site_checked_mask & bit) != 0 {
            return (vm.site_fast_mask & bit) != 0;
        }
        let ok = match session.scopes.first().and_then(|s| s.get(site.root.as_str())) {
            None => true,
            Some(root_val) => site.matches_root_value(root_val),
        };
        vm.site_checked_mask |= bit;
        if ok {
            vm.site_fast_mask |= bit;
        }
        ok
    } else {
        match session.scopes.first().and_then(|s| s.get(site.root.as_str())) {
            None => true,
            Some(root_val) => site.matches_root_value(root_val),
        }
    }
}

#[inline]
pub(super) fn exec_call_builtin_direct(
    vm: &mut VmState,
    session: &mut EvalSession,
    cur_chunk: &BytecodeChunk,
    site_idx: u32,
    argc: u16,
    next_pc: usize,
) -> Result<(), String> {
    let site = &cur_chunk.builtin_sites[site_idx as usize];
    let argc_usize = argc as usize;
    let stack_start = vm.stack.len().saturating_sub(site.stack_argc);
    let fast_ok = site_fast_ok(vm, session, site, site_idx);
    if fast_ok {
        stdlib::warn_deprecated_alias(site.builtin, session);
        match site.dispatch {
            BuiltinDispatch::Byte1 if argc_usize == 1 => {
                if let Some(slot) = site.arg_slots[0] {
                    match vm.locals[vm.local_base + slot as usize].as_u8() {
                        Ok(b) => vm.stack.push(VmVal::Byte(b)),
                        Err(e) => return Err(e),
                    }
                } else {
                    let Some(top) = vm.stack.last_mut() else {
                        return Err("VM stack underflow".to_string());
                    };
                    match top.as_u8() {
                        Ok(b) => *top = VmVal::Byte(b),
                        Err(e) => return Err(e),
                    }
                }
                vm.pc = next_pc;
                return Ok(());
            }
            BuiltinDispatch::Len1 if argc_usize == 1 => {
                if let Some(slot) = site.arg_slots[0] {
                    match with_value_ref(
                        &vm.locals[vm.local_base + slot as usize],
                        value_len_extended,
                    ) {
                        Ok(n) => vm.stack.push(VmVal::from_i128(n as i128)),
                        Err(e) => return Err(e),
                    }
                } else {
                    let Some(top) = vm.stack.last_mut() else {
                        return Err("VM stack underflow".to_string());
                    };
                    match with_value_ref(top, value_len_extended) {
                        Ok(n) => *top = VmVal::from_i128(n as i128),
                        Err(e) => return Err(e),
                    }
                }
                vm.pc = next_pc;
                return Ok(());
            }
            BuiltinDispatch::XorBytes2 if argc_usize == 2 => {
                let s0 = site.arg_slots[0];
                let s1 = site.arg_slots[1];
                let a_ref = match s0 {
                    Some(slot) => &vm.locals[vm.local_base + slot as usize],
                    None => &vm.stack[stack_start],
                };
                let b_ref = match s1 {
                    Some(slot) => &vm.locals[vm.local_base + slot as usize],
                    None => &vm.stack[stack_start + usize::from(s0.is_none())],
                };
                if let (VmVal::Shared(aa), VmVal::Shared(ba)) = (a_ref, b_ref) {
                    if let (Value::Bytes(ab), Value::Bytes(bb)) =
                        (aa.as_ref(), ba.as_ref())
                    {
                        let out = match stdlib::text_bytes::xor_bytes_slice(ab, bb) {
                            Ok(out) => out,
                            Err(e) => return Err(e),
                        };
                        vm.stack.truncate(stack_start);
                        vm.stack.push(VmVal::Shared(Arc::new(Value::Bytes(out))));
                        vm.pc = next_pc;
                        return Ok(());
                    }
                }
            }
            BuiltinDispatch::Push2 if argc_usize == 2 => {
                let s0 = site.arg_slots[0];
                let s1 = site.arg_slots[1];
                let is_list = match s0 {
                    Some(slot) => matches!(
                        &vm.locals[vm.local_base + slot as usize],
                        VmVal::Shared(a) if matches!(a.as_ref(), Value::List(_))
                    ),
                    None => matches!(
                        &vm.stack[stack_start],
                        VmVal::Shared(a) if matches!(a.as_ref(), Value::List(_))
                    ),
                };
                if is_list {
                    let elem = match s1 {
                        Some(slot) => vm.locals[vm.local_base + slot as usize]
                            .clone()
                            .into_value(),
                        None => std::mem::replace(
                            &mut vm.stack[stack_start + usize::from(s0.is_none())],
                            VmVal::Unit,
                        )
                        .into_value(),
                    };
                    let result_val = match s0 {
                        Some(slot) => {
                            if let VmVal::Shared(arc) =
                                &vm.locals[vm.local_base + slot as usize]
                            {
                                if let Value::List(xs) = arc.as_ref() {
                                    let mut out = Vec::with_capacity(xs.len() + 1);
                                    out.extend_from_slice(xs);
                                    out.push(elem);
                                    VmVal::Shared(Arc::new(Value::List(out)))
                                } else {
                                    unreachable!()
                                }
                            } else {
                                unreachable!()
                            }
                        }
                        None => {
                            let list_val = std::mem::replace(
                                &mut vm.stack[stack_start],
                                VmVal::Unit,
                            );
                            if let VmVal::Shared(mut arc) = list_val {
                                if let Value::List(xs) = Arc::make_mut(&mut arc) {
                                    xs.push(elem);
                                }
                                VmVal::Shared(arc)
                            } else {
                                unreachable!()
                            }
                        }
                    };
                    vm.stack.truncate(stack_start);
                    vm.stack.push(result_val);
                    vm.pc = next_pc;
                    return Ok(());
                }
            }
            _ => {}
        }

        // Populate reusable `arg_buf`, move-borrowing heavy unique-Arc locals to avoid deep clones
        vm.arg_buf.clear();
        vm.restore_locals.clear();
        let mut s_idx = 0usize;
        for (i, &opt_slot) in site.arg_slots.iter().enumerate() {
            if let Some(slot) = opt_slot {
                let loc_idx = vm.local_base + slot as usize;
                let can_move = match &vm.locals[loc_idx] {
                    VmVal::Shared(arc) => {
                        Arc::strong_count(arc) == 1
                            && is_heavy_to_clone(arc.as_ref())
                            && !site.arg_slots[i + 1..].contains(&Some(slot))
                    }
                    _ => false,
                };
                if can_move {
                    let moved = std::mem::replace(&mut vm.locals[loc_idx], VmVal::Uninit);
                    vm.arg_buf.push(moved.into_value());
                    vm.restore_locals.push((i, loc_idx));
                } else {
                    let v = match &vm.locals[loc_idx] {
                        VmVal::Uninit | VmVal::Unit => Value::Unit,
                        VmVal::Bool(b) => Value::Bool(*b),
                        VmVal::Byte(b) => Value::Byte(*b),
                        VmVal::Int(n) => Value::Int(*n as i128),
                        VmVal::BigInt128(n) => Value::Int(**n),
                        VmVal::Shared(arc) => arc.as_ref().clone(),
                    };
                    vm.arg_buf.push(v);
                }
            } else {
                let sv = std::mem::replace(
                    &mut vm.stack[stack_start + s_idx],
                    VmVal::Unit,
                );
                s_idx += 1;
                vm.arg_buf.push(sv.into_value());
            }
        }
        vm.stack.truncate(stack_start);
        vm.flush_budget(session);
        let res = match try_call_builtin_override(site.builtin, &vm.arg_buf, &[], session) {
            Some(over) => over,
            None => dispatch_stdlib_builtin(site.dispatch, site.builtin, &vm.arg_buf, session),
        };
        for &(arg_i, loc_idx) in &vm.restore_locals {
            let val = std::mem::replace(&mut vm.arg_buf[arg_i], Value::Unit);
            vm.locals[loc_idx] = VmVal::Shared(Arc::new(val));
        }
        vm.restore_locals.clear();
        vm.arg_buf.clear();
        vm.reload_budget(session);
        match res {
            Ok(v) => vm.stack.push(VmVal::from_value(v)),
            Err(e) => return Err(e),
        }
    } else {
        // Cold fallback: `using_stack` is active or `scopes[0]` shadowed `site.root`
        vm.arg_buf.clear();
        let mut s_idx = 0usize;
        for &opt_slot in &site.arg_slots {
            if let Some(slot) = opt_slot {
                let v = match &vm.locals[vm.local_base + slot as usize] {
                    VmVal::Uninit | VmVal::Unit => Value::Unit,
                    VmVal::Bool(b) => Value::Bool(*b),
                    VmVal::Byte(b) => Value::Byte(*b),
                    VmVal::Int(n) => Value::Int(*n as i128),
                    VmVal::BigInt128(n) => Value::Int(**n),
                    VmVal::Shared(arc) => arc.as_ref().clone(),
                };
                vm.arg_buf.push(v);
            } else {
                let sv = std::mem::replace(
                    &mut vm.stack[stack_start + s_idx],
                    VmVal::Unit,
                );
                s_idx += 1;
                vm.arg_buf.push(sv.into_value());
            }
        }
        vm.stack.truncate(stack_start);
        let Some(mut callee) = lookup_global_in_session(session, &site.root) else {
            vm.arg_buf.clear();
            return Err(format!("undefined identifier: {}", site.root));
        };
        for field in &site.fields {
            callee = match session.eval_field(callee, field) {
                Ok(v) => v,
                Err(cf) => {
                    vm.arg_buf.clear();
                    return Err(cf.into_error_string());
                }
            };
        }
        vm.flush_budget(session);
        let res = invoke_borrowed_value(session, &callee, &mut vm.arg_buf);
        vm.arg_buf.clear();
        vm.reload_budget(session);
        match res {
            Ok(v) => vm.stack.push(VmVal::from_value(v)),
            Err(e) => return Err(e),
        }
    }
    vm.pc = next_pc;
    Ok(())
}
