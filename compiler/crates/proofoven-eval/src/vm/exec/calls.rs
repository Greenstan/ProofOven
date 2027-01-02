use super::call_builtin::site_fast_ok;
use super::VmState;
use crate::eval::{
    coerce_and_check_type, coerce_for_type_expr, is_scalar_byte_type_with_aliases,
    type_needs_non_byte_coercion, EvalSession,
};
use crate::stdlib;
use crate::value::Value;
use crate::vm::builtin_dispatch::with_value_ref;
use crate::vm::runtime_helpers::{
    classify_callee_ref, classify_global_callee, invoke_borrowed_value, invoke_classified_callee,
    lookup_global_in_session, lookup_global_ref, store_byte_lut, using_overrides_name,
};
use crate::vm::types::{BytecodeChunk, Frame, IterState, VmVal, MAX_CALL_DEPTH};
use std::sync::Arc;

#[inline]
#[allow(clippy::too_many_arguments)]
pub(super) fn exec_call_direct<'a>(
    vm: &mut VmState,
    session: &mut EvalSession,
    chunks: &'a [Option<Arc<BytecodeChunk>>],
    cur_chunk: &'a BytecodeChunk,
    fn_id: u32,
    name_idx: u32,
    argc: u16,
    next_pc: usize,
) -> Result<&'a BytecodeChunk, String> {
    let fn_id_usize = fn_id as usize;
    let no_overrides = session.using_stack.is_empty();
    let overridden = if no_overrides {
        false
    } else {
        let name = &cur_chunk.names[name_idx as usize];
        using_overrides_name(session, name)
    };
    let target_chunk = if !overridden {
        chunks.get(fn_id_usize).and_then(|c| c.as_ref())
    } else {
        None
    };
    if let Some(callee_chunk) = target_chunk {
        let argc = argc as usize;
        let callee = callee_chunk.as_ref();

        // Pure fn(Byte) -> Byte lazy LUT fast path (disabled when using_stack non-empty or @constant_time)
        let mut next_lut_fill: Option<(usize, u8)> = None;
        if callee.pure_byte_lut_eligible && argc == 1 && no_overrides {
            if let Some(arg_val) = vm.stack.last() {
                if let Ok(input_b) = arg_val.as_u8() {
                    if let Some(Some(lut)) = session.vm_byte_luts.get(fn_id_usize) {
                        if let Some(cached) = lut[input_b as usize] {
                            vm.tick_step()?;
                            if let Some(slot) = vm.stack.last_mut() {
                                *slot = VmVal::Byte(cached);
                            } else {
                                return Err("VM stack underflow".to_string());
                            }
                            vm.pc = next_pc;
                            return Ok(cur_chunk);
                        }
                    }
                    next_lut_fill = Some((fn_id_usize, input_b));
                }
            }
        }

        vm.tick_step()?;
        if vm.frames.len() >= MAX_CALL_DEPTH {
            return Err("call stack overflow".to_string());
        }
        // W7-16 / AUD-EVL-57 / DS:EXT-GW5-223: If trailing omitted parameters have defaults,
        // delegate to `session.exec_user_fn` so defaults are evaluated identically to AST eval.
        if argc < callee.params
            && argc >= callee.required_params
            && callee.param_has_default[argc..].iter().all(|&has_def| has_def)
        {
            let name = &cur_chunk.names[name_idx as usize];
            let arg_start = vm.stack.len().saturating_sub(argc);
            vm.arg_buf.clear();
            for v in vm.stack.drain(arg_start..) {
                vm.arg_buf.push(v.into_value());
            }
            vm.flush_budget(session);
            let res = session.exec_user_fn(name, &vm.arg_buf, &[]);
            vm.arg_buf.clear();
            vm.reload_budget(session);
            match res {
                Ok(v) => vm.stack.push(VmVal::from_value(v)),
                Err(e) => return Err(e),
            }
            vm.pc = next_pc;
            return Ok(cur_chunk);
        }
        // CHK-02: Strict arity checking in VM direct call binding.
        if argc != callee.params {
            return Err(if argc < callee.params {
                format!(
                    "missing required argument(s) in call to '{}': expected {}, got {}",
                    callee.name, callee.params, argc
                )
            } else {
                format!(
                    "too many positional arguments in call to '{}': expected {}, got {}",
                    callee.name, callee.params, argc
                )
            });
        }
        let arg_start = vm.stack.len().saturating_sub(argc);
        let new_local_base = vm.locals.len();
        let new_iter_base = vm.iters.len();
        vm.locals.resize(new_local_base + callee.num_locals, VmVal::Uninit);
        for i in 0..callee.params {
            let mut v = std::mem::replace(&mut vm.stack[arg_start + i], VmVal::Unit);
            if callee.param_is_byte.get(i).copied().unwrap_or(false) {
                match v.as_u8() {
                    Ok(b) => v = VmVal::Byte(b),
                    Err(e) => return Err(e),
                }
            } else if callee.has_non_byte_param_coercion {
                if let Some(ty) = callee.param_types.get(i).and_then(|t| t.as_ref()) {
                    vm.flush_budget(session);
                    let res = coerce_and_check_type(v.into_value(), Some(ty), session);
                    vm.reload_budget(session);
                    match res {
                        Ok(coerced) => v = VmVal::from_value(coerced),
                        Err(e) => return Err(e),
                    }
                }
            }
            vm.locals[new_local_base + i] = v;
        }
        vm.stack.truncate(arg_start);
        vm.iters.resize_with(new_iter_base + callee.num_iters, || IterState::Empty);

        vm.frames.push(Frame {
            chunk_id: vm.cur_id,
            pc: next_pc,
            local_base: vm.local_base,
            iter_base: vm.iter_base,
            lut_fill: vm.cur_lut_fill,
            site_checked_mask: vm.site_checked_mask,
            site_fast_mask: vm.site_fast_mask,
        });
        vm.cur_id = fn_id_usize;
        vm.local_base = new_local_base;
        vm.iter_base = new_iter_base;
        vm.cur_lut_fill = next_lut_fill;
        vm.site_checked_mask = 0;
        vm.site_fast_mask = 0;
        vm.pc = 0;
        return Ok(callee);
    } else {
        let name = &cur_chunk.names[name_idx as usize];
        let arg_start = vm.stack.len().saturating_sub(argc as usize);
        vm.arg_buf.clear();
        for v in vm.stack.drain(arg_start..) {
            vm.arg_buf.push(v.into_value());
        }
        let classified = classify_global_callee(session, name);
        vm.flush_budget(session);
        let res = if let Some(c) = classified {
            invoke_classified_callee(session, c, &mut vm.arg_buf)
        } else {
            session.exec_user_fn(name, &vm.arg_buf, &[])
        };
        vm.arg_buf.clear();
        vm.reload_budget(session);
        match res {
            Ok(v) => vm.stack.push(VmVal::from_value(v)),
            Err(e) => return Err(e),
        }
        vm.pc = next_pc;
    }
    Ok(cur_chunk)
}

#[inline]
pub(super) fn exec_call_global_field(
    vm: &mut VmState,
    session: &mut EvalSession,
    cur_chunk: &BytecodeChunk,
    mod_idx: u32,
    field_idx: u32,
    argc: u16,
    next_pc: usize,
) -> Result<(), String> {
    let mod_name = &cur_chunk.names[mod_idx as usize];
    let field_name = &cur_chunk.names[field_idx as usize];
    let arg_start = vm.stack.len().saturating_sub(argc as usize);
    vm.arg_buf.clear();
    for v in vm.stack.drain(arg_start..) {
        vm.arg_buf.push(v.into_value());
    }
    let direct_classified = match lookup_global_ref(session, mod_name) {
        Some(Value::Map(m)) => m.get(field_name.as_str()).map(classify_callee_ref),
        _ => None,
    };
    if let Some(classified) = direct_classified {
        vm.flush_budget(session);
        let res = invoke_classified_callee(session, classified, &mut vm.arg_buf);
        vm.arg_buf.clear();
        vm.reload_budget(session);
        match res {
            Ok(v) => vm.stack.push(VmVal::from_value(v)),
            Err(e) => return Err(e),
        }
    } else {
        let Some(base_val) = lookup_global_in_session(session, mod_name) else {
            vm.arg_buf.clear();
            return Err(format!("undefined identifier: {mod_name}"));
        };
        let callee = match session.eval_field(base_val, field_name) {
            Ok(v) => v,
            Err(cf) => {
                vm.arg_buf.clear();
                return Err(cf.into_error_string());
            }
        };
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

#[inline]
pub(super) fn exec_store_local_push(
    vm: &mut VmState,
    session: &mut EvalSession,
    cur_chunk: &BytecodeChunk,
    slot: u32,
    site_idx: u32,
    next_pc: usize,
) -> Result<(), String> {
    let site = &cur_chunk.builtin_sites[site_idx as usize];
    let elem = vm.pop_stack()?;
    let loc_idx = vm.local_base + slot as usize;
    let fast_ok = site_fast_ok(vm, session, site, site_idx);
    if fast_ok {
        if let VmVal::Shared(arc) = &mut vm.locals[loc_idx] {
            if matches!(arc.as_ref(), Value::List(_)) {
                if let Value::List(xs) = Arc::make_mut(arc) {
                    xs.push(elem.into_value());
                    vm.pc = next_pc;
                    return Ok(());
                }
            }
        }
    }
    // Fallback for shadowed `push`/`append` or non-List target
    vm.arg_buf.clear();
    vm.arg_buf.push(vm.locals[loc_idx].clone().into_value());
    vm.arg_buf.push(elem.into_value());
    let Some(classified) =
        lookup_global_ref(session, &site.root).map(classify_callee_ref)
    else {
        vm.arg_buf.clear();
        return Err(format!("undefined identifier: {}", site.root));
    };
    vm.flush_budget(session);
    let res = invoke_classified_callee(session, classified, &mut vm.arg_buf);
    vm.arg_buf.clear();
    vm.reload_budget(session);
    match res {
        Ok(v) => vm.locals[loc_idx] = VmVal::from_value(v),
        Err(e) => return Err(e),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_call_global(
    vm: &mut VmState,
    session: &mut EvalSession,
    cur_chunk: &BytecodeChunk,
    name_idx: u32,
    argc: u16,
    next_pc: usize,
) -> Result<(), String> {
    let name = &cur_chunk.names[name_idx as usize];
    // Fast path for table-based sbox calls (e.g., `aes_sbox(x)`)
    if argc == 1 && session.using_stack.is_empty() {
        if let Some(sbox) = session.sboxes.get(name.as_str()) {
            if let Some(tbl) = &sbox.table {
                if !type_needs_non_byte_coercion(
                    sbox.param.ty.as_ref(),
                    &session.type_aliases,
                ) && !type_needs_non_byte_coercion(
                    sbox.ret.as_ref(),
                    &session.type_aliases,
                ) {
                    let arg = vm.pop_stack()?;
                    let idx = if is_scalar_byte_type_with_aliases(
                        sbox.param.ty.as_ref(),
                        &session.type_aliases,
                    ) {
                        match arg.as_u8() {
                            Ok(b) => b as usize,
                            Err(e) => return Err(e),
                        }
                    } else {
                        match arg.as_i128() {
                            Ok(n) => match usize::try_from(n) {
                                Ok(idx) => idx,
                                Err(_) => {
                                    return Err(format!("sbox {name} index {n} out of bounds"))
                                }
                            },
                            Err(e) => return Err(e),
                        }
                    };
                    match tbl.get(idx) {
                        Some(&v) => {
                            if is_scalar_byte_type_with_aliases(
                                sbox.ret.as_ref(),
                                &session.type_aliases,
                            ) {
                                vm.stack.push(VmVal::Byte((v & 0xFF) as u8));
                            } else {
                                vm.stack.push(VmVal::from_i128(v));
                            }
                            vm.pc = next_pc;
                            return Ok(());
                        }
                        None => {
                            return Err(format!("sbox {name} index {idx} out of bounds"))
                        }
                    }
                }
            }
        }
    }
    let arg_start = vm.stack.len().saturating_sub(argc as usize);
    vm.arg_buf.clear();
    for v in vm.stack.drain(arg_start..) {
        vm.arg_buf.push(v.into_value());
    }
    let Some(classified) = classify_global_callee(session, name) else {
        vm.arg_buf.clear();
        return Err(format!("undefined identifier: {name}"));
    };
    vm.flush_budget(session);
    let res = invoke_classified_callee(session, classified, &mut vm.arg_buf);
    vm.arg_buf.clear();
    vm.reload_budget(session);
    match res {
        Ok(v) => vm.stack.push(VmVal::from_value(v)),
        Err(e) => return Err(e),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_call_method1(
    vm: &mut VmState,
    session: &mut EvalSession,
    cur_chunk: &BytecodeChunk,
    name_idx: u32,
    next_pc: usize,
) -> Result<(), String> {
    let arg0 = vm.pop_stack()?.into_value();
    let recv = vm.pop_stack()?.into_value();
    let method = &cur_chunk.names[name_idx as usize];
    vm.flush_budget(session);
    let res = if matches!(
        recv,
        Value::List(_) | Value::Bytes(_) | Value::Matrix { .. }
    ) {
        stdlib::call_builtin_ordered(method, &[recv, arg0], &[], session)
    } else {
        match session.eval_field(recv, method) {
            Ok(mval) => session.invoke_value(&mval, vec![arg0], Vec::new(), Vec::new()),
            Err(cf) => Err(cf.into_error_string()),
        }
    };
    vm.reload_budget(session);
    match res {
        Ok(v) => vm.stack.push(VmVal::from_value(v)),
        Err(e) => return Err(e),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_call_value(
    vm: &mut VmState,
    session: &mut EvalSession,
    argc: u16,
    next_pc: usize,
) -> Result<(), String> {
    let arg_start = vm.stack.len().saturating_sub(argc as usize);
    vm.arg_buf.clear();
    for v in vm.stack.drain(arg_start..) {
        vm.arg_buf.push(v.into_value());
    }
    let callee = vm.pop_stack()?;
    vm.flush_budget(session);
    let res = with_value_ref(&callee, |c| {
        invoke_borrowed_value(session, c, &mut vm.arg_buf)
    });
    vm.arg_buf.clear();
    vm.reload_budget(session);
    match res {
        Ok(v) => vm.stack.push(VmVal::from_value(v)),
        Err(e) => return Err(e),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_return(
    vm: &mut VmState,
    session: &mut EvalSession,
    cur_chunk: &BytecodeChunk,
) -> Result<Option<Value>, String> {
    let mut ret_val = vm.pop_stack()?;
    if cur_chunk.ret_is_byte {
        let coerced = if cur_chunk.ret_is_bits8 {
            ret_val.as_u8_wrapping()
        } else {
            ret_val.as_u8()
        };
        match coerced {
            Ok(b) => ret_val = VmVal::Byte(b),
            Err(e) => return Err(e),
        }
    } else if cur_chunk.has_non_byte_ret_coercion {
        if let Some(ty) = cur_chunk.ret_type.as_ref() {
            vm.flush_budget(session);
            let res = coerce_for_type_expr(ret_val.into_value(), Some(ty), session);
            vm.reload_budget(session);
            match res {
                Ok(coerced) => ret_val = VmVal::from_value(coerced),
                Err(e) => return Err(e),
            }
        }
    }
    if let Some((fid, in_b)) = vm.cur_lut_fill {
        if let VmVal::Byte(out_b) = ret_val {
            store_byte_lut(session, fid, in_b, out_b);
        }
    }
    if let Some(frame) = vm.frames.pop() {
        vm.locals.truncate(vm.local_base);
        vm.iters.truncate(vm.iter_base);
        vm.local_base = frame.local_base;
        vm.iter_base = frame.iter_base;
        vm.cur_id = frame.chunk_id;
        vm.cur_lut_fill = frame.lut_fill;
        vm.site_checked_mask = frame.site_checked_mask;
        vm.site_fast_mask = frame.site_fast_mask;
        vm.pc = frame.pc;
        vm.stack.push(ret_val);
        Ok(None)
    } else {
        vm.flush_budget(session);
        Ok(Some(ret_val.into_value()))
    }
}
