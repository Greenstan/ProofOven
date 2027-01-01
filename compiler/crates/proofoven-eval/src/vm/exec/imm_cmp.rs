use super::VmState;
use crate::eval::{
    eval_bin_add, eval_bin_bitand, eval_bin_bitor, eval_bin_mod, eval_bin_shl, eval_bin_shr, eval_bin_sub,
    eval_bin_xor,
};
use crate::stdlib::values_equal_with_literal;
use crate::value::Value;
use crate::vm::runtime_helpers::{
    call_bin_fallback, call_bin_val_fallback, call_cmp_fallback, call_cmp_literal_fallback,
    vm_eq_fallback,
};
use crate::vm::types::VmVal;
use proofoven_syntax::BinOp;

macro_rules! int_cmp_op_in_place {
    ($vm:expr, $next_pc:expr, $cmp:tt, $bin_op:expr) => {{
        let len = $vm.stack.len();
        if len < 2 {
            return Err("VM stack underflow".to_string());
        }
        let fast = match (&$vm.stack[len - 2], &$vm.stack[len - 1]) {
            (VmVal::Int(a), VmVal::Int(b)) => Some(a $cmp b),
            (VmVal::Byte(a), VmVal::Byte(b)) => Some(a $cmp b),
            (VmVal::Byte(a), VmVal::Int(b)) => Some((*a as i64) $cmp *b),
            (VmVal::Int(a), VmVal::Byte(b)) => Some(*a $cmp (*b as i64)),
            _ => None,
        };
        if let Some(res) = fast {
            $vm.stack[len - 2] = VmVal::Bool(res);
            $vm.stack.truncate(len - 1);
        } else {
            let rv = $vm.stack.pop().unwrap();
            let lv = $vm.stack.pop().unwrap();
            call_cmp_fallback(&mut $vm.stack, lv, rv, $bin_op)?;
        }
        $vm.pc = $next_pc;
        Ok(())
    }};
}

macro_rules! int_cmp_op_in_place_lit {
    ($vm:expr, $next_pc:expr, $cmp:tt, $bin_op:expr) => {{
        let len = $vm.stack.len();
        if len < 2 {
            return Err("VM stack underflow".to_string());
        }
        let fast = match (&$vm.stack[len - 2], &$vm.stack[len - 1]) {
            (VmVal::Int(a), VmVal::Int(b)) => Some(a $cmp b),
            (VmVal::Byte(a), VmVal::Byte(b)) => Some(a $cmp b),
            (VmVal::Byte(a), VmVal::Int(b)) => Some((*a as i64) $cmp *b),
            (VmVal::Int(a), VmVal::Byte(b)) => Some(*a $cmp (*b as i64)),
            _ => None,
        };
        if let Some(res) = fast {
            $vm.stack[len - 2] = VmVal::Bool(res);
            $vm.stack.truncate(len - 1);
        } else {
            let rv = $vm.stack.pop().unwrap();
            let lv = $vm.stack.pop().unwrap();
            call_cmp_literal_fallback(&mut $vm.stack, lv, rv, $bin_op)?;
        }
        $vm.pc = $next_pc;
        Ok(())
    }};
}

#[inline]
pub(super) fn exec_bit_and_imm(vm: &mut VmState, imm: i64, next_pc: usize) -> Result<(), String> {
    let Some(top) = vm.stack.last_mut() else {
        return Err("VM stack underflow".to_string());
    };
    match top {
        VmVal::Int(a) => *a &= imm,
        VmVal::Byte(a) if (0..=255).contains(&imm) => *a &= imm as u8,
        _ => {
            let lv = vm.stack.pop().unwrap();
            call_bin_fallback(&mut vm.stack, lv, VmVal::Int(imm), eval_bin_bitand)?;
        }
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_bit_xor_imm(vm: &mut VmState, imm: i64, next_pc: usize) -> Result<(), String> {
    let Some(top) = vm.stack.last_mut() else {
        return Err("VM stack underflow".to_string());
    };
    match top {
        VmVal::Int(a) => *a ^= imm,
        VmVal::Byte(a) if (0..=255).contains(&imm) => *a ^= imm as u8,
        _ => {
            let lv = vm.stack.pop().unwrap();
            call_bin_fallback(&mut vm.stack, lv, VmVal::Int(imm), eval_bin_xor)?;
        }
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_bit_or_imm(vm: &mut VmState, imm: i64, next_pc: usize) -> Result<(), String> {
    let Some(top) = vm.stack.last_mut() else {
        return Err("VM stack underflow".to_string());
    };
    match top {
        VmVal::Int(a) => *a |= imm,
        VmVal::Byte(a) if (0..=255).contains(&imm) => *a |= imm as u8,
        _ => {
            let lv = vm.stack.pop().unwrap();
            call_bin_fallback(&mut vm.stack, lv, VmVal::Int(imm), eval_bin_bitor)?;
        }
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_shl_imm(vm: &mut VmState, shift: u8, next_pc: usize) -> Result<(), String> {
    let Some(top) = vm.stack.last_mut() else {
        return Err("VM stack underflow".to_string());
    };
    let s = shift as u32;
    match top {
        VmVal::Int(a) => {
            let av = *a;
            let shifted = av.wrapping_shl(s);
            if (shifted >> s) == av {
                *a = shifted;
            } else {
                *top = VmVal::from_i128((av as i128) << s);
            }
        }
        VmVal::Byte(a) if shift <= 8 => {
            *a = if shift >= 8 { 0 } else { *a << shift };
        }
        _ => {
            let lv = vm.stack.pop().unwrap();
            if let Err(msg) = call_bin_val_fallback(
                &mut vm.stack,
                lv,
                VmVal::Int(shift as i64),
                eval_bin_shl,
            ) {
                return Err(msg);
            }
        }
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_shr_imm(vm: &mut VmState, shift: u8, next_pc: usize) -> Result<(), String> {
    let Some(top) = vm.stack.last_mut() else {
        return Err("VM stack underflow".to_string());
    };
    match top {
        VmVal::Int(a) => *a >>= shift as u32,
        VmVal::Byte(a) if shift <= 8 => {
            *a = if shift >= 8 { 0 } else { *a >> shift };
        }
        _ => {
            let lv = vm.stack.pop().unwrap();
            if let Err(msg) = call_bin_val_fallback(
                &mut vm.stack,
                lv,
                VmVal::Int(shift as i64),
                eval_bin_shr,
            ) {
                return Err(msg);
            }
        }
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_add_imm(vm: &mut VmState, imm: i64, next_pc: usize) -> Result<(), String> {
    let Some(top) = vm.stack.last_mut() else {
        return Err("VM stack underflow".to_string());
    };
    match top {
        VmVal::Int(a) => {
            if let Some(r) = a.checked_add(imm) {
                *a = r;
            } else {
                *top = VmVal::from_i128(*a as i128 + imm as i128);
            }
        }
        VmVal::Byte(a) => {
            let av = *a;
            *top = match (av as i64).checked_add(imm) {
                Some(r) => VmVal::Int(r),
                None => VmVal::from_i128(av as i128 + imm as i128),
            };
        }
        _ => {
            let lv = vm.stack.pop().unwrap();
            call_bin_fallback(&mut vm.stack, lv, VmVal::Int(imm), eval_bin_add)?;
        }
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_sub_imm(vm: &mut VmState, imm: i64, next_pc: usize) -> Result<(), String> {
    let Some(top) = vm.stack.last_mut() else {
        return Err("VM stack underflow".to_string());
    };
    match top {
        VmVal::Int(a) => {
            if let Some(r) = a.checked_sub(imm) {
                *a = r;
            } else {
                *top = VmVal::from_i128(*a as i128 - imm as i128);
            }
        }
        VmVal::Byte(a) => {
            let av = *a;
            *top = match (av as i64).checked_sub(imm) {
                Some(r) => VmVal::Int(r),
                None => VmVal::from_i128(av as i128 - imm as i128),
            };
        }
        _ => {
            let lv = vm.stack.pop().unwrap();
            call_bin_fallback(&mut vm.stack, lv, VmVal::Int(imm), eval_bin_sub)?;
        }
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_mod_imm(vm: &mut VmState, imm: i64, next_pc: usize) -> Result<(), String> {
    let Some(top) = vm.stack.last_mut() else {
        return Err("VM stack underflow".to_string());
    };
    let m = imm;
    match top {
        VmVal::Int(a) if m > 0 => *a = a.rem_euclid(m),
        VmVal::Byte(a) if m > 0 => {
            let av = *a;
            *top = VmVal::Int((av as i64).rem_euclid(m));
        }
        _ => {
            let lv = vm.stack.pop().unwrap();
            call_bin_fallback(&mut vm.stack, lv, VmVal::Int(m), eval_bin_mod)?;
        }
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_load_local_bit_and_imm(vm: &mut VmState, slot: u32, imm: i64, next_pc: usize) -> Result<(), String> {
    match &vm.locals[vm.local_base + slot as usize] {
        VmVal::Int(a) => vm.stack.push(VmVal::Int(*a & imm)),
        VmVal::Byte(a) if (0..=255).contains(&imm) => {
            vm.stack.push(VmVal::Byte(*a & (imm as u8)))
        }
        other => {
            let lv = other.clone();
            call_bin_fallback(&mut vm.stack, lv, VmVal::Int(imm), eval_bin_bitand)?;
        }
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_store_local_xor_local(vm: &mut VmState, dst: u32, src: u32, next_pc: usize) -> Result<(), String> {
    let di = vm.local_base + dst as usize;
    let si = vm.local_base + src as usize;
    let fast = match (&vm.locals[di], &vm.locals[si]) {
        (VmVal::Int(a), VmVal::Int(b)) => Some(VmVal::Int(*a ^ *b)),
        (VmVal::Byte(a), VmVal::Byte(b)) => Some(VmVal::Byte(*a ^ *b)),
        (VmVal::Byte(a), VmVal::Int(b)) if (0..=255).contains(b) => {
            Some(VmVal::Byte(*a ^ (*b as u8)))
        }
        (VmVal::Int(a), VmVal::Byte(b)) if (0..=255).contains(a) => {
            Some(VmVal::Byte((*a as u8) ^ *b))
        }
        (VmVal::Bool(a), VmVal::Bool(b)) => Some(VmVal::Bool(*a ^ *b)),
        _ => None,
    };
    if let Some(r) = fast {
        vm.locals[di] = r;
    } else {
        let lv = vm.locals[di].clone().into_value();
        let rv = vm.locals[si].clone().into_value();
        match eval_bin_xor(&lv, &rv) {
            Ok(v) => vm.locals[di] = VmVal::from_value(v),
            Err(cf) => return Err(cf.into_error_string()),
        }
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_store_local_xor_imm(vm: &mut VmState, slot: u16, imm: i64, next_pc: usize) -> Result<(), String> {
    let idx = vm.local_base + slot as usize;
    match &mut vm.locals[idx] {
        VmVal::Int(a) => *a ^= imm,
        VmVal::Byte(a) if (0..=255).contains(&imm) => *a ^= imm as u8,
        other => {
            let lv = other.clone().into_value();
            match eval_bin_xor(&lv, &Value::Int(imm as i128)) {
                Ok(v) => vm.locals[idx] = VmVal::from_value(v),
                Err(cf) => return Err(cf.into_error_string()),
            }
        }
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_store_local_shr_imm(vm: &mut VmState, slot: u32, shift: u8, next_pc: usize) -> Result<(), String> {
    let idx = vm.local_base + slot as usize;
    match &mut vm.locals[idx] {
        VmVal::Int(a) => *a >>= shift as u32,
        VmVal::Byte(a) if shift <= 8 => {
            *a = if shift >= 8 { 0 } else { *a >> shift };
        }
        other => {
            let lv = other.clone().into_value();
            match eval_bin_shr(lv, Value::Int(shift as i128)) {
                Ok(v) => vm.locals[idx] = VmVal::from_value(v),
                Err(cf) => return Err(cf.into_error_string()),
            }
        }
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_jump_if_local_bit_zero(vm: &mut VmState, slot: u16, target: u32, mask: i64, next_pc: usize) -> Result<(), String> {
    let is_zero = match &vm.locals[vm.local_base + slot as usize] {
        VmVal::Int(a) => (*a & mask) == 0,
        VmVal::Byte(a) if (0..=255).contains(&mask) => (*a & (mask as u8)) == 0,
        other => {
            let lv = other.clone().into_value();
            match eval_bin_bitand(&lv, &Value::Int(mask as i128)) {
                Ok(masked) => match values_equal_with_literal(&masked, &Value::Int(0)) {
                    Ok(b) => b,
                    Err(e) => return Err(e),
                },
                Err(cf) => return Err(cf.into_error_string()),
            }
        }
    };
    vm.pc = if is_zero { target as usize } else { next_pc };
    Ok(())
}

#[inline]
pub(super) fn exec_jump_if_local_zero(vm: &mut VmState, slot: u32, target: u32, next_pc: usize) -> Result<(), String> {
    let is_zero = match &vm.locals[vm.local_base + slot as usize] {
        VmVal::Int(a) => *a == 0,
        VmVal::Byte(a) => *a == 0,
        other => {
            let lv = other.clone().into_value();
            match values_equal_with_literal(&lv, &Value::Int(0)) {
                Ok(b) => b,
                Err(e) => return Err(e),
            }
        }
    };
    vm.pc = if is_zero { target as usize } else { next_pc };
    Ok(())
}

#[inline]
pub(super) fn exec_eq(vm: &mut VmState, literal: bool, next_pc: usize) -> Result<(), String> {
    let len = vm.stack.len();
    if len < 2 {
        return Err("VM stack underflow".to_string());
    }
    let eq = match (&vm.stack[len - 2], &vm.stack[len - 1]) {
        (VmVal::Int(a), VmVal::Int(b)) => Ok(a == b),
        (VmVal::Byte(a), VmVal::Byte(b)) => Ok(a == b),
        (VmVal::Byte(a), VmVal::Int(b)) => Ok((*a as i64) == *b),
        (VmVal::Int(a), VmVal::Byte(b)) => Ok(*a == (*b as i64)),
        (VmVal::Bool(a), VmVal::Bool(b)) => Ok(a == b),
        (VmVal::Unit, VmVal::Unit) => Ok(true),
        (lv, rv) => vm_eq_fallback(lv, rv, literal),
    };
    match eq {
        Ok(eq) => {
            vm.stack[len - 2] = VmVal::Bool(eq);
            vm.stack.truncate(len - 1);
        }
        Err(msg) => return Err(msg),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_ne(vm: &mut VmState, literal: bool, next_pc: usize) -> Result<(), String> {
    let len = vm.stack.len();
    if len < 2 {
        return Err("VM stack underflow".to_string());
    }
    let ne = match (&vm.stack[len - 2], &vm.stack[len - 1]) {
        (VmVal::Int(a), VmVal::Int(b)) => Ok(a != b),
        (VmVal::Byte(a), VmVal::Byte(b)) => Ok(a != b),
        (VmVal::Byte(a), VmVal::Int(b)) => Ok((*a as i64) != *b),
        (VmVal::Int(a), VmVal::Byte(b)) => Ok(*a != (*b as i64)),
        (VmVal::Bool(a), VmVal::Bool(b)) => Ok(a != b),
        (VmVal::Unit, VmVal::Unit) => Ok(false),
        (lv, rv) => vm_eq_fallback(lv, rv, literal).map(|eq| !eq),
    };
    match ne {
        Ok(ne) => {
            vm.stack[len - 2] = VmVal::Bool(ne);
            vm.stack.truncate(len - 1);
        }
        Err(msg) => return Err(msg),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_cmp(vm: &mut VmState, op: &super::super::types::Op, next_pc: usize) -> Result<(), String> {
    use super::super::types::Op;
    match op {
        Op::Lt => int_cmp_op_in_place!(vm, next_pc, <, BinOp::Lt),
        Op::Le => int_cmp_op_in_place!(vm, next_pc, <=, BinOp::Le),
        Op::Gt => int_cmp_op_in_place!(vm, next_pc, >, BinOp::Gt),
        Op::Ge => int_cmp_op_in_place!(vm, next_pc, >=, BinOp::Ge),
        Op::LtLit => int_cmp_op_in_place_lit!(vm, next_pc, <, BinOp::Lt),
        Op::LeLit => int_cmp_op_in_place_lit!(vm, next_pc, <=, BinOp::Le),
        Op::GtLit => int_cmp_op_in_place_lit!(vm, next_pc, >, BinOp::Gt),
        Op::GeLit => int_cmp_op_in_place_lit!(vm, next_pc, >=, BinOp::Ge),
        _ => unreachable!(),
    }
}
