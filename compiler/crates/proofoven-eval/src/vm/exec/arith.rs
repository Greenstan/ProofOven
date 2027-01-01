use super::VmState;
use crate::eval::{
    eval_bin_add, eval_bin_bitand, eval_bin_bitor, eval_bin_clmul, eval_bin_div, eval_bin_mod,
    eval_bin_mul, eval_bin_pow, eval_bin_rotl, eval_bin_rotr, eval_bin_shl, eval_bin_shr,
    eval_bin_sub, eval_bin_xor,
};
use crate::vm::runtime_helpers::{call_bin_fallback, call_bin_val_fallback};
use crate::vm::types::VmVal;

#[inline]
pub(super) fn exec_add(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let len = vm.stack.len();
    if len < 2 {
        return Err("VM stack underflow".to_string());
    }
    let fast = match (&vm.stack[len - 2], &vm.stack[len - 1]) {
        (VmVal::Int(a), VmVal::Int(b)) => Some(match a.checked_add(*b) {
            Some(r) => VmVal::Int(r),
            None => VmVal::from_i128(*a as i128 + *b as i128),
        }),
        (VmVal::Byte(a), VmVal::Byte(b)) => Some(VmVal::Int(*a as i64 + *b as i64)),
        (VmVal::Byte(a), VmVal::Int(b)) => Some(match (*a as i64).checked_add(*b) {
            Some(r) => VmVal::Int(r),
            None => VmVal::from_i128(*a as i128 + *b as i128),
        }),
        (VmVal::Int(a), VmVal::Byte(b)) => Some(match a.checked_add(*b as i64) {
            Some(r) => VmVal::Int(r),
            None => VmVal::from_i128(*a as i128 + *b as i128),
        }),
        _ => None,
    };
    if let Some(r) = fast {
        vm.stack[len - 2] = r;
        vm.stack.truncate(len - 1);
    } else {
        let rv = vm.stack.pop().unwrap();
        let lv = vm.stack.pop().unwrap();
        call_bin_fallback(&mut vm.stack, lv, rv, eval_bin_add)?;
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_sub(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let len = vm.stack.len();
    if len < 2 {
        return Err("VM stack underflow".to_string());
    }
    let fast = match (&vm.stack[len - 2], &vm.stack[len - 1]) {
        (VmVal::Int(a), VmVal::Int(b)) => Some(match a.checked_sub(*b) {
            Some(r) => VmVal::Int(r),
            None => VmVal::from_i128(*a as i128 - *b as i128),
        }),
        (VmVal::Byte(a), VmVal::Byte(b)) => Some(VmVal::Int(*a as i64 - *b as i64)),
        (VmVal::Byte(a), VmVal::Int(b)) => Some(match (*a as i64).checked_sub(*b) {
            Some(r) => VmVal::Int(r),
            None => VmVal::from_i128(*a as i128 - *b as i128),
        }),
        (VmVal::Int(a), VmVal::Byte(b)) => Some(match a.checked_sub(*b as i64) {
            Some(r) => VmVal::Int(r),
            None => VmVal::from_i128(*a as i128 - *b as i128),
        }),
        _ => None,
    };
    if let Some(r) = fast {
        vm.stack[len - 2] = r;
        vm.stack.truncate(len - 1);
    } else {
        let rv = vm.stack.pop().unwrap();
        let lv = vm.stack.pop().unwrap();
        call_bin_fallback(&mut vm.stack, lv, rv, eval_bin_sub)?;
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_mul(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let len = vm.stack.len();
    if len < 2 {
        return Err("VM stack underflow".to_string());
    }
    let fast = match (&vm.stack[len - 2], &vm.stack[len - 1]) {
        (VmVal::Int(a), VmVal::Int(b)) => Some(match a.checked_mul(*b) {
            Some(r) => VmVal::Int(r),
            None => VmVal::from_i128(*a as i128 * *b as i128),
        }),
        (VmVal::Byte(a), VmVal::Byte(b)) => Some(VmVal::Int(*a as i64 * *b as i64)),
        (VmVal::Byte(a), VmVal::Int(b)) => Some(match (*a as i64).checked_mul(*b) {
            Some(r) => VmVal::Int(r),
            None => VmVal::from_i128(*a as i128 * *b as i128),
        }),
        (VmVal::Int(a), VmVal::Byte(b)) => Some(match a.checked_mul(*b as i64) {
            Some(r) => VmVal::Int(r),
            None => VmVal::from_i128(*a as i128 * *b as i128),
        }),
        _ => None,
    };
    if let Some(r) = fast {
        vm.stack[len - 2] = r;
        vm.stack.truncate(len - 1);
    } else {
        let rv = vm.stack.pop().unwrap();
        let lv = vm.stack.pop().unwrap();
        call_bin_fallback(&mut vm.stack, lv, rv, eval_bin_mul)?;
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_div(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let len = vm.stack.len();
    if len < 2 {
        return Err("VM stack underflow".to_string());
    }
    let fast = match (&vm.stack[len - 2], &vm.stack[len - 1]) {
        (VmVal::Int(a), VmVal::Int(b)) if *b != 0 => {
            match (a.checked_div(*b), a.checked_rem(*b)) {
                (Some(mut q), Some(r)) => {
                    if r != 0 && ((r < 0) != (*b < 0)) {
                        q -= 1;
                    }
                    Some(VmVal::Int(q))
                }
                _ => None,
            }
        }
        _ => None,
    };
    if let Some(r) = fast {
        vm.stack[len - 2] = r;
        vm.stack.truncate(len - 1);
    } else {
        let rv = vm.stack.pop().unwrap();
        let lv = vm.stack.pop().unwrap();
        call_bin_fallback(&mut vm.stack, lv, rv, eval_bin_div)?;
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_mod(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let len = vm.stack.len();
    if len < 2 {
        return Err("VM stack underflow".to_string());
    }
    let fast = match (&vm.stack[len - 2], &vm.stack[len - 1]) {
        (VmVal::Int(a), VmVal::Int(b))
            if *b != 0 && *b != i64::MIN && !(*a == i64::MIN && *b == -1) =>
        {
            let mut r = a % *b;
            if r != 0 && ((r < 0) != (*b < 0)) {
                r += *b;
            }
            Some(VmVal::Int(r))
        }
        (VmVal::Byte(a), VmVal::Int(b)) if *b > 0 => {
            Some(VmVal::Int((*a as i64).rem_euclid(*b)))
        }
        _ => None,
    };
    if let Some(r) = fast {
        vm.stack[len - 2] = r;
        vm.stack.truncate(len - 1);
    } else {
        let rv = vm.stack.pop().unwrap();
        let lv = vm.stack.pop().unwrap();
        call_bin_fallback(&mut vm.stack, lv, rv, eval_bin_mod)?;
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_pow(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let rv = vm.pop_stack()?;
    let lv = vm.pop_stack()?;
    call_bin_fallback(&mut vm.stack, lv, rv, eval_bin_pow)?;
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_clmul(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let rv = vm.pop_stack()?;
    let lv = vm.pop_stack()?;
    call_bin_fallback(&mut vm.stack, lv, rv, eval_bin_clmul)?;
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_bit_xor(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let len = vm.stack.len();
    if len < 2 {
        return Err("VM stack underflow".to_string());
    }
    let fast = match (&vm.stack[len - 2], &vm.stack[len - 1]) {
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
        vm.stack[len - 2] = r;
        vm.stack.truncate(len - 1);
    } else {
        let rv = vm.stack.pop().unwrap();
        let lv = vm.stack.pop().unwrap();
        call_bin_fallback(&mut vm.stack, lv, rv, eval_bin_xor)?;
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_bit_and(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let len = vm.stack.len();
    if len < 2 {
        return Err("VM stack underflow".to_string());
    }
    let fast = match (&vm.stack[len - 2], &vm.stack[len - 1]) {
        (VmVal::Int(a), VmVal::Int(b)) => Some(VmVal::Int(*a & *b)),
        (VmVal::Byte(a), VmVal::Byte(b)) => Some(VmVal::Byte(*a & *b)),
        (VmVal::Byte(a), VmVal::Int(b)) if (0..=255).contains(b) => {
            Some(VmVal::Byte(*a & (*b as u8)))
        }
        (VmVal::Int(a), VmVal::Byte(b)) if (0..=255).contains(a) => {
            Some(VmVal::Byte((*a as u8) & *b))
        }
        _ => None,
    };
    if let Some(r) = fast {
        vm.stack[len - 2] = r;
        vm.stack.truncate(len - 1);
    } else {
        let rv = vm.stack.pop().unwrap();
        let lv = vm.stack.pop().unwrap();
        call_bin_fallback(&mut vm.stack, lv, rv, eval_bin_bitand)?;
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_bit_or(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let len = vm.stack.len();
    if len < 2 {
        return Err("VM stack underflow".to_string());
    }
    let fast = match (&vm.stack[len - 2], &vm.stack[len - 1]) {
        (VmVal::Int(a), VmVal::Int(b)) => Some(VmVal::Int(*a | *b)),
        (VmVal::Byte(a), VmVal::Byte(b)) => Some(VmVal::Byte(*a | *b)),
        (VmVal::Byte(a), VmVal::Int(b)) if (0..=255).contains(b) => {
            Some(VmVal::Byte(*a | (*b as u8)))
        }
        (VmVal::Int(a), VmVal::Byte(b)) if (0..=255).contains(a) => {
            Some(VmVal::Byte((*a as u8) | *b))
        }
        _ => None,
    };
    if let Some(r) = fast {
        vm.stack[len - 2] = r;
        vm.stack.truncate(len - 1);
    } else {
        let rv = vm.stack.pop().unwrap();
        let lv = vm.stack.pop().unwrap();
        call_bin_fallback(&mut vm.stack, lv, rv, eval_bin_bitor)?;
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_shl(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let len = vm.stack.len();
    if len < 2 {
        return Err("VM stack underflow".to_string());
    }
    let fast = match (&vm.stack[len - 2], &vm.stack[len - 1]) {
        (VmVal::Int(a), VmVal::Int(b)) if *b >= 0 && *b < 64 => {
            let s = *b as u32;
            let shifted = a.wrapping_shl(s);
            if (shifted >> s) == *a {
                Some(VmVal::Int(shifted))
            } else {
                Some(VmVal::from_i128((*a as i128) << s))
            }
        }
        (VmVal::Byte(a), VmVal::Int(b)) if (0..=8).contains(b) => {
            Some(VmVal::Byte(if *b >= 8 { 0 } else { *a << (*b as u32) }))
        }
        (VmVal::Byte(a), VmVal::Byte(b)) if *b <= 8 => {
            Some(VmVal::Byte(if *b >= 8 { 0 } else { *a << *b }))
        }
        _ => None,
    };
    if let Some(r) = fast {
        vm.stack[len - 2] = r;
        vm.stack.truncate(len - 1);
    } else {
        let rv = vm.stack.pop().unwrap();
        let lv = vm.stack.pop().unwrap();
        if let Err(msg) = call_bin_val_fallback(&mut vm.stack, lv, rv, eval_bin_shl) {
            return Err(msg);
        }
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_shr(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let len = vm.stack.len();
    if len < 2 {
        return Err("VM stack underflow".to_string());
    }
    let fast = match (&vm.stack[len - 2], &vm.stack[len - 1]) {
        (VmVal::Int(a), VmVal::Int(b)) if (0..64).contains(b) => {
            Some(VmVal::Int(*a >> (*b as u32)))
        }
        (VmVal::Byte(a), VmVal::Int(b)) if (0..=8).contains(b) => {
            Some(VmVal::Byte(if *b >= 8 { 0 } else { *a >> (*b as u32) }))
        }
        (VmVal::Byte(a), VmVal::Byte(b)) if *b <= 8 => {
            Some(VmVal::Byte(if *b >= 8 { 0 } else { *a >> *b }))
        }
        _ => None,
    };
    if let Some(r) = fast {
        vm.stack[len - 2] = r;
        vm.stack.truncate(len - 1);
    } else {
        let rv = vm.stack.pop().unwrap();
        let lv = vm.stack.pop().unwrap();
        if let Err(msg) = call_bin_val_fallback(&mut vm.stack, lv, rv, eval_bin_shr) {
            return Err(msg);
        }
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_rotl(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let rv = vm.pop_stack()?;
    let lv = vm.pop_stack()?;
    if let (VmVal::Byte(a), VmVal::Int(b)) = (&lv, &rv)
        && (0..=8).contains(b)
    {
        vm.stack.push(VmVal::Byte(a.rotate_left((*b % 8) as u32)));
    } else if let (VmVal::Int(a), VmVal::Int(b)) = (&lv, &rv)
        && (0..=128).contains(b)
    {
        vm.stack.push(VmVal::from_i128(
            ((*a as u128).rotate_left((*b % 128) as u32)) as i128,
        ));
    } else if let Err(msg) = call_bin_val_fallback(&mut vm.stack, lv, rv, eval_bin_rotl) {
        return Err(msg);
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_rotr(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let rv = vm.pop_stack()?;
    let lv = vm.pop_stack()?;
    if let (VmVal::Byte(a), VmVal::Int(b)) = (&lv, &rv)
        && (0..=8).contains(b)
    {
        vm.stack.push(VmVal::Byte(a.rotate_right((*b % 8) as u32)));
    } else if let (VmVal::Int(a), VmVal::Int(b)) = (&lv, &rv)
        && (0..=128).contains(b)
    {
        vm.stack.push(VmVal::from_i128(
            ((*a as u128).rotate_right((*b % 128) as u32)) as i128,
        ));
    } else if let Err(msg) = call_bin_val_fallback(&mut vm.stack, lv, rv, eval_bin_rotr) {
        return Err(msg);
    }
    vm.pc = next_pc;
    Ok(())
}
