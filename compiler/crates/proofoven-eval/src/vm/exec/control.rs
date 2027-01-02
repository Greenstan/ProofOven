use super::VmState;
use crate::stdlib::{dist, set_dedup};
use crate::value::Value;
use crate::vm::types::{IterState, VmVal, NO_SLOT};
use std::collections::BTreeMap;
use std::sync::Arc;

#[inline]
pub(super) fn exec_jump(vm: &mut VmState, target: u32) -> Result<(), String> {
    let t = target as usize;
    if t <= vm.pc {
        vm.tick_step()?;
    }
    vm.pc = t;
    Ok(())
}

#[inline]
pub(super) fn exec_jump_if_false(vm: &mut VmState, target: u32, next_pc: usize) -> Result<(), String> {
    let cond = vm.pop_stack()?;
    let ok = match cond.as_bool() {
        Ok(b) => b,
        Err(e) => return Err(e),
    };
    vm.pc = if !ok { target as usize } else { next_pc };
    Ok(())
}

#[inline]
pub(super) fn exec_jump_if_false_keep(vm: &mut VmState, target: u32, next_pc: usize) -> Result<(), String> {
    let cond = vm.pop_stack()?;
    let ok = match cond.as_bool() {
        Ok(b) => b,
        Err(e) => return Err(e),
    };
    if !ok {
        vm.stack.push(VmVal::Bool(false));
        vm.pc = target as usize;
    } else {
        vm.pc = next_pc;
    }
    Ok(())
}

#[inline]
pub(super) fn exec_jump_if_true_keep(vm: &mut VmState, target: u32, next_pc: usize) -> Result<(), String> {
    let cond = vm.pop_stack()?;
    let ok = match cond.as_bool() {
        Ok(b) => b,
        Err(e) => return Err(e),
    };
    if ok {
        vm.stack.push(VmVal::Bool(true));
        vm.pc = target as usize;
    } else {
        vm.pc = next_pc;
    }
    Ok(())
}

#[inline]
pub(super) fn exec_for_range_init(vm: &mut VmState, iter_slot: u16, inclusive: bool, next_pc: usize) -> Result<(), String> {
    let end = vm.pop_stack()?;
    let start = vm.pop_stack()?;
    let s = match start.as_i128() {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    let e = match end.as_i128() {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    vm.iters[vm.iter_base + iter_slot as usize] =
        if let (Ok(s64), Ok(e64)) = (i64::try_from(s), i64::try_from(e)) {
            if !inclusive || e64 < i64::MAX {
                let excl_end = if inclusive { e64 + 1 } else { e64 };
                IterState::RangeI64 {
                    cur: s64,
                    end: excl_end,
                }
            } else {
                IterState::RangeI128 {
                    cur: s,
                    end: e,
                    inclusive: true,
                    exhausted: false,
                }
            }
        } else {
            IterState::RangeI128 {
                cur: s,
                end: e,
                inclusive: inclusive,
                exhausted: false,
            }
        };
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_for_range_next(vm: &mut VmState, iter_slot: u16, var_slot: u32, exit_pc: u32, next_pc: usize) -> Result<(), String> {
    let go = match &mut vm.iters[vm.iter_base + iter_slot as usize] {
        IterState::RangeI64 { cur, end } => {
            if *cur < *end {
                let val = *cur;
                *cur += 1;
                if var_slot != NO_SLOT {
                    vm.locals[vm.local_base + var_slot as usize] = VmVal::Int(val);
                }
                true
            } else {
                false
            }
        }
        IterState::RangeI128 {
            cur,
            end,
            inclusive,
            exhausted,
        } => {
            let ok = !*exhausted
                && if *inclusive { *cur <= *end } else { *cur < *end };
            if ok {
                let val = *cur;
                if let Some(next_c) = cur.checked_add(1) {
                    *cur = next_c;
                } else {
                    *exhausted = true;
                }
                if var_slot != NO_SLOT {
                    vm.locals[vm.local_base + var_slot as usize] = VmVal::from_i128(val);
                }
                true
            } else {
                false
            }
        }
        _ => return Err("invalid range iterator state".to_string()),
    };
    if go {
        vm.tick_step()?;
        vm.pc = next_pc;
    } else {
        vm.pc = exit_pc as usize;
    }
    Ok(())
}

#[inline]
pub(super) fn exec_for_iter_init(vm: &mut VmState, iter_slot: u16, next_pc: usize) -> Result<(), String> {
    let raw = vm.pop_stack()?;
    // Zero-clone Arc iteration for List / Tuple / Set / Bytes!
    let state = match raw {
        VmVal::Shared(arc)
            if matches!(
                arc.as_ref(),
                Value::List(_)
                    | Value::Tuple(_)
                    | Value::Set(_)
                    | Value::Bytes(_)
            ) =>
        {
            IterState::ItemsArc { arc, idx: 0 }
        }
        other => {
            let val = other.into_value();
            if let Value::Range {
                start,
                end,
                inclusive,
                step,
            } = val
            {
                if step == 0 {
                    IterState::RangeValue {
                        cur: start,
                        start,
                        end,
                        inclusive,
                        step: 0,
                        done: true,
                    }
                } else if step < 0 {
                    let nonempty = if inclusive { start <= end } else { start < end };
                    let init = if !nonempty {
                        start
                    } else if inclusive {
                        end
                    } else {
                        match end.checked_sub(1) {
                            Some(v) => v,
                            None => start,
                        }
                    };
                    IterState::RangeValue {
                        cur: init,
                        start,
                        end,
                        inclusive,
                        step,
                        done: !nonempty || (!inclusive && end == i128::MIN),
                    }
                } else {
                    let nonempty = if inclusive { start <= end } else { start < end };
                    IterState::RangeValue {
                        cur: start,
                        start,
                        end,
                        inclusive,
                        step,
                        done: !nonempty,
                    }
                }
            } else if dist::is_range_value(&val) {
                let (start, end, inclusive, reversed) =
                    match dist::range_bounds(&val) {
                        Ok(b) => b,
                        Err(e) => return Err(e),
                    };
                let step = if reversed { -1 } else { 1 };
                let nonempty = if inclusive { start <= end } else { start < end };
                let init = if !reversed || !nonempty {
                    start
                } else if inclusive {
                    end
                } else {
                    end - 1
                };
                IterState::RangeValue {
                    cur: init,
                    start,
                    end,
                    inclusive,
                    step,
                    done: !nonempty,
                }
            } else {
            let items = match val {
                Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => xs,
                Value::Bytes(bs) => bs.into_iter().map(Value::Byte).collect(),
                Value::Matrix {
                    rows, cols, data, ..
                } => {
                    let mut out = Vec::with_capacity(rows);
                    for r in 0..rows {
                        out.push(Value::List(
                            data[r * cols..(r + 1) * cols].to_vec(),
                        ));
                    }
                    out
                }
                Value::Str(s) => {
                    s.chars().map(|c| Value::Str(c.to_string())).collect()
                }
                other => return Err(format!(
                    "value of type {} is not iterable",
                    other.type_name()
                )),
            };
            IterState::Items { items, idx: 0 }
            }
        }
    };
    vm.iters[vm.iter_base + iter_slot as usize] = state;
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_for_iter_next(vm: &mut VmState, iter_slot: u16, var_slot: u32, exit_pc: u32, next_pc: usize) -> Result<(), String> {
    let next_val = match &mut vm.iters[vm.iter_base + iter_slot as usize] {
        IterState::ItemsArc { arc, idx } => match arc.as_ref() {
            Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => {
                if *idx < xs.len() {
                    let v = VmVal::from_value_ref(&xs[*idx]);
                    *idx += 1;
                    Some(v)
                } else {
                    None
                }
            }
            Value::Bytes(bs) => {
                if *idx < bs.len() {
                    let v = VmVal::Byte(bs[*idx]);
                    *idx += 1;
                    Some(v)
                } else {
                    None
                }
            }
            _ => None,
        },
        IterState::Items { items, idx } => {
            if *idx < items.len() {
                let v = VmVal::from_value_ref(&items[*idx]);
                *idx += 1;
                Some(v)
            } else {
                None
            }
        }
        IterState::RangeValue {
            cur,
            start,
            end,
            inclusive,
            step,
            done,
        } => {
            if *done || *step == 0 {
                None
            } else if *step > 0 {
                let ok = if *inclusive { *cur <= *end } else { *cur < *end };
                if !ok {
                    *done = true;
                    None
                } else {
                    let val = *cur;
                    match cur.checked_add(*step) {
                        Some(next) => *cur = next,
                        None => *done = true,
                    }
                    Some(VmVal::from_i128(val))
                }
            } else if *cur < *start {
                *done = true;
                None
            } else {
                let val = *cur;
                match cur.checked_add(*step) {
                    Some(next) => *cur = next,
                    None => *done = true,
                }
                Some(VmVal::from_i128(val))
            }
        }
        _ => return Err("invalid iterable iterator state".to_string()),
    };
    if let Some(v) = next_val {
        vm.tick_step()?;
        if var_slot != NO_SLOT {
            vm.locals[vm.local_base + var_slot as usize] = v;
        }
        vm.pc = next_pc;
    } else {
        vm.pc = exit_pc as usize;
    }
    Ok(())
}

#[inline]
pub(super) fn exec_make_list(vm: &mut VmState, n: u32, next_pc: usize) -> Result<(), String> {
    let start = vm.stack.len().saturating_sub(n as usize);
    let out: Vec<Value> = vm.stack.drain(start..).map(VmVal::into_value).collect();
    vm.stack.push(VmVal::Shared(Arc::new(Value::List(out))));
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_make_tuple(vm: &mut VmState, n: u32, next_pc: usize) -> Result<(), String> {
    let start = vm.stack.len().saturating_sub(n as usize);
    let out: Vec<Value> = vm.stack.drain(start..).map(VmVal::into_value).collect();
    vm.stack.push(VmVal::Shared(Arc::new(Value::Tuple(out))));
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_make_set(vm: &mut VmState, n: u32, next_pc: usize) -> Result<(), String> {
    let start = vm.stack.len().saturating_sub(n as usize);
    let out: Vec<Value> = vm.stack.drain(start..).map(VmVal::into_value).collect();
    vm.stack.push(VmVal::Shared(Arc::new(Value::Set(set_dedup(out)))));
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_make_map(vm: &mut VmState, n: u32, next_pc: usize) -> Result<(), String> {
    let start = vm.stack.len().saturating_sub((n as usize) * 2);
    let mut m = BTreeMap::new();
    {
        let mut drained = vm.stack.drain(start..);
        while let (Some(k), Some(v)) = (drained.next(), drained.next()) {
            let kv = match k.into_value() {
                Value::Str(s) => s,
                other => other.to_display_string(),
            };
            m.insert(kv, v.into_value());
        }
    }
    vm.stack.push(VmVal::Shared(Arc::new(Value::Map(m))));
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_make_range(vm: &mut VmState, inclusive: bool, next_pc: usize) -> Result<(), String> {
    let end = vm.pop_stack()?;
    let start = vm.pop_stack()?;
    let s = match start.as_i128() {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    let e = match end.as_i128() {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    let range_val = Value::new_range(s, e, inclusive, 1)?;
    vm.stack.push(VmVal::Shared(Arc::new(range_val)));
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_list_new_cap(vm: &mut VmState, slot: u32, cap: u32, next_pc: usize) -> Result<(), String> {
    vm.locals[vm.local_base + slot as usize] =
        VmVal::Shared(Arc::new(Value::List(Vec::with_capacity(cap as usize))));
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_list_new_range_cap(vm: &mut VmState, slot: u32, iter_slot: u16, check_cap: bool, next_pc: usize) -> Result<(), String> {
    let count = match &vm.iters[vm.iter_base + iter_slot as usize] {
        IterState::RangeI64 { cur, end } => {
            dist::range_len(*cur as i128, *end as i128, false)
        }
        IterState::RangeI128 {
            cur,
            end,
            inclusive,
            ..
        } => dist::range_len(*cur, *end, *inclusive),
        IterState::RangeValue {
            cur,
            start,
            end,
            inclusive,
            step,
            done,
        } => {
            if *done || *step == 0 {
                0
            } else if *step < 0 {
                Value::range_len(*start, *cur, true, *step)
            } else {
                Value::range_len(*cur, *end, *inclusive, *step)
            }
        }
        _ => 0,
    };
    if check_cap && count > dist::MAX_RANGE_MATERIALIZE as u128 {
        return Err(format!(
            "range length {count} exceeds materialization limit ({})",
            dist::MAX_RANGE_MATERIALIZE
        ));
    }
    let cap = count.min(dist::MAX_RANGE_MATERIALIZE as u128) as usize;
    vm.locals[vm.local_base + slot as usize] =
        VmVal::Shared(Arc::new(Value::List(Vec::with_capacity(cap))));
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_list_push(vm: &mut VmState, slot: u32, next_pc: usize) -> Result<(), String> {
    let val = vm.pop_stack()?.into_value();
    match &mut vm.locals[vm.local_base + slot as usize] {
        VmVal::Shared(arc) => match Arc::make_mut(arc) {
            Value::List(xs) => {
                if xs.len() >= dist::MAX_RANGE_MATERIALIZE {
                    return Err(format!(
                        "range/list materialization exceeded limit ({})",
                        dist::MAX_RANGE_MATERIALIZE
                    ));
                }
                xs.push(val);
            }
            _ => return Err("ListPush target is not a List".to_string()),
        },
        _ => return Err("ListPush target is not a List".to_string()),
    }
    vm.pc = next_pc;
    Ok(())
}
