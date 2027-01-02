use super::VmState;
use crate::eval::{assign_nested_path, EvalLhsStep, EvalSession};
use crate::stdlib::{self, dist, math};
use crate::value::Value;
use crate::vm::builtin_dispatch::with_value_ref;
use crate::vm::runtime_helpers::val_from_index;
use crate::vm::types::{BytecodeChunk, VmPlaceStep, VmVal};
use std::sync::Arc;

#[inline]
pub(super) fn exec_index_get(vm: &mut VmState, next_pc: usize) -> Result<(), String> {
    let iv = vm.pop_stack()?;
    let bv = vm.pop_stack()?;
    let res = with_value_ref(&bv, |base| {
        if stdlib::is_domain(base) {
            iv.as_i128().and_then(|len_raw| {
                dist::checked_domain_len(len_raw, "ArrayDomain").map(|len| {
                    VmVal::Shared(Arc::new(stdlib::make_array_domain(
                        base.clone(),
                        len,
                    )))
                })
            })
        } else if matches!(base, Value::Map(_)) {
            with_value_ref(&iv, |ival| val_from_index(base, 0, Some(ival)))
        } else {
            iv.as_i128()
                .and_then(|idx| val_from_index(base, idx, None))
        }
    });
    match res {
        Ok(v) => vm.stack.push(v),
        Err(e) => return Err(e),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_index_local_get(vm: &mut VmState, slot: u32, next_pc: usize) -> Result<(), String> {
    let iv = vm.pop_stack()?;
    let res = match &vm.locals[vm.local_base + slot as usize] {
        VmVal::Int(n) => match iv.as_i128() {
            Ok(idx) => Ok(VmVal::from_i128(((*n as i128) >> (idx.max(0) as u32)) & 1)),
            Err(e) => Err(e),
        },
        VmVal::BigInt128(n) => match iv.as_i128() {
            Ok(idx) => Ok(VmVal::from_i128((**n >> (idx.max(0) as u32)) & 1)),
            Err(e) => Err(e),
        },
        VmVal::Shared(arc) => {
            let container = arc.as_ref();
            if stdlib::is_domain(container) {
                iv.as_i128().and_then(|len_raw| {
                    dist::checked_domain_len(len_raw, "ArrayDomain").map(|len| {
                        VmVal::Shared(Arc::new(stdlib::make_array_domain(
                            container.clone(),
                            len,
                        )))
                    })
                })
            } else if matches!(container, Value::Map(_)) {
                let ival = iv.into_value();
                val_from_index(container, 0, Some(&ival))
            } else {
                iv.as_i128()
                    .and_then(|idx| val_from_index(container, idx, None))
            }
        }
        other => Err(format!("cannot index into {}", other.type_name())),
    };
    match res {
        Ok(v) => vm.stack.push(v),
        Err(e) => return Err(e),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_index_local_get2(vm: &mut VmState, slot: u32, next_pc: usize) -> Result<(), String> {
    let iv2 = vm.pop_stack()?;
    let iv1 = vm.pop_stack()?;
    let res = match &vm.locals[vm.local_base + slot as usize] {
        VmVal::Shared(arc) => match arc.as_ref() {
            Value::Map(_) => {
                let ival1 = iv1.into_value();
                val_from_index(arc.as_ref(), 0, Some(&ival1)).and_then(|inner| {
                    let inner_v = inner.into_value();
                    if matches!(inner_v, Value::Map(_)) {
                        let ival2 = iv2.into_value();
                        val_from_index(&inner_v, 0, Some(&ival2))
                    } else {
                        iv2.as_i128()
                            .and_then(|idx2| val_from_index(&inner_v, idx2, None))
                    }
                })
            }
            Value::List(rows) | Value::Tuple(rows) => {
                let idx1 = match iv1.as_i128() {
                    Ok(n) => n,
                    Err(e) => return Err(e),
                };
                let i1 = if idx1 < 0 {
                    (rows.len() as i128 + idx1) as usize
                } else {
                    idx1 as usize
                };
                match rows.get(i1) {
                    Some(row) if matches!(row, Value::Map(_)) => {
                        let ival2 = iv2.into_value();
                        val_from_index(row, 0, Some(&ival2))
                    }
                    Some(row) => iv2
                        .as_i128()
                        .and_then(|idx2| val_from_index(row, idx2, None)),
                    None => Err(format!(
                        "index {idx1} out of bounds (len {})",
                        rows.len()
                    )),
                }
            }
            Value::Matrix {
                rows, cols, data, ..
            } => {
                let idx1 = match iv1.as_i128() {
                    Ok(n) => n,
                    Err(e) => return Err(e),
                };
                let idx2 = match iv2.as_i128() {
                    Ok(n) => n,
                    Err(e) => return Err(e),
                };
                let r = if idx1 < 0 {
                    (*rows as i128 + idx1) as usize
                } else {
                    idx1 as usize
                };
                let c = if idx2 < 0 {
                    (*cols as i128 + idx2) as usize
                } else {
                    idx2 as usize
                };
                if r >= *rows {
                    Err(format!(
                        "matrix row index {idx1} out of bounds (rows {})",
                        *rows
                    ))
                } else if c >= *cols {
                    Err(format!("index {idx2} out of bounds (len {})", *cols))
                } else {
                    Ok(VmVal::from_value_ref(&data[r * *cols + c]))
                }
            }
            other => iv1
                .as_i128()
                .and_then(|idx1| val_from_index(other, idx1, None))
                .and_then(|inner| {
                    let inner_v = inner.into_value();
                    if matches!(inner_v, Value::Map(_)) {
                        let ival2 = iv2.into_value();
                        val_from_index(&inner_v, 0, Some(&ival2))
                    } else {
                        iv2.as_i128()
                            .and_then(|idx2| val_from_index(&inner_v, idx2, None))
                    }
                }),
        },
        other => Err(format!("cannot index into {}", other.type_name())),
    };
    match res {
        Ok(v) => vm.stack.push(v),
        Err(e) => return Err(e),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_index_set_local(vm: &mut VmState, slot: u32, next_pc: usize) -> Result<(), String> {
    let iv = vm.pop_stack()?;
    let val = vm.pop_stack()?.into_value();
    let target = &mut vm.locals[vm.local_base + slot as usize];
    match target {
        VmVal::Shared(arc) => match Arc::make_mut(arc) {
            Value::Map(m) => {
                let k = match iv.into_value() {
                    Value::Str(s) => s,
                    other => other.to_display_string(),
                };
                m.insert(k, val);
            }
            Value::List(xs) => {
                let idx = match iv.as_i128() {
                    Ok(n) => n,
                    Err(e) => return Err(e),
                };
                let i = if idx < 0 {
                    (xs.len() as i128 + idx) as usize
                } else {
                    idx as usize
                };
                if i < xs.len() {
                    xs[i] = val;
                } else if i == xs.len() {
                    xs.push(val);
                } else {
                    return Err(format!(
                        "list index {idx} out of bounds (len {})",
                        xs.len()
                    ));
                }
            }
            Value::Bytes(bs) => {
                let idx = match iv.as_i128() {
                    Ok(n) => n,
                    Err(e) => return Err(e),
                };
                let i = if idx < 0 {
                    (bs.len() as i128 + idx) as usize
                } else {
                    idx as usize
                };
                let byte_v = match val.as_u8() {
                    Ok(b) => b,
                    Err(e) => return Err(e),
                };
                if i < bs.len() {
                    bs[i] = byte_v;
                } else if i == bs.len() {
                    bs.push(byte_v);
                } else {
                    return Err(format!("bytes index {idx} out of bounds"));
                }
            }
            Value::Matrix {
                field,
                rows,
                cols,
                data,
            } => {
                let idx = match iv.as_i128() {
                    Ok(n) => n,
                    Err(e) => return Err(e),
                };
                let i = if idx < 0 {
                    (*rows as i128 + idx) as usize
                } else {
                    idx as usize
                };
                if i >= *rows {
                    return Err(format!("matrix row index {idx} out of bounds"));
                }
                let new_row = match val {
                    Value::List(xs) if xs.len() == *cols => xs,
                    Value::Bytes(bs) if bs.len() == *cols => {
                        bs.into_iter().map(Value::Byte).collect()
                    }
                    other => return Err(format!(
                        "matrix row assignment expects list of length {}, got {}",
                        *cols,
                        other.type_name()
                    )),
                };
                for (c, cell) in new_row.into_iter().enumerate() {
                    let v = match field {
                        Some(fd) => {
                            math::coerce_into_field_desc(fd, &cell).unwrap_or(cell)
                        }
                        None => cell,
                    };
                    data[i * *cols + c] = v;
                }
            }
            other => {
                return Err(format!("cannot index-assign into {}", other.type_name()));
            }
        },
        other => {
            return Err(format!("cannot index-assign into {}", other.type_name()));
        }
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_index_set2_local(vm: &mut VmState, slot: u32, next_pc: usize) -> Result<(), String> {
    let iv2 = vm.pop_stack()?;
    let iv1 = vm.pop_stack()?;
    let val = vm.pop_stack()?.into_value();
    let target = &mut vm.locals[vm.local_base + slot as usize];
    match target {
        VmVal::Shared(arc) => match Arc::make_mut(arc) {
            Value::Map(m) => {
                let k1 = match iv1.into_value() {
                    Value::Str(s) => s,
                    other => other.to_display_string(),
                };
                let Some(inner) = m.get_mut(&k1) else {
                    return Err(format!("map key '{k1}' not found"));
                };
                match inner {
                    Value::Map(m2) => {
                        let k2 = match iv2.into_value() {
                            Value::Str(s) => s,
                            other => other.to_display_string(),
                        };
                        m2.insert(k2, val);
                    }
                    Value::List(xs) => {
                        let idx2 = match iv2.as_i128() {
                            Ok(n) => n,
                            Err(e) => return Err(e),
                        };
                        let i2 = if idx2 < 0 {
                            (xs.len() as i128 + idx2) as usize
                        } else {
                            idx2 as usize
                        };
                        if i2 < xs.len() {
                            xs[i2] = val;
                        } else if i2 == xs.len() {
                            xs.push(val);
                        } else {
                            return Err(format!(
                                "list index {idx2} out of bounds (len {})",
                                xs.len()
                            ));
                        }
                    }
                    other => return Err(format!(
                        "cannot index-assign into {}",
                        other.type_name()
                    )),
                }
            }
            Value::List(rows) => {
                let idx1 = match iv1.as_i128() {
                    Ok(n) => n,
                    Err(e) => return Err(e),
                };
                let i1 = if idx1 < 0 {
                    (rows.len() as i128 + idx1) as usize
                } else {
                    idx1 as usize
                };
                let Some(row) = rows.get_mut(i1) else {
                    return Err(format!(
                        "list index {idx1} out of bounds (len {})",
                        rows.len()
                    ));
                };
                match row {
                    Value::Map(m2) => {
                        let k2 = match iv2.into_value() {
                            Value::Str(s) => s,
                            other => other.to_display_string(),
                        };
                        m2.insert(k2, val);
                    }
                    Value::List(xs) => {
                        let idx2 = match iv2.as_i128() {
                            Ok(n) => n,
                            Err(e) => return Err(e),
                        };
                        let i2 = if idx2 < 0 {
                            (xs.len() as i128 + idx2) as usize
                        } else {
                            idx2 as usize
                        };
                        if i2 < xs.len() {
                            xs[i2] = val;
                        } else if i2 == xs.len() {
                            xs.push(val);
                        } else {
                            return Err(format!(
                                "list index {idx2} out of bounds (len {})",
                                xs.len()
                            ));
                        }
                    }
                    Value::Bytes(bs) => {
                        let idx2 = match iv2.as_i128() {
                            Ok(n) => n,
                            Err(e) => return Err(e),
                        };
                        let i2 = if idx2 < 0 {
                            (bs.len() as i128 + idx2) as usize
                        } else {
                            idx2 as usize
                        };
                        let byte_v = match val.as_u8() {
                            Ok(bv) => bv,
                            Err(e) => return Err(e),
                        };
                        if i2 < bs.len() {
                            bs[i2] = byte_v;
                        } else if i2 == bs.len() {
                            bs.push(byte_v);
                        } else {
                            return Err(format!("bytes index {idx2} out of bounds"));
                        }
                    }
                    other => return Err(format!(
                        "cannot index-assign into {}",
                        other.type_name()
                    )),
                }
            }
            Value::Matrix {
                field,
                rows,
                cols,
                data,
            } => {
                let idx1 = match iv1.as_i128() {
                    Ok(n) => n,
                    Err(e) => return Err(e),
                };
                let idx2 = match iv2.as_i128() {
                    Ok(n) => n,
                    Err(e) => return Err(e),
                };
                let r = if idx1 < 0 {
                    (*rows as i128 + idx1) as usize
                } else {
                    idx1 as usize
                };
                let c = if idx2 < 0 {
                    (*cols as i128 + idx2) as usize
                } else {
                    idx2 as usize
                };
                if r >= *rows || c >= *cols {
                    return Err(format!(
                        "matrix index [{idx1}][{idx2}] out of bounds ({}x{})",
                        *rows, *cols
                    ));
                }
                let cell = match field {
                    Some(fd) => math::coerce_into_field_desc(fd, &val).unwrap_or(val),
                    None => val,
                };
                data[r * *cols + c] = cell;
            }
            other => {
                return Err(format!("cannot index-assign into {}", other.type_name()))
            }
        },
        other => return Err(format!("cannot index-assign into {}", other.type_name())),
    }
    vm.pc = next_pc;
    Ok(())
}

#[inline]
pub(super) fn exec_place_set_local(
    vm: &mut VmState,
    session: &EvalSession,
    cur_chunk: &BytecodeChunk,
    slot: u32,
    plan_idx: u32,
    next_pc: usize,
) -> Result<(), String> {
    let plan = &cur_chunk.place_plans[plan_idx as usize];
    let mut steps = Vec::with_capacity(plan.len());
    for step in plan.iter().rev() {
        match step {
            VmPlaceStep::Index => {
                steps.push(EvalLhsStep::Index(vm.pop_stack()?.into_value()));
            }
            VmPlaceStep::Field(field_idx) => {
                steps.push(EvalLhsStep::Field(cur_chunk.names[*field_idx as usize].clone()));
            }
        }
    }
    steps.reverse();
    let val = vm.pop_stack()?.into_value();
    match &mut vm.locals[vm.local_base + slot as usize] {
        VmVal::Shared(arc) => {
            assign_nested_path(Arc::make_mut(arc), &steps, val, &session.structs)?;
        }
        VmVal::Uninit => return Err("undefined variable".to_string()),
        other => {
            return Err(format!("cannot assign nested place on {}", other.type_name()));
        }
    }
    vm.pc = next_pc;
    Ok(())
}
