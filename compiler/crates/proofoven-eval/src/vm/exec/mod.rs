mod arith;
mod call_builtin;
mod calls;
mod control;
mod field_io;
mod imm_cmp;
mod indexing;
mod stack_logic;

use super::types::{BytecodeChunk, Frame, IterState, Op, VmVal};
use crate::eval::{coerce_and_check_type, EvalSession};
use crate::value::Value;
use std::sync::Arc;

pub(super) struct VmState {
    pub(super) stack: Vec<VmVal>,
    pub(super) locals: Vec<VmVal>,
    pub(super) iters: Vec<IterState>,
    pub(super) frames: Vec<Frame>,
    pub(super) arg_buf: Vec<Value>,
    pub(super) restore_locals: Vec<(usize, usize)>,
    pub(super) cur_id: usize,
    pub(super) pc: usize,
    pub(super) local_base: usize,
    pub(super) iter_base: usize,
    pub(super) cur_lut_fill: Option<(usize, u8)>,
    pub(super) site_checked_mask: u64,
    pub(super) site_fast_mask: u64,
    pub(super) steps: usize,
    pub(super) ops_added: u64,
    pub(super) max_steps: usize,
}

impl VmState {
    #[inline(always)]
    pub(super) fn flush_budget(&mut self, session: &mut EvalSession) {
        session.op_count += self.ops_added;
        session.step_budget_used = self.steps;
        self.ops_added = 0;
    }

    #[inline(always)]
    pub(super) fn reload_budget(&mut self, session: &EvalSession) {
        self.steps = session.step_budget_used;
    }

    #[inline(always)]
    fn bail<T>(&mut self, session: &mut EvalSession, msg: String) -> Result<T, String> {
        self.flush_budget(session);
        Err(msg)
    }

    #[inline(always)]
    pub(super) fn tick_step(&mut self) -> Result<(), String> {
        self.ops_added += 1;
        self.steps += 1;
        if self.steps > self.max_steps {
            return Err(format!("step limit exceeded ({} steps)", self.max_steps));
        }
        Ok(())
    }

    #[inline(always)]
    pub(super) fn pop_stack(&mut self) -> Result<VmVal, String> {
        self.stack
            .pop()
            .ok_or_else(|| "VM stack underflow".to_string())
    }
}

pub fn exec_vm(
    session: &mut EvalSession,
    entry_fn_id: usize,
    args: &[Value],
) -> Result<Value, String> {
    // Fast-path LUT check at VM entry (accelerates top-level calls and `.map(sbox)`!)
    if args.len() == 1 && session.using_stack.is_empty() {
        let is_eligible = session
            .vm_chunks
            .get(entry_fn_id)
            .and_then(|c| c.as_ref())
            .is_some_and(|c| c.pure_byte_lut_eligible);
        if is_eligible {
            if let Ok(input_b) = args[0].as_u8() {
                if let Some(Some(lut)) = session.vm_byte_luts.get(entry_fn_id) {
                    if let Some(cached) = lut[input_b as usize] {
                        session.op_count += 1;
                        session.step_budget_used += 1;
                        if session.opts.max_steps > 0
                            && session.step_budget_used > session.opts.max_steps
                        {
                            return Err(format!(
                                "step limit exceeded ({} steps)",
                                session.opts.max_steps
                            ));
                        }
                        return Ok(Value::Byte(cached));
                    }
                }
            }
        }
    }
    let chunks: Arc<Vec<Option<Arc<BytecodeChunk>>>> = Arc::clone(&session.vm_chunks);
    exec_vm_inner(session, &chunks, entry_fn_id, args)
}

fn exec_vm_inner(
    session: &mut EvalSession,
    chunks: &[Option<Arc<BytecodeChunk>>],
    entry_fn_id: usize,
    args: &[Value],
) -> Result<Value, String> {
    let Some(entry_chunk) = chunks.get(entry_fn_id).and_then(|c| c.as_ref()) else {
        return Err("missing compiled VM chunk".to_string());
    };

    let max_steps = if session.opts.max_steps == 0 {
        usize::MAX
    } else {
        session.opts.max_steps
    };
    let mut vm = VmState {
        stack: Vec::with_capacity(64),
        locals: Vec::with_capacity(256),
        iters: Vec::with_capacity(32),
        frames: Vec::with_capacity(32),
        arg_buf: Vec::with_capacity(8),
        restore_locals: Vec::with_capacity(8),
        cur_id: entry_fn_id,
        pc: 0,
        local_base: 0,
        iter_base: 0,
        cur_lut_fill: None,
        site_checked_mask: 0,
        site_fast_mask: 0,
        steps: session.step_budget_used + 1,
        ops_added: 1,
        max_steps,
    };
    if vm.steps > vm.max_steps {
        return vm.bail(session, format!("step limit exceeded ({max_steps} steps)"));
    }

    let mut cur_chunk: &BytecodeChunk = entry_chunk.as_ref();

    // CHK-02: Strict arity checking in VM entry binding (VM-compiled fns have no defaults).
    if args.len() != cur_chunk.params {
        let msg = if args.len() < cur_chunk.params {
            format!(
                "missing required argument(s) in call to '{}': expected {}, got {}",
                cur_chunk.name,
                cur_chunk.params,
                args.len()
            )
        } else {
            format!(
                "too many positional arguments in call to '{}': expected {}, got {}",
                cur_chunk.name,
                cur_chunk.params,
                args.len()
            )
        };
        return vm.bail(session, msg);
    }
    vm.locals.resize(cur_chunk.num_locals, VmVal::Uninit);
    for (i, a) in args.iter().enumerate() {
        let mut v = VmVal::from_value_ref(a);
        if cur_chunk.param_is_byte.get(i).copied().unwrap_or(false) {
            let coerced = if cur_chunk.param_is_bits8.get(i).copied().unwrap_or(false) {
                v.as_u8_wrapping()
            } else {
                v.as_u8()
            };
            match coerced {
                Ok(b) => v = VmVal::Byte(b),
                Err(e) => return vm.bail(session, e),
            }
        } else if cur_chunk.has_non_byte_param_coercion {
            if let Some(ty) = cur_chunk.param_types.get(i).and_then(|t| t.as_ref()) {
                match coerce_and_check_type(v.into_value(), Some(ty), session) {
                    Ok(coerced) => v = VmVal::from_value(coerced),
                    Err(e) => return vm.bail(session, e),
                }
            }
        }
        vm.locals[i] = v;
    }
    if cur_chunk.pure_byte_lut_eligible && args.len() == 1 && session.using_stack.is_empty() {
        if let VmVal::Byte(in_b) = vm.locals[0] {
            vm.cur_lut_fill = Some((entry_fn_id, in_b));
        }
    }
    vm.iters
        .resize_with(cur_chunk.num_iters, || IterState::Empty);

    loop {
        let op = &cur_chunk.code[vm.pc];
        let next_pc = vm.pc + 1;
        let res: Result<(), String> = match op {
            Op::LoadInt(n) => {
                vm.stack.push(VmVal::Int(*n));
                vm.pc = next_pc;
                Ok(())
            }
            Op::LoadConst(idx) => {
                vm.stack.push(cur_chunk.consts[*idx as usize].clone());
                vm.pc = next_pc;
                Ok(())
            }
            Op::LoadLocal(slot) => stack_logic::exec_load_local(&mut vm, *slot, next_pc),
            Op::LoadLocalOrGlobal { slot, name_idx } => stack_logic::exec_load_local_or_global(
                &mut vm, session, cur_chunk, *slot, *name_idx, next_pc,
            ),
            Op::StoreLocal(slot) => stack_logic::exec_store_local(&mut vm, *slot, next_pc),
            Op::TakeLocal(slot) => stack_logic::exec_take_local(&mut vm, *slot, next_pc),
            Op::LoadGlobal(name_idx) => {
                stack_logic::exec_load_global(&mut vm, session, cur_chunk, *name_idx, next_pc)
            }
            Op::LoadGlobalOrIdentStr(name_idx) => stack_logic::exec_load_global_or_ident_str(
                &mut vm, session, cur_chunk, *name_idx, next_pc,
            ),
            Op::Pop => {
                vm.stack.pop();
                vm.pc = next_pc;
                Ok(())
            }
            Op::Dup => stack_logic::exec_dup(&mut vm, next_pc),
            Op::Add => arith::exec_add(&mut vm, next_pc),
            Op::Sub => arith::exec_sub(&mut vm, next_pc),
            Op::Mul => arith::exec_mul(&mut vm, next_pc),
            Op::Div => arith::exec_div(&mut vm, next_pc),
            Op::Mod => arith::exec_mod(&mut vm, next_pc),
            Op::Pow => arith::exec_pow(&mut vm, next_pc),
            Op::ClMul => arith::exec_clmul(&mut vm, next_pc),
            Op::BitXor => arith::exec_bit_xor(&mut vm, next_pc),
            Op::BitAnd => arith::exec_bit_and(&mut vm, next_pc),
            Op::BitOr => arith::exec_bit_or(&mut vm, next_pc),
            Op::Shl => arith::exec_shl(&mut vm, next_pc),
            Op::Shr => arith::exec_shr(&mut vm, next_pc),
            Op::RotL => arith::exec_rotl(&mut vm, next_pc),
            Op::RotR => arith::exec_rotr(&mut vm, next_pc),
            Op::BitAndImm(imm) => imm_cmp::exec_bit_and_imm(&mut vm, *imm, next_pc),
            Op::BitXorImm(imm) => imm_cmp::exec_bit_xor_imm(&mut vm, *imm, next_pc),
            Op::BitOrImm(imm) => imm_cmp::exec_bit_or_imm(&mut vm, *imm, next_pc),
            Op::ShlImm(shift) => imm_cmp::exec_shl_imm(&mut vm, *shift, next_pc),
            Op::ShrImm(shift) => imm_cmp::exec_shr_imm(&mut vm, *shift, next_pc),
            Op::AddImm(imm) => imm_cmp::exec_add_imm(&mut vm, *imm, next_pc),
            Op::SubImm(imm) => imm_cmp::exec_sub_imm(&mut vm, *imm, next_pc),
            Op::ModImm(imm) => imm_cmp::exec_mod_imm(&mut vm, *imm, next_pc),
            Op::LoadLocalBitAndImm { slot, imm } => {
                imm_cmp::exec_load_local_bit_and_imm(&mut vm, *slot, *imm, next_pc)
            }
            Op::StoreLocalXorLocal { dst, src } => {
                imm_cmp::exec_store_local_xor_local(&mut vm, *dst, *src, next_pc)
            }
            Op::StoreLocalXorImm { slot, imm } => {
                imm_cmp::exec_store_local_xor_imm(&mut vm, *slot, *imm, next_pc)
            }
            Op::StoreLocalShrImm { slot, shift } => {
                imm_cmp::exec_store_local_shr_imm(&mut vm, *slot, *shift, next_pc)
            }
            Op::JumpIfLocalBitZero { slot, target, mask } => {
                imm_cmp::exec_jump_if_local_bit_zero(&mut vm, *slot, *target, *mask, next_pc)
            }
            Op::JumpIfLocalZero { slot, target } => {
                imm_cmp::exec_jump_if_local_zero(&mut vm, *slot, *target, next_pc)
            }
            Op::Concat => stack_logic::exec_concat(&mut vm, next_pc),
            Op::Inter => stack_logic::exec_inter(&mut vm, next_pc),
            Op::Union => stack_logic::exec_union(&mut vm, next_pc),
            Op::In => stack_logic::exec_in(&mut vm, next_pc),
            Op::Implies => stack_logic::exec_implies(&mut vm, next_pc),
            Op::Iff => stack_logic::exec_iff(&mut vm, next_pc),
            Op::Indist => stack_logic::exec_indist(&mut vm, next_pc),
            Op::Tensor => stack_logic::exec_tensor(&mut vm, next_pc),
            Op::Neg => stack_logic::exec_neg(&mut vm, next_pc),
            Op::BitNot => stack_logic::exec_bit_not(&mut vm, next_pc),
            Op::Not => stack_logic::exec_not(&mut vm, next_pc),
            Op::EnsureBool => stack_logic::exec_ensure_bool(&mut vm, next_pc),
            Op::Inv => stack_logic::exec_inv(&mut vm, session, next_pc),
            Op::Eq => imm_cmp::exec_eq(&mut vm, false, next_pc),
            Op::EqLit => imm_cmp::exec_eq(&mut vm, true, next_pc),
            Op::Ne => imm_cmp::exec_ne(&mut vm, false, next_pc),
            Op::NeLit => imm_cmp::exec_ne(&mut vm, true, next_pc),
            Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::LtLit | Op::LeLit | Op::GtLit | Op::GeLit => {
                imm_cmp::exec_cmp(&mut vm, op, next_pc)
            }
            Op::Jump(target) => control::exec_jump(&mut vm, *target),
            Op::JumpIfFalse(target) => control::exec_jump_if_false(&mut vm, *target, next_pc),
            Op::JumpIfFalseKeep(target) => {
                control::exec_jump_if_false_keep(&mut vm, *target, next_pc)
            }
            Op::JumpIfTrueKeep(target) => {
                control::exec_jump_if_true_keep(&mut vm, *target, next_pc)
            }
            Op::ForRangeInit {
                iter_slot,
                inclusive,
            } => control::exec_for_range_init(&mut vm, *iter_slot, *inclusive, next_pc),
            Op::ForRangeNext {
                iter_slot,
                var_slot,
                exit_pc,
            } => control::exec_for_range_next(&mut vm, *iter_slot, *var_slot, *exit_pc, next_pc),
            Op::ForIterInit { iter_slot } => {
                control::exec_for_iter_init(&mut vm, *iter_slot, next_pc)
            }
            Op::ForIterNext {
                iter_slot,
                var_slot,
                exit_pc,
            } => control::exec_for_iter_next(&mut vm, *iter_slot, *var_slot, *exit_pc, next_pc),
            Op::MakeList(n) => control::exec_make_list(&mut vm, *n, next_pc),
            Op::MakeTuple(n) => control::exec_make_tuple(&mut vm, *n, next_pc),
            Op::MakeSet(n) => control::exec_make_set(&mut vm, *n, next_pc),
            Op::MakeMap(n) => control::exec_make_map(&mut vm, *n, next_pc),
            Op::MakeRange { inclusive } => control::exec_make_range(&mut vm, *inclusive, next_pc),
            Op::ListNewCap { slot, cap } => control::exec_list_new_cap(&mut vm, *slot, *cap, next_pc),
            Op::ListNewRangeCap {
                slot,
                iter_slot,
                check_cap,
            } => control::exec_list_new_range_cap(&mut vm, *slot, *iter_slot, *check_cap, next_pc),
            Op::ListPush { slot } => control::exec_list_push(&mut vm, *slot, next_pc),
            Op::IndexGet => indexing::exec_index_get(&mut vm, next_pc),
            Op::IndexLocalGet { slot } => indexing::exec_index_local_get(&mut vm, *slot, next_pc),
            Op::IndexLocalGet2 { slot } => indexing::exec_index_local_get2(&mut vm, *slot, next_pc),
            Op::IndexSetLocal { slot } => indexing::exec_index_set_local(&mut vm, *slot, next_pc),
            Op::IndexSet2Local { slot } => indexing::exec_index_set2_local(&mut vm, *slot, next_pc),
            Op::PlaceSetLocal { slot, plan_idx } => indexing::exec_place_set_local(
                &mut vm, session, cur_chunk, *slot, *plan_idx, next_pc,
            ),
            Op::ToByte => field_io::exec_to_byte(&mut vm, next_pc),
            Op::ToByteLossy => field_io::exec_to_byte_lossy(&mut vm, next_pc),
            Op::CoerceType(ty_idx) => {
                field_io::exec_coerce_type(&mut vm, session, cur_chunk, *ty_idx, next_pc)
            }
            Op::FieldGet(field_idx) => {
                field_io::exec_field_get(&mut vm, session, cur_chunk, *field_idx, next_pc)
            }
            Op::FieldSetLocal { slot, field_idx } => {
                field_io::exec_field_set_local(&mut vm, session, cur_chunk, *slot, *field_idx, next_pc)
            }
            Op::Slice {
                has_start,
                has_end,
                inclusive,
            } => field_io::exec_slice(&mut vm, session, *has_start, *has_end, *inclusive, next_pc),
            Op::Len => field_io::exec_len(&mut vm, next_pc),
            Op::LenLocal(slot) => field_io::exec_len_local(&mut vm, *slot, next_pc),
            Op::UnpackTuple(n) => field_io::exec_unpack_tuple(&mut vm, *n, next_pc),
            Op::Assert { msg_idx } => field_io::exec_assert(&mut vm, cur_chunk, *msg_idx, next_pc),
            Op::Print(n) => field_io::exec_print(&mut vm, session, *n, next_pc),
            Op::Log(n) => field_io::exec_log(&mut vm, session, *n, next_pc),
            Op::CallDirect {
                fn_id,
                name_idx,
                argc,
            } => match calls::exec_call_direct(
                &mut vm, session, chunks, cur_chunk, *fn_id, *name_idx, *argc, next_pc,
            ) {
                Ok(next_chunk) => {
                    cur_chunk = next_chunk;
                    Ok(())
                }
                Err(e) => Err(e),
            },
            Op::CallBuiltinDirect { site_idx, argc } => call_builtin::exec_call_builtin_direct(
                &mut vm, session, cur_chunk, *site_idx, *argc, next_pc,
            ),
            Op::CallGlobalField {
                mod_idx,
                field_idx,
                argc,
            } => calls::exec_call_global_field(
                &mut vm, session, cur_chunk, *mod_idx, *field_idx, *argc, next_pc,
            ),
            Op::StoreLocalPush { slot, site_idx } => {
                calls::exec_store_local_push(&mut vm, session, cur_chunk, *slot, *site_idx, next_pc)
            }
            Op::CallGlobal { name_idx, argc } => {
                calls::exec_call_global(&mut vm, session, cur_chunk, *name_idx, *argc, next_pc)
            }
            Op::CallMethod1 { name_idx } => {
                calls::exec_call_method1(&mut vm, session, cur_chunk, *name_idx, next_pc)
            }
            Op::CallValue { argc } => calls::exec_call_value(&mut vm, session, *argc, next_pc),
            Op::Return => match calls::exec_return(&mut vm, session, cur_chunk) {
                Ok(Some(val)) => return Ok(val),
                Ok(None) => {
                    let Some(caller_chunk) = chunks.get(vm.cur_id).and_then(|c| c.as_ref()) else {
                        return vm.bail(session, "missing caller VM chunk".to_string());
                    };
                    cur_chunk = caller_chunk.as_ref();
                    Ok(())
                }
                Err(e) => Err(e),
            },
        };
        if let Err(msg) = res {
            return vm.bail(session, msg);
        }
    }
}
