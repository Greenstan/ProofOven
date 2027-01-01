use super::Compiler;
use crate::eval::{
    extract_nested_lhs_path, is_bits8_type_with_aliases, is_scalar_byte_type_with_aliases,
    type_needs_non_byte_coercion, LhsStep,
};
use crate::value::Value;
use crate::vm::builtin_dispatch::{extract_i64_imm, resolve_stdlib_callable};
use crate::vm::types::{BuiltinCallSite, BuiltinDispatch, LoopCtx, Op, NO_MSG, NO_SLOT};
use proofoven_syntax::{BinOp, Expr, Pattern, Stmt};

impl<'a> Compiler<'a> {
    pub(super) fn compile_stmt(&mut self, stmt: &Stmt, need_val: bool) -> Option<()> {
        match stmt {
            Stmt::Assign { pattern, ty, value } => {
                if let Some((root_name, steps)) = extract_nested_lhs_path(pattern, value) {
                    if steps.len() == 2 {
                        if let (LhsStep::Index(idx1), LhsStep::Index(idx2)) =
                            (&steps[0], &steps[1])
                        {
                            let slot = self.lookup_local(&root_name)?;
                            self.compile_expr(value)?;
                            if is_scalar_byte_type_with_aliases(ty.as_ref(), self.type_aliases) {
                                if is_bits8_type_with_aliases(ty.as_ref(), self.type_aliases) {
                                    self.emit(Op::ToByteLossy);
                                } else {
                                    self.emit(Op::ToByte);
                                }
                            } else if type_needs_non_byte_coercion(ty.as_ref(), self.type_aliases) {
                                if let Some(t) = ty.clone() {
                                    let ty_idx = self.intern_type_expr(t)?;
                                    self.emit(Op::CoerceType(ty_idx));
                                }
                            }
                            if need_val {
                                self.emit(Op::Dup);
                            }
                            self.compile_expr(idx1)?;
                            self.compile_expr(idx2)?;
                            self.emit(Op::IndexSet2Local { slot });
                            return Some(());
                        }
                    }
                    // Deeper or mixed nested paths fall back cleanly to AST evaluator
                    return None;
                }

                // Hot peephole fusion for `dst = dst xor src`, `dst = dst xor imm`, `dst = dst >> shift`
                if !need_val
                    && !is_scalar_byte_type_with_aliases(ty.as_ref(), self.type_aliases)
                    && !type_needs_non_byte_coercion(ty.as_ref(), self.type_aliases)
                {
                    if let Pattern::Ident(dst_name) = pattern {
                        if let Some(dst_slot) = self.lookup_always_init_local(dst_name) {
                            if let Expr::Binary { op, lhs, rhs } = &value.node {
                                match op {
                                    BinOp::Xor => {
                                        if let (Expr::Ident(ln), Expr::Ident(rn)) =
                                            (&lhs.node, &rhs.node)
                                        {
                                            if ln == dst_name {
                                                if let Some(src_slot) =
                                                    self.lookup_always_init_local(rn)
                                                {
                                                    self.emit(Op::StoreLocalXorLocal {
                                                        dst: dst_slot,
                                                        src: src_slot,
                                                    });
                                                    return Some(());
                                                }
                                            } else if rn == dst_name {
                                                if let Some(src_slot) =
                                                    self.lookup_always_init_local(ln)
                                                {
                                                    self.emit(Op::StoreLocalXorLocal {
                                                        dst: dst_slot,
                                                        src: src_slot,
                                                    });
                                                    return Some(());
                                                }
                                            }
                                        }
                                        if let Expr::Ident(ln) = &lhs.node {
                                            if ln == dst_name {
                                                if let (Ok(slot16), Some(imm)) = (
                                                    u16::try_from(dst_slot),
                                                    extract_i64_imm(&rhs.node),
                                                ) {
                                                    self.emit(Op::StoreLocalXorImm {
                                                        slot: slot16,
                                                        imm,
                                                    });
                                                    return Some(());
                                                }
                                            }
                                        }
                                    }
                                    BinOp::Shr => {
                                        if let Expr::Ident(ln) = &lhs.node {
                                            if ln == dst_name {
                                                if let Some(imm) = extract_i64_imm(&rhs.node) {
                                                    if (0..=63).contains(&imm) {
                                                        self.emit(Op::StoreLocalShrImm {
                                                            slot: dst_slot,
                                                            shift: imm as u8,
                                                        });
                                                        return Some(());
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            // Hot peephole fusion for `dst = push(dst, elem)` / `dst = append(dst, elem)` (O(1) CoW push!)
                            if let Expr::Call {
                                callee,
                                using,
                                args,
                            } = &value.node
                            {
                                if using.is_empty()
                                    && args.len() == 2
                                    && args[0].name.is_none()
                                    && args[1].name.is_none()
                                {
                                    if let Expr::Ident(fn_name) = &callee.node {
                                        if (fn_name == "push" || fn_name == "append")
                                            && self.lookup_local(fn_name).is_none()
                                            && !self.fn_ids.contains_key(fn_name)
                                        {
                                            if let Expr::Ident(arg0_name) = &args[0].value.node {
                                                if arg0_name == dst_name {
                                                    if let Some(builtin) =
                                                        resolve_stdlib_callable(fn_name, &[])
                                                    {
                                                        self.compile_expr(&args[1].value)?;
                                                        let site_idx = self.intern_builtin_site(
                                                            BuiltinCallSite {
                                                                root: fn_name.clone(),
                                                                fields: Vec::new(),
                                                                builtin,
                                                                dispatch: BuiltinDispatch::Push2,
                                                                arg_slots: Vec::new(),
                                                                stack_argc: 1,
                                                            },
                                                        )?;
                                                        self.emit(Op::StoreLocalPush {
                                                            slot: dst_slot,
                                                            site_idx,
                                                        });
                                                        return Some(());
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                self.compile_expr(value)?;
                if is_scalar_byte_type_with_aliases(ty.as_ref(), self.type_aliases) {
                    if is_bits8_type_with_aliases(ty.as_ref(), self.type_aliases) {
                        self.emit(Op::ToByteLossy);
                    } else {
                        self.emit(Op::ToByte);
                    }
                } else if type_needs_non_byte_coercion(ty.as_ref(), self.type_aliases) {
                    if let Some(t) = ty.clone() {
                        let ty_idx = self.intern_type_expr(t)?;
                        self.emit(Op::CoerceType(ty_idx));
                    }
                }
                if need_val {
                    self.emit(Op::Dup);
                }
                self.compile_assign_pattern(pattern, false)?;
                Some(())
            }
            Stmt::Expr(e) => {
                self.compile_expr(e)?;
                if !need_val {
                    self.emit(Op::Pop);
                }
                Some(())
            }
            Stmt::Return(expr) => {
                match expr {
                    Some(e) => self.compile_expr(e)?,
                    None => {
                        let c = self.intern_const(Value::Unit)?;
                        self.emit(Op::LoadConst(c));
                    }
                }
                self.emit(Op::Return);
                Some(())
            }
            Stmt::Assert { cond, msg } => {
                self.compile_expr(cond)?;
                let msg_idx = match msg {
                    Some(m) => self.intern_name(m)?,
                    None => NO_MSG,
                };
                self.emit(Op::Assert { msg_idx });
                if need_val {
                    let c = self.intern_const(Value::Unit)?;
                    self.emit(Op::LoadConst(c));
                }
                Some(())
            }
            Stmt::Print(exprs) => {
                for e in exprs {
                    self.compile_expr(e)?;
                }
                let n = u32::try_from(exprs.len()).ok()?;
                self.emit(Op::Print(n));
                if need_val {
                    let c = self.intern_const(Value::Unit)?;
                    self.emit(Op::LoadConst(c));
                }
                Some(())
            }
            Stmt::Log(exprs) => {
                for e in exprs {
                    self.compile_expr(e)?;
                }
                let n = u32::try_from(exprs.len()).ok()?;
                self.emit(Op::Log(n));
                if need_val {
                    let c = self.intern_const(Value::Unit)?;
                    self.emit(Op::LoadConst(c));
                }
                Some(())
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let jf = self.compile_jump_if_false(cond)?;
                let saved_init = self.local_always_init.clone();
                self.compile_block(then_branch, need_val)?;
                let then_init = self.local_always_init.clone();
                if let Some(eb) = else_branch {
                    let je = self.emit(Op::Jump(0));
                    let else_pc = self.cur_pc()?;
                    self.patch_jump(jf, else_pc);
                    self.restore_init_after_optional(&saved_init);
                    self.compile_block(eb, need_val)?;
                    let else_init = self.local_always_init.clone();
                    self.merge_init_branches(&then_init, &else_init);
                    let end_pc = self.cur_pc()?;
                    self.patch_jump(je, end_pc);
                } else if need_val {
                    let je = self.emit(Op::Jump(0));
                    let else_pc = self.cur_pc()?;
                    self.patch_jump(jf, else_pc);
                    let c = self.intern_const(Value::Unit)?;
                    self.emit(Op::LoadConst(c));
                    self.restore_init_after_optional(&saved_init);
                    let end_pc = self.cur_pc()?;
                    self.patch_jump(je, end_pc);
                } else {
                    self.restore_init_after_optional(&saved_init);
                    let end_pc = self.cur_pc()?;
                    self.patch_jump(jf, end_pc);
                }
                Some(())
            }
            Stmt::For { var, iter, body } => {
                let iter_slot = self.alloc_iter()?;
                let is_range = matches!(&iter.node, Expr::Range { .. });
                if let Expr::Range {
                    start,
                    end,
                    inclusive,
                } = &iter.node
                {
                    self.compile_expr(start)?;
                    self.compile_expr(end)?;
                    self.emit(Op::ForRangeInit {
                        iter_slot,
                        inclusive: *inclusive,
                    });
                } else {
                    self.compile_expr(iter)?;
                    self.emit(Op::ForIterInit { iter_slot });
                }

                let res_slot = if need_val {
                    let s = self.alloc_anon_local()?;
                    let c = self.intern_const(Value::Unit)?;
                    self.emit(Op::LoadConst(c));
                    self.emit(Op::StoreLocal(s));
                    Some(s)
                } else {
                    None
                };

                let loop_head = self.cur_pc()?;
                let (var_slot, need_pattern_unpack) = match var {
                    Pattern::Ident(n) if n == "_" => (NO_SLOT, false),
                    Pattern::Wildcard => (NO_SLOT, false),
                    Pattern::Ident(n) => (self.declare_or_get_assign_local(n)?, false),
                    Pattern::Tuple(_) => (self.alloc_anon_local()?, true),
                    _ => {
                        self.free_iter();
                        return None;
                    }
                };
                let next_pc = if is_range {
                    self.emit(Op::ForRangeNext {
                        iter_slot,
                        var_slot,
                        exit_pc: 0,
                    })
                } else {
                    self.emit(Op::ForIterNext {
                        iter_slot,
                        var_slot,
                        exit_pc: 0,
                    })
                };
                let saved_init = self.local_always_init.clone();
                if var_slot != NO_SLOT {
                    self.local_always_init[var_slot as usize] = true;
                }
                if need_pattern_unpack {
                    self.emit(Op::LoadLocal(var_slot));
                    self.compile_assign_pattern(var, false)?;
                }

                self.loop_stack.push(LoopCtx {
                    continue_target: Some(loop_head),
                    continue_patches: Vec::new(),
                    break_patches: Vec::new(),
                    break_result_slot: res_slot,
                });

                self.compile_block(body, res_slot.is_some())?;
                self.restore_init_after_optional(&saved_init);
                if let Some(rs) = res_slot {
                    self.emit(Op::StoreLocal(rs));
                }
                self.emit(Op::Jump(loop_head));

                let exit_pc = self.cur_pc()?;
                self.patch_jump(next_pc, exit_pc);
                let lctx = self.loop_stack.pop().unwrap();
                for bp in lctx.break_patches {
                    self.patch_jump(bp, exit_pc);
                }
                if let Some(rs) = res_slot {
                    self.emit(Op::TakeLocal(rs));
                }
                self.free_iter();
                Some(())
            }
            Stmt::While { cond, body, .. } => {
                let res_slot = if need_val {
                    let s = self.alloc_anon_local()?;
                    let c = self.intern_const(Value::Unit)?;
                    self.emit(Op::LoadConst(c));
                    self.emit(Op::StoreLocal(s));
                    Some(s)
                } else {
                    None
                };

                let loop_head = self.cur_pc()?;
                let jf = self.compile_jump_if_false(cond)?;

                self.loop_stack.push(LoopCtx {
                    continue_target: Some(loop_head),
                    continue_patches: Vec::new(),
                    break_patches: Vec::new(),
                    break_result_slot: res_slot,
                });

                let saved_init = self.local_always_init.clone();
                self.compile_block(body, res_slot.is_some())?;
                self.restore_init_after_optional(&saved_init);
                if let Some(rs) = res_slot {
                    self.emit(Op::StoreLocal(rs));
                }
                self.emit(Op::Jump(loop_head));

                let exit_pc = self.cur_pc()?;
                self.patch_jump(jf, exit_pc);
                let lctx = self.loop_stack.pop().unwrap();
                for bp in lctx.break_patches {
                    self.patch_jump(bp, exit_pc);
                }
                if let Some(rs) = res_slot {
                    self.emit(Op::TakeLocal(rs));
                }
                Some(())
            }
            Stmt::Loop { body } => {
                let res_slot = if need_val {
                    let s = self.alloc_anon_local()?;
                    let c = self.intern_const(Value::Unit)?;
                    self.emit(Op::LoadConst(c));
                    self.emit(Op::StoreLocal(s));
                    Some(s)
                } else {
                    None
                };

                let loop_head = self.cur_pc()?;
                self.loop_stack.push(LoopCtx {
                    continue_target: Some(loop_head),
                    continue_patches: Vec::new(),
                    break_patches: Vec::new(),
                    break_result_slot: res_slot,
                });

                self.compile_block(body, false)?;
                self.emit(Op::Jump(loop_head));

                let exit_pc = self.cur_pc()?;
                let lctx = self.loop_stack.pop().unwrap();
                for bp in lctx.break_patches {
                    self.patch_jump(bp, exit_pc);
                }
                if let Some(rs) = res_slot {
                    self.emit(Op::TakeLocal(rs));
                }
                Some(())
            }
            Stmt::Break(expr) => {
                let break_slot = self.loop_stack.last()?.break_result_slot;
                if let Some(e) = expr {
                    self.compile_expr(e)?;
                    if let Some(rs) = break_slot {
                        self.emit(Op::StoreLocal(rs));
                    } else {
                        self.emit(Op::Pop);
                    }
                } else if let Some(rs) = break_slot {
                    let c = self.intern_const(Value::Unit)?;
                    self.emit(Op::LoadConst(c));
                    self.emit(Op::StoreLocal(rs));
                }
                let jp = self.emit(Op::Jump(0));
                self.loop_stack.last_mut()?.break_patches.push(jp);
                Some(())
            }
            Stmt::Continue => {
                let target = self.loop_stack.last()?.continue_target;
                if let Some(t) = target {
                    self.emit(Op::Jump(t));
                } else {
                    let jp = self.emit(Op::Jump(0));
                    self.loop_stack.last_mut()?.continue_patches.push(jp);
                }
                Some(())
            }
            Stmt::Time { .. } | Stmt::BigO { .. } | Stmt::Plot { .. } => None,
            Stmt::Sample { .. }
            | Stmt::Recv { .. }
            | Stmt::Verify { .. }
            | Stmt::Output(_)
            | Stmt::Deliver { .. }
            | Stmt::Leak(_)
            | Stmt::Send { .. }
            | Stmt::Yield(_)
            | Stmt::Abort(_)
            | Stmt::Match { .. }
            | Stmt::StepRound { .. } => None,
        }
    }
}
