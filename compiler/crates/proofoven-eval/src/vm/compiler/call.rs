use super::Compiler;
use crate::vm::builtin_dispatch::{
    classify_builtin_dispatch, extract_ident_field_path, lookup_stdlib_arg_order_path,
    lower_named_stdlib_args, resolve_stdlib_callable,
};
use crate::vm::types::{BuiltinCallSite, Op, NO_SLOT};
use proofoven_syntax::{CallArg, Expr, Pattern, Spanned};

fn lower_named_user_args(param_names: &[String], args: &[CallArg]) -> Option<Vec<CallArg>> {
    let mut positional: Vec<&CallArg> = Vec::new();
    let mut named: Vec<(&str, &CallArg)> = Vec::new();
    for a in args {
        if let Some(name) = &a.name {
            if !param_names.iter().any(|p| p == name) {
                return None;
            }
            if named.iter().any(|(k, _)| *k == name.as_str()) {
                return None;
            }
            named.push((name.as_str(), a));
        } else {
            positional.push(a);
        }
    }
    if positional.len() > param_names.len() {
        return None;
    }
    let mut out = Vec::with_capacity(param_names.len());
    for (idx, param) in param_names.iter().enumerate() {
        let pos_arg = positional.get(idx).copied();
        let named_arg = named.iter().find(|(k, _)| *k == param.as_str()).map(|(_, a)| *a);
        if pos_arg.is_some() && named_arg.is_some() {
            return None;
        }
        let picked = pos_arg.or(named_arg)?;
        out.push(CallArg {
            name: None,
            value: picked.value.clone(),
        });
    }
    Some(out)
}

impl<'a> Compiler<'a> {
    pub(super) fn compile_call(
        &mut self,
        callee: &Spanned<Expr>,
        using: &[(String, Spanned<Expr>)],
        args: &[CallArg],
    ) -> Option<()> {
        if !using.is_empty() {
            return None;
        }
        let had_positional = args.iter().any(|a| a.name.is_none());
        let ident_path = extract_ident_field_path(&callee.node);
        let is_local_shadow = ident_path
            .as_ref()
            .is_some_and(|(root, _)| self.lookup_local(root).is_some());
        let callee_path = ident_path.as_ref().map(|(root, fields)| {
            if fields.is_empty() {
                (*root).to_string()
            } else {
                format!("{root}.{}", fields.join("."))
            }
        });
        let is_user_fn_target = !is_local_shadow
            && ident_path.as_ref().is_some_and(|(root, fields)| {
                (fields.is_empty() && self.fn_ids.contains_key(*root))
                    || callee_path
                        .as_deref()
                        .is_some_and(|p| self.fn_params.contains_key(p))
            });
        let is_shadowed_or_user_fn = is_local_shadow || is_user_fn_target;
        if had_positional
            && !is_shadowed_or_user_fn
            && callee_path
                .as_deref()
                .and_then(lookup_stdlib_arg_order_path)
                .is_some_and(|spec| {
                    spec.mode == proofoven_ir::stdlib_api::ArgOrderMode::AmbiguousPositional
                })
        {
            // Leave positional ambiguous calls uncompiled so the AST evaluator's
            // runtime `E_AMBIGUOUS_ARG_ORDER` fallback still fires.
            return None;
        }
        let lowered_args;
        let mut user_named_reordered = false;
        let args = if args.iter().any(|a| a.name.is_some()) {
            // Never permute named arguments when a local variable shadows the callee root.
            if is_local_shadow {
                return None;
            }
            let (root, fields) = ident_path.as_ref()?;
            let full = callee_path.as_deref()?;
            if fields.is_empty() && self.fn_ids.contains_key(*root) {
                let param_names = self.fn_params.get(*root)?;
                lowered_args = lower_named_user_args(param_names, args)?;
                user_named_reordered = true;
                &lowered_args[..]
            } else if let Some(param_names) = self.fn_params.get(full) {
                lowered_args = lower_named_user_args(param_names, args)?;
                user_named_reordered = true;
                &lowered_args[..]
            } else {
                if self.fn_ids.contains_key(*root) {
                    return None;
                }
                if resolve_stdlib_callable(*root, fields).is_none() {
                    return None;
                }
                lowered_args = lower_named_stdlib_args(full, args)?;
                &lowered_args[..]
            }
        } else {
            args
        };
        let argc = u16::try_from(args.len()).ok()?;
        // Method shortcuts matching eval.rs: `.len()`, `.to_hex()`, `.map(f)`, `.map2d(f)`, `.map_deep(f)`
        if let Expr::Field { base, field } = &callee.node {
            if field == "ThresholdExp" {
                return None;
            }
            if args.is_empty() && matches!(field.as_str(), "len" | "to_hex") {
                self.compile_expr(base)?;
                let field_idx = self.intern_name(field)?;
                self.emit(Op::FieldGet(field_idx));
                return Some(());
            }
            if args.len() == 1 && matches!(field.as_str(), "map" | "map2d" | "map_deep") {
                self.compile_expr(base)?;
                self.compile_expr(&args[0].value)?;
                let name_idx = self.intern_name(field)?;
                self.emit(Op::CallMethod1 { name_idx });
                return Some(());
            }
        }
        if let Some((root, fields)) = extract_ident_field_path(&callee.node) {
            if self.lookup_local(root).is_none() {
                // EVL-28: If `Z_<ident>` / `F_<ident>` references a local variable `<ident>`,
                // bail out of VM compilation so the tree-walker resolves `<ident>` in local scope.
                if let Some(suffix) = root.strip_prefix("Z_").or_else(|| root.strip_prefix("F_")) {
                    if !suffix.is_empty()
                        && !suffix.bytes().all(|b| b.is_ascii_digit())
                        && self.lookup_local(suffix).is_some()
                    {
                        return None;
                    }
                }
                if fields.is_empty() {
                    if let Some(&fn_id) = self.fn_ids.get(root) {
                        for a in args {
                            self.compile_expr(&a.value)?;
                        }
                        let name_idx = self.intern_name(root)?;
                        let fn_id_u32 = u32::try_from(fn_id).ok()?;
                        self.emit(Op::CallDirect {
                            fn_id: fn_id_u32,
                            name_idx,
                            argc,
                        });
                        return Some(());
                    }
                }
                if !self.fn_ids.contains_key(root) && !user_named_reordered {
                    if let Some(builtin) = resolve_stdlib_callable(root, &fields) {
                        let mut arg_slots = Vec::with_capacity(args.len());
                        let mut stack_argc = 0usize;
                        for a in args {
                            if let Expr::Ident(aname) = &a.value.node {
                                if let Some(slot) = self.lookup_always_init_local(aname) {
                                    arg_slots.push(Some(slot));
                                    continue;
                                }
                            }
                            self.compile_expr(&a.value)?;
                            arg_slots.push(None);
                            stack_argc += 1;
                        }
                        let dispatch = classify_builtin_dispatch(builtin, argc);
                        let site_idx = self.intern_builtin_site(BuiltinCallSite {
                            root: root.to_string(),
                            fields: fields.into_iter().map(str::to_string).collect(),
                            builtin,
                            dispatch,
                            arg_slots,
                            stack_argc,
                        })?;
                        self.emit(Op::CallBuiltinDirect { site_idx, argc });
                        return Some(());
                    }
                }
                if fields.len() == 1 {
                    for a in args {
                        self.compile_expr(&a.value)?;
                    }
                    let mod_idx = self.intern_name(root)?;
                    let field_idx = self.intern_name(fields[0])?;
                    self.emit(Op::CallGlobalField {
                        mod_idx,
                        field_idx,
                        argc,
                    });
                    return Some(());
                }
                if fields.is_empty() {
                    for a in args {
                        self.compile_expr(&a.value)?;
                    }
                    let name_idx = self.intern_name(root)?;
                    self.emit(Op::CallGlobal { name_idx, argc });
                    return Some(());
                }
            }
        }
        self.compile_expr(callee)?;
        for a in args {
            self.compile_expr(&a.value)?;
        }
        self.emit(Op::CallValue { argc });
        Some(())
    }

    pub(super) fn compile_list_comp(
        &mut self,
        elem: &Spanned<Expr>,
        var: &Pattern,
        iter: &Spanned<Expr>,
        filter: Option<&Spanned<Expr>>,
    ) -> Option<()> {
        let iter_slot = self.alloc_iter()?;
        let acc_slot = self.alloc_anon_local()?;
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
            self.emit(Op::ListNewRangeCap {
                slot: acc_slot,
                iter_slot,
                check_cap: filter.is_none(),
            });
        } else {
            self.compile_expr(iter)?;
            self.emit(Op::ForIterInit { iter_slot });
            self.emit(Op::ListNewCap {
                slot: acc_slot,
                cap: 0,
            });
        }

        self.push_scope();
        let loop_head = self.cur_pc()?;
        let (var_slot, need_unpack) = match var {
            Pattern::Ident(n) if n == "_" => (NO_SLOT, false),
            Pattern::Wildcard => (NO_SLOT, false),
            Pattern::Ident(n) => (self.declare_fresh_local(n)?, false),
            Pattern::Tuple(_) => (self.alloc_anon_local()?, true),
            _ => {
                self.pop_scope();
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
        if need_unpack {
            self.emit(Op::LoadLocal(var_slot));
            self.compile_assign_pattern(var, true)?;
        }

        let skip_patch = if let Some(f) = filter {
            Some(self.compile_jump_if_false(f)?)
        } else {
            None
        };

        self.compile_expr(elem)?;
        self.emit(Op::ListPush { slot: acc_slot });

        if let Some(sp) = skip_patch {
            let cont_pc = self.cur_pc()?;
            self.patch_jump(sp, cont_pc);
        }
        self.emit(Op::Jump(loop_head));

        let exit_pc = self.cur_pc()?;
        self.patch_jump(next_pc, exit_pc);
        self.pop_scope();
        self.free_iter();
        self.emit(Op::TakeLocal(acc_slot));
        Some(())
    }
}
