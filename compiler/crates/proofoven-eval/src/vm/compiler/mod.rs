mod call;
mod expr;
mod stmt;

use super::builtin_dispatch::{extract_i64_imm, is_zero_int_expr};
use super::types::{
    has_constant_time_attr, BuiltinCallSite, BytecodeChunk, LoopCtx, Op, VmPlaceStep, VmVal,
    NO_MSG, NO_SLOT,
};
use crate::eval::{
    is_bits8_type_with_aliases, is_scalar_byte_type_with_aliases,
    type_needs_runtime_check_with_aliases, FnDef,
};
use crate::value::Value;
use proofoven_syntax::{BinOp, Expr, Pattern, PlaceStep, Spanned, Stmt, TypeExpr};
use std::collections::BTreeMap;

struct Compiler<'a> {
    fn_ids: &'a BTreeMap<String, usize>,
    fn_params: &'a BTreeMap<String, Vec<String>>,
    type_aliases: &'a BTreeMap<String, TypeExpr>,
    code: Vec<Op>,
    consts: Vec<Value>,
    names: Vec<String>,
    name_map: BTreeMap<String, u32>,
    builtin_sites: Vec<BuiltinCallSite>,
    type_exprs: Vec<TypeExpr>,
    place_plans: Vec<Vec<VmPlaceStep>>,
    scopes: Vec<BTreeMap<String, u32>>,
    local_always_init: Vec<bool>,
    num_locals: usize,
    next_iter: usize,
    max_iters: usize,
    loop_stack: Vec<LoopCtx>,
}

impl<'a> Compiler<'a> {
    fn new(
        fn_ids: &'a BTreeMap<String, usize>,
        fn_params: &'a BTreeMap<String, Vec<String>>,
        type_aliases: &'a BTreeMap<String, TypeExpr>,
    ) -> Self {
        Self {
            fn_ids,
            fn_params,
            type_aliases,
            code: Vec::new(),
            consts: Vec::new(),
            names: Vec::new(),
            name_map: BTreeMap::new(),
            builtin_sites: Vec::new(),
            type_exprs: Vec::new(),
            place_plans: Vec::new(),
            scopes: vec![BTreeMap::new()],
            local_always_init: Vec::new(),
            num_locals: 0,
            next_iter: 0,
            max_iters: 0,
            loop_stack: Vec::new(),
        }
    }

    fn alloc_local(&mut self, always_init: bool) -> Option<u32> {
        let slot = u32::try_from(self.num_locals).ok()?;
        if slot == NO_SLOT {
            return None;
        }
        self.num_locals += 1;
        self.local_always_init.push(always_init);
        Some(slot)
    }

    fn alloc_anon_local(&mut self) -> Option<u32> {
        self.alloc_local(true)
    }

    fn alloc_iter(&mut self) -> Option<u16> {
        let slot = u16::try_from(self.next_iter).ok()?;
        self.next_iter += 1;
        if self.next_iter > self.max_iters {
            self.max_iters = self.next_iter;
        }
        Some(slot)
    }

    fn free_iter(&mut self) {
        self.next_iter -= 1;
    }

    fn intern_const(&mut self, val: Value) -> Option<u32> {
        if let Some(pos) = self.consts.iter().position(|c| c == &val) {
            u32::try_from(pos).ok()
        } else {
            let idx = u32::try_from(self.consts.len()).ok()?;
            self.consts.push(val);
            Some(idx)
        }
    }

    fn intern_name(&mut self, name: &str) -> Option<u32> {
        if let Some(&idx) = self.name_map.get(name) {
            Some(idx)
        } else {
            let idx = u32::try_from(self.names.len()).ok()?;
            if idx == NO_MSG {
                return None;
            }
            self.names.push(name.to_string());
            self.name_map.insert(name.to_string(), idx);
            Some(idx)
        }
    }

    fn intern_builtin_site(&mut self, site: BuiltinCallSite) -> Option<u32> {
        let idx = u32::try_from(self.builtin_sites.len()).ok()?;
        self.builtin_sites.push(site);
        Some(idx)
    }

    fn intern_type_expr(&mut self, ty: TypeExpr) -> Option<u32> {
        let idx = u32::try_from(self.type_exprs.len()).ok()?;
        self.type_exprs.push(ty);
        Some(idx)
    }

    fn intern_place_plan(&mut self, plan: Vec<VmPlaceStep>) -> Option<u32> {
        let idx = u32::try_from(self.place_plans.len()).ok()?;
        self.place_plans.push(plan);
        Some(idx)
    }

    fn lookup_local(&self, name: &str) -> Option<u32> {
        for sc in self.scopes.iter().rev() {
            if let Some(&slot) = sc.get(name) {
                return Some(slot);
            }
        }
        None
    }

    fn lookup_always_init_local(&self, name: &str) -> Option<u32> {
        let slot = self.lookup_local(name)?;
        if self.local_always_init.get(slot as usize).copied().unwrap_or(false) {
            Some(slot)
        } else {
            None
        }
    }

    fn declare_or_get_assign_local(&mut self, name: &str) -> Option<u32> {
        if let Some(slot) = self.lookup_local(name) {
            Some(slot)
        } else {
            let slot = self.alloc_local(false)?;
            self.scopes.last_mut()?.insert(name.to_string(), slot);
            Some(slot)
        }
    }

    fn declare_fresh_local(&mut self, name: &str) -> Option<u32> {
        let slot = self.alloc_local(true)?;
        self.scopes.last_mut()?.insert(name.to_string(), slot);
        Some(slot)
    }

    fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn cur_pc(&self) -> Option<u32> {
        u32::try_from(self.code.len()).ok()
    }

    fn restore_init_after_optional(&mut self, saved: &[bool]) {
        for (i, flag) in self.local_always_init.iter_mut().enumerate() {
            *flag = saved.get(i).copied().unwrap_or(false);
        }
    }

    fn merge_init_branches(&mut self, then_init: &[bool], else_init: &[bool]) {
        for (i, flag) in self.local_always_init.iter_mut().enumerate() {
            *flag = then_init.get(i).copied().unwrap_or(false)
                && else_init.get(i).copied().unwrap_or(false);
        }
    }

    fn emit(&mut self, op: Op) -> usize {
        let pc = self.code.len();
        self.code.push(op);
        pc
    }

    fn patch_jump(&mut self, pc: usize, target: u32) {
        match &mut self.code[pc] {
            Op::Jump(t)
            | Op::JumpIfFalse(t)
            | Op::JumpIfFalseKeep(t)
            | Op::JumpIfTrueKeep(t)
            | Op::JumpIfLocalBitZero { target: t, .. }
            | Op::JumpIfLocalZero { target: t, .. } => *t = target,
            Op::ForRangeNext { exit_pc, .. } | Op::ForIterNext { exit_pc, .. } => {
                *exit_pc = target;
            }
            _ => {}
        }
    }

    /// Emit a conditional jump-if-false for `cond`, using fused local bit-test opcodes when possible.
    fn compile_jump_if_false(&mut self, cond: &Spanned<Expr>) -> Option<usize> {
        if let Expr::Binary {
            op: BinOp::Ne,
            lhs,
            rhs,
        } = &cond.node
        {
            let non_zero_side = if is_zero_int_expr(&rhs.node) {
                Some(&lhs.node)
            } else if is_zero_int_expr(&lhs.node) {
                Some(&rhs.node)
            } else {
                None
            };
            if let Some(expr) = non_zero_side {
                // Pattern: `(local & imm) != 0` or `(imm & local) != 0`
                if let Expr::Binary {
                    op: BinOp::BitAnd,
                    lhs: bl,
                    rhs: br,
                } = expr
                {
                    let matched = match (&bl.node, &br.node) {
                        (Expr::Ident(name), r) => extract_i64_imm(r).and_then(|mask| {
                            self.lookup_always_init_local(name)
                                .and_then(|s| u16::try_from(s).ok())
                                .map(|slot| (slot, mask))
                        }),
                        (l, Expr::Ident(name)) => extract_i64_imm(l).and_then(|mask| {
                            self.lookup_always_init_local(name)
                                .and_then(|s| u16::try_from(s).ok())
                                .map(|slot| (slot, mask))
                        }),
                        _ => None,
                    };
                    if let Some((slot, mask)) = matched {
                        return Some(self.emit(Op::JumpIfLocalBitZero {
                            slot,
                            target: 0,
                            mask,
                        }));
                    }
                }
                // Pattern: `local != 0`
                if let Expr::Ident(name) = expr {
                    if let Some(slot) = self.lookup_always_init_local(name) {
                        return Some(self.emit(Op::JumpIfLocalZero { slot, target: 0 }));
                    }
                }
            }
        }
        self.compile_expr(cond)?;
        Some(self.emit(Op::JumpIfFalse(0)))
    }

    fn compile_block(&mut self, stmts: &[Spanned<Stmt>], need_val: bool) -> Option<()> {
        if stmts.is_empty() {
            if need_val {
                let c = self.intern_const(Value::Unit)?;
                self.emit(Op::LoadConst(c));
            }
            return Some(());
        }
        for (i, st) in stmts.iter().enumerate() {
            let is_last = i + 1 == stmts.len();
            self.compile_stmt(&st.node, need_val && is_last)?;
        }
        Some(())
    }

    fn compile_assign_pattern(&mut self, pat: &Pattern, fresh_local: bool) -> Option<()> {
        match pat {
            Pattern::Ident(name) => {
                if name == "_" {
                    self.emit(Op::Pop);
                } else {
                    let slot = if fresh_local {
                        self.declare_fresh_local(name)?
                    } else {
                        let s = self.declare_or_get_assign_local(name)?;
                        self.local_always_init[s as usize] = true;
                        s
                    };
                    self.emit(Op::StoreLocal(slot));
                }
                Some(())
            }
            Pattern::Wildcard => {
                self.emit(Op::Pop);
                Some(())
            }
            Pattern::Tuple(pats) => {
                let n = u32::try_from(pats.len()).ok()?;
                self.emit(Op::UnpackTuple(n));
                for p in pats {
                    self.compile_assign_pattern(p, fresh_local)?;
                }
                Some(())
            }
            Pattern::Index { base, index } => {
                let slot = self.lookup_local(base)?;
                self.compile_expr(index)?;
                self.emit(Op::IndexSetLocal { slot });
                Some(())
            }
            Pattern::Field { base, field } => {
                let slot = self.lookup_local(base)?;
                let field_idx = self.intern_name(field)?;
                self.emit(Op::FieldSetLocal { slot, field_idx });
                Some(())
            }
            Pattern::Place { root, steps } => {
                let slot = self.lookup_local(root)?;
                if steps.is_empty() {
                    self.emit(Op::StoreLocal(slot));
                    return Some(());
                }
                let mut plan = Vec::with_capacity(steps.len());
                for step in steps {
                    match step {
                        PlaceStep::Index(idx_expr) => {
                            self.compile_expr(idx_expr)?;
                            plan.push(VmPlaceStep::Index);
                        }
                        PlaceStep::Field(field) => {
                            let field_idx = self.intern_name(field)?;
                            plan.push(VmPlaceStep::Field(field_idx));
                        }
                    }
                }
                let plan_idx = self.intern_place_plan(plan)?;
                self.emit(Op::PlaceSetLocal { slot, plan_idx });
                Some(())
            }
            _ => None,
        }
    }
}

pub fn try_compile_fn(
    name: &str,
    def: &FnDef,
    fn_ids: &BTreeMap<String, usize>,
    type_aliases: &BTreeMap<String, TypeExpr>,
) -> Option<BytecodeChunk> {
    let empty_params = BTreeMap::new();
    try_compile_fn_with_params(name, def, fn_ids, type_aliases, &empty_params)
}

pub fn try_compile_fn_with_params(
    name: &str,
    def: &FnDef,
    fn_ids: &BTreeMap<String, usize>,
    type_aliases: &BTreeMap<String, TypeExpr>,
    fn_params: &BTreeMap<String, Vec<String>>,
) -> Option<BytecodeChunk> {
    if def.env.is_some() {
        return None;
    }
    let mut c = Compiler::new(fn_ids, fn_params, type_aliases);
    for p in &def.params {
        c.declare_fresh_local(&p.name)?;
    }
    c.compile_block(&def.body, true)?;
    c.emit(Op::Return);
    let param_is_byte: Vec<bool> = def
        .params
        .iter()
        .map(|p| is_scalar_byte_type_with_aliases(p.ty.as_ref(), type_aliases))
        .collect();
    let param_is_bits8: Vec<bool> = def
        .params
        .iter()
        .map(|p| is_bits8_type_with_aliases(p.ty.as_ref(), type_aliases))
        .collect();
    let param_has_default: Vec<bool> = def.params.iter().map(|p| p.default.is_some()).collect();
    let required_params = param_has_default
        .iter()
        .rposition(|&d| !d)
        .map_or(0, |i| i + 1);
    let param_types: Vec<Option<TypeExpr>> = def
        .params
        .iter()
        .map(|p| {
            if type_needs_runtime_check_with_aliases(p.ty.as_ref(), type_aliases) {
                p.ty.clone()
            } else {
                None
            }
        })
        .collect();
    let has_non_byte_param_coercion = param_types.iter().any(|t| t.is_some());
    let ret_is_byte = is_scalar_byte_type_with_aliases(def.ret.as_ref(), type_aliases);
    let ret_is_bits8 = is_bits8_type_with_aliases(def.ret.as_ref(), type_aliases);
    let ret_type = if crate::eval::type_needs_non_byte_coercion(def.ret.as_ref(), type_aliases) {
        def.ret.clone()
    } else {
        None
    };
    let has_non_byte_ret_coercion = ret_type.is_some();
    Some(BytecodeChunk {
        name: name.to_string(),
        code: c.code,
        consts: c.consts.into_iter().map(VmVal::from_value).collect(),
        names: c.names,
        builtin_sites: c.builtin_sites,
        type_exprs: c.type_exprs,
        place_plans: c.place_plans,
        num_locals: c.num_locals,
        num_iters: c.max_iters,
        params: def.params.len(),
        required_params,
        param_has_default,
        param_is_byte,
        param_is_bits8,
        param_types,
        ret_is_byte,
        ret_is_bits8,
        ret_type,
        has_non_byte_param_coercion,
        has_non_byte_ret_coercion,
        is_constant_time: has_constant_time_attr(&def.attrs),
        is_pure: false,
        pure_byte_lut_eligible: false,
    })
}
