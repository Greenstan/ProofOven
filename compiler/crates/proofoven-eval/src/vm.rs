use crate::eval::{
    eval_bin_add, eval_bin_bitand, eval_bin_bitor, eval_bin_clmul, eval_bin_cmp, eval_bin_concat,
    eval_bin_div, eval_bin_in, eval_bin_inter, eval_bin_mod, eval_bin_mul, eval_bin_pow,
    eval_bin_rotl, eval_bin_rotr, eval_bin_shl, eval_bin_shr, eval_bin_sub, eval_bin_union,
    eval_bin_xor, eval_unary_bitnot, eval_unary_neg, extract_nested_lhs_path, is_scalar_byte_type,
    EvalSession, FnDef, LhsStep,
};
use crate::stdlib::{self, bigint_to_be_bytes_fixed, bigint_to_value, dist, math, parse_raw_bigint, set_dedup, values_equal};
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use proofoven_syntax::{BinOp, CallArg, Expr, Pattern, Spanned, Stmt, UnaryOp};
use std::collections::BTreeMap;
use std::sync::Arc;

#[derive(Debug, Clone)]
pub enum Op {
    LoadInt(i64),
    LoadConst(usize),
    LoadLocal(usize),
    LoadLocalOrGlobal { slot: usize, name_idx: usize },
    StoreLocal(usize),
    TakeLocal(usize),
    LoadGlobal(usize),

    Pop,
    Dup,

    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
    ClMul,
    BitXor,
    BitAnd,
    BitOr,
    Shl,
    Shr,
    RotL,
    RotR,
    Concat,
    Inter,
    Union,
    In,
    Implies,
    Iff,
    Indist,
    Tensor,
    Neg,
    BitNot,
    Not,

    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,

    Jump(usize),
    JumpIfFalse(usize),
    JumpIfFalseKeep(usize),
    JumpIfTrueKeep(usize),

    ForRangeInit { iter_slot: usize, inclusive: bool },
    ForRangeNext { iter_slot: usize, var_slot: usize, exit_pc: usize },
    ForIterInit { iter_slot: usize },
    ForIterNext { iter_slot: usize, var_slot: usize, exit_pc: usize },

    MakeList(usize),
    MakeTuple(usize),
    MakeSet(usize),
    MakeMap(usize),
    MakeRange { inclusive: bool },
    ListNewCap { slot: usize, cap: usize },
    ListNewRangeCap { slot: usize, iter_slot: usize },
    ListPush { slot: usize },
    IndexGet,
    IndexLocalGet { slot: usize },
    IndexLocalGet2 { slot: usize },
    IndexSetLocal { slot: usize },
    IndexSet2Local { slot: usize },
    FieldGet(usize),
    FieldSetLocal { slot: usize, field_idx: usize },
    Slice { has_start: bool, has_end: bool },
    Len,
    LenLocal(usize),
    UnpackTuple(usize),
    ToByte,

    Assert { msg_idx: usize },
    Print(usize),
    Log(usize),

    CallDirect { fn_id: usize, name_idx: usize, argc: usize },
    CallGlobal { name_idx: usize, argc: usize },
    CallMethod1 { name_idx: usize },
    CallValue { argc: usize },
    Return,
}

#[derive(Debug, Clone)]
pub struct BytecodeChunk {
    pub name: String,
    pub code: Vec<Op>,
    pub consts: Vec<VmVal>,
    pub names: Vec<String>,
    pub num_locals: usize,
    pub num_iters: usize,
    pub params: usize,
    pub param_is_byte: Vec<bool>,
    pub ret_is_byte: bool,
}

#[derive(Debug, Clone)]
pub enum VmVal {
    Uninit,
    Unit,
    Bool(bool),
    Byte(u8),
    Int(i128),
    Boxed(Box<Value>),
}

impl VmVal {
    #[inline(always)]
    fn from_value(v: Value) -> Self {
        match v {
            Value::Unit => VmVal::Unit,
            Value::Bool(b) => VmVal::Bool(b),
            Value::Byte(b) => VmVal::Byte(b),
            Value::Int(n) => VmVal::Int(n),
            other => VmVal::Boxed(Box::new(other)),
        }
    }

    #[inline(always)]
    fn from_value_ref(v: &Value) -> Self {
        match v {
            Value::Unit => VmVal::Unit,
            Value::Bool(b) => VmVal::Bool(*b),
            Value::Byte(b) => VmVal::Byte(*b),
            Value::Int(n) => VmVal::Int(*n),
            other => VmVal::Boxed(Box::new(other.clone())),
        }
    }

    #[inline(always)]
    fn into_value(self) -> Value {
        match self {
            VmVal::Uninit | VmVal::Unit => Value::Unit,
            VmVal::Bool(b) => Value::Bool(b),
            VmVal::Byte(b) => Value::Byte(b),
            VmVal::Int(n) => Value::Int(n),
            VmVal::Boxed(b) => *b,
        }
    }

    #[inline(always)]
    fn as_bool(&self) -> Result<bool, String> {
        match self {
            VmVal::Bool(b) => Ok(*b),
            VmVal::Uninit => Err("expected Bool, got Unit".to_string()),
            VmVal::Unit => Err("expected Bool, got Unit".to_string()),
            VmVal::Byte(_) => Err("expected Bool, got Byte".to_string()),
            VmVal::Int(_) => Err("expected Bool, got Int".to_string()),
            VmVal::Boxed(b) => b.as_bool(),
        }
    }

    #[inline(always)]
    fn as_i128(&self) -> Result<i128, String> {
        match self {
            VmVal::Int(n) => Ok(*n),
            VmVal::Byte(b) => Ok(*b as i128),
            VmVal::Boxed(b) => b.as_i128(),
            VmVal::Bool(_) => Err("expected Int, got Bool".to_string()),
            VmVal::Unit | VmVal::Uninit => Err("expected Int, got Unit".to_string()),
        }
    }

    #[inline(always)]
    fn as_u8(&self) -> Result<u8, String> {
        match self {
            VmVal::Byte(b) => Ok(*b),
            VmVal::Int(n) => Ok((*n & 0xFF) as u8),
            VmVal::Boxed(b) => b.as_u8(),
            VmVal::Bool(_) => Err("expected Byte/Int, got Bool".to_string()),
            VmVal::Unit | VmVal::Uninit => Err("expected Byte/Int, got Unit".to_string()),
        }
    }

    #[inline]
    fn type_name(&self) -> &'static str {
        match self {
            VmVal::Uninit | VmVal::Unit => "Unit",
            VmVal::Bool(_) => "Bool",
            VmVal::Byte(_) => "Byte",
            VmVal::Int(_) => "Int",
            VmVal::Boxed(b) => b.type_name(),
        }
    }
}

enum IterState {
    Empty,
    Range { cur: i128, end: i128, inclusive: bool },
    Items { items: Vec<Value>, idx: usize },
}

struct Frame {
    chunk_id: usize,
    pc: usize,
    local_base: usize,
    iter_base: usize,
}

struct LoopCtx {
    continue_target: Option<usize>,
    continue_patches: Vec<usize>,
    break_patches: Vec<usize>,
    break_result_slot: Option<usize>,
}

struct Compiler<'a> {
    fn_ids: &'a BTreeMap<String, usize>,
    code: Vec<Op>,
    consts: Vec<Value>,
    names: Vec<String>,
    name_map: BTreeMap<String, usize>,
    scopes: Vec<BTreeMap<String, usize>>,
    local_always_init: Vec<bool>,
    in_conditional: usize,
    num_locals: usize,
    next_iter: usize,
    max_iters: usize,
    loop_stack: Vec<LoopCtx>,
}

impl<'a> Compiler<'a> {
    fn new(fn_ids: &'a BTreeMap<String, usize>) -> Self {
        Self {
            fn_ids,
            code: Vec::new(),
            consts: Vec::new(),
            names: Vec::new(),
            name_map: BTreeMap::new(),
            scopes: vec![BTreeMap::new()],
            local_always_init: Vec::new(),
            in_conditional: 0,
            num_locals: 0,
            next_iter: 0,
            max_iters: 0,
            loop_stack: Vec::new(),
        }
    }

    fn alloc_local(&mut self, always_init: bool) -> usize {
        let slot = self.num_locals;
        self.num_locals += 1;
        self.local_always_init.push(always_init);
        slot
    }

    fn alloc_anon_local(&mut self) -> usize {
        self.alloc_local(true)
    }

    fn alloc_iter(&mut self) -> usize {
        let slot = self.next_iter;
        self.next_iter += 1;
        if self.next_iter > self.max_iters {
            self.max_iters = self.next_iter;
        }
        slot
    }

    fn free_iter(&mut self) {
        self.next_iter -= 1;
    }

    fn intern_const(&mut self, val: Value) -> usize {
        if let Some(pos) = self.consts.iter().position(|c| c == &val) {
            pos
        } else {
            let idx = self.consts.len();
            self.consts.push(val);
            idx
        }
    }

    fn intern_name(&mut self, name: &str) -> usize {
        if let Some(&idx) = self.name_map.get(name) {
            idx
        } else {
            let idx = self.names.len();
            self.names.push(name.to_string());
            self.name_map.insert(name.to_string(), idx);
            idx
        }
    }

    fn lookup_local(&self, name: &str) -> Option<usize> {
        for sc in self.scopes.iter().rev() {
            if let Some(&slot) = sc.get(name) {
                return Some(slot);
            }
        }
        None
    }

    fn declare_or_get_assign_local(&mut self, name: &str) -> usize {
        if let Some(slot) = self.lookup_local(name) {
            slot
        } else {
            let slot = self.alloc_local(false);
            self.scopes.last_mut().unwrap().insert(name.to_string(), slot);
            slot
        }
    }

    fn declare_fresh_local(&mut self, name: &str) -> usize {
        let slot = self.alloc_local(true);
        self.scopes.last_mut().unwrap().insert(name.to_string(), slot);
        slot
    }

    fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn emit(&mut self, op: Op) -> usize {
        let pc = self.code.len();
        self.code.push(op);
        pc
    }

    fn patch_jump(&mut self, pc: usize, target: usize) {
        match &mut self.code[pc] {
            Op::Jump(t)
            | Op::JumpIfFalse(t)
            | Op::JumpIfFalseKeep(t)
            | Op::JumpIfTrueKeep(t) => *t = target,
            Op::ForRangeNext { exit_pc, .. } | Op::ForIterNext { exit_pc, .. } => {
                *exit_pc = target;
            }
            other => panic!("patch_jump called on non-jump op: {other:?}"),
        }
    }

    fn compile_block(&mut self, stmts: &[Spanned<Stmt>], need_val: bool) -> Option<()> {
        if stmts.is_empty() {
            if need_val {
                let c = self.intern_const(Value::Unit);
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

    fn compile_stmt(&mut self, stmt: &Stmt, need_val: bool) -> Option<()> {
        match stmt {
            Stmt::Assign { pattern, ty, value } => {
                if let Some((root_name, steps)) = extract_nested_lhs_path(pattern, value) {
                    if steps.len() == 2 {
                        if let (LhsStep::Index(idx1), LhsStep::Index(idx2)) =
                            (&steps[0], &steps[1])
                        {
                            let slot = self.lookup_local(&root_name)?;
                            self.compile_expr(value)?;
                            if is_scalar_byte_type(ty.as_ref()) {
                                self.emit(Op::ToByte);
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
                self.compile_expr(value)?;
                if is_scalar_byte_type(ty.as_ref()) {
                    self.emit(Op::ToByte);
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
                        let c = self.intern_const(Value::Unit);
                        self.emit(Op::LoadConst(c));
                    }
                }
                self.emit(Op::Return);
                Some(())
            }
            Stmt::Assert { cond, msg } => {
                self.compile_expr(cond)?;
                let msg_idx = match msg {
                    Some(m) => self.intern_name(m),
                    None => usize::MAX,
                };
                self.emit(Op::Assert { msg_idx });
                if need_val {
                    let c = self.intern_const(Value::Unit);
                    self.emit(Op::LoadConst(c));
                }
                Some(())
            }
            Stmt::Print(exprs) => {
                for e in exprs {
                    self.compile_expr(e)?;
                }
                self.emit(Op::Print(exprs.len()));
                if need_val {
                    let c = self.intern_const(Value::Unit);
                    self.emit(Op::LoadConst(c));
                }
                Some(())
            }
            Stmt::Log(exprs) => {
                for e in exprs {
                    self.compile_expr(e)?;
                }
                self.emit(Op::Log(exprs.len()));
                if need_val {
                    let c = self.intern_const(Value::Unit);
                    self.emit(Op::LoadConst(c));
                }
                Some(())
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.compile_expr(cond)?;
                let jf = self.emit(Op::JumpIfFalse(0));
                self.in_conditional += 1;
                self.compile_block(then_branch, need_val)?;
                if let Some(eb) = else_branch {
                    let je = self.emit(Op::Jump(0));
                    let else_pc = self.code.len();
                    self.patch_jump(jf, else_pc);
                    self.compile_block(eb, need_val)?;
                    let end_pc = self.code.len();
                    self.patch_jump(je, end_pc);
                } else if need_val {
                    let je = self.emit(Op::Jump(0));
                    let else_pc = self.code.len();
                    self.patch_jump(jf, else_pc);
                    let c = self.intern_const(Value::Unit);
                    self.emit(Op::LoadConst(c));
                    let end_pc = self.code.len();
                    self.patch_jump(je, end_pc);
                } else {
                    let end_pc = self.code.len();
                    self.patch_jump(jf, end_pc);
                }
                self.in_conditional -= 1;
                Some(())
            }
            Stmt::For { var, iter, body } => {
                let iter_slot = self.alloc_iter();
                let is_range = matches!(&iter.node, Expr::Range { .. });
                if let Expr::Range { start, end, inclusive } = &iter.node {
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
                    let s = self.alloc_anon_local();
                    let c = self.intern_const(Value::Unit);
                    self.emit(Op::LoadConst(c));
                    self.emit(Op::StoreLocal(s));
                    Some(s)
                } else {
                    None
                };

                let loop_head = self.code.len();
                let (var_slot, need_pattern_unpack) = match var {
                    Pattern::Ident(n) if n == "_" => (usize::MAX, false),
                    Pattern::Wildcard => (usize::MAX, false),
                    Pattern::Ident(n) => (self.declare_or_get_assign_local(n), false),
                    Pattern::Tuple(_) => (self.alloc_anon_local(), true),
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

                self.in_conditional += 1;
                self.compile_block(body, res_slot.is_some())?;
                self.in_conditional -= 1;
                if let Some(rs) = res_slot {
                    self.emit(Op::StoreLocal(rs));
                }
                self.emit(Op::Jump(loop_head));

                let exit_pc = self.code.len();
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
                    let s = self.alloc_anon_local();
                    let c = self.intern_const(Value::Unit);
                    self.emit(Op::LoadConst(c));
                    self.emit(Op::StoreLocal(s));
                    Some(s)
                } else {
                    None
                };

                let loop_head = self.code.len();
                self.compile_expr(cond)?;
                let jf = self.emit(Op::JumpIfFalse(0));

                self.loop_stack.push(LoopCtx {
                    continue_target: Some(loop_head),
                    continue_patches: Vec::new(),
                    break_patches: Vec::new(),
                    break_result_slot: res_slot,
                });

                self.in_conditional += 1;
                self.compile_block(body, res_slot.is_some())?;
                self.in_conditional -= 1;
                if let Some(rs) = res_slot {
                    self.emit(Op::StoreLocal(rs));
                }
                self.emit(Op::Jump(loop_head));

                let exit_pc = self.code.len();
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
                    let s = self.alloc_anon_local();
                    let c = self.intern_const(Value::Unit);
                    self.emit(Op::LoadConst(c));
                    self.emit(Op::StoreLocal(s));
                    Some(s)
                } else {
                    None
                };

                let loop_head = self.code.len();
                self.loop_stack.push(LoopCtx {
                    continue_target: Some(loop_head),
                    continue_patches: Vec::new(),
                    break_patches: Vec::new(),
                    break_result_slot: res_slot,
                });

                self.compile_block(body, false)?;
                self.emit(Op::Jump(loop_head));

                let exit_pc = self.code.len();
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
                    let c = self.intern_const(Value::Unit);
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
            Stmt::Time { .. } | Stmt::BigO { .. } | Stmt::Plot { .. } => {
                if need_val {
                    let c = self.intern_const(Value::Unit);
                    self.emit(Op::LoadConst(c));
                }
                Some(())
            }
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

    fn compile_assign_pattern(&mut self, pat: &Pattern, fresh_local: bool) -> Option<()> {
        match pat {
            Pattern::Ident(name) => {
                if name == "_" {
                    self.emit(Op::Pop);
                } else {
                    let slot = if fresh_local {
                        self.declare_fresh_local(name)
                    } else {
                        let s = self.declare_or_get_assign_local(name);
                        if self.in_conditional == 0 {
                            self.local_always_init[s] = true;
                        }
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
                self.emit(Op::UnpackTuple(pats.len()));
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
                let field_idx = self.intern_name(field);
                self.emit(Op::FieldSetLocal { slot, field_idx });
                Some(())
            }
            _ => None,
        }
    }

    fn compile_expr(&mut self, expr: &Spanned<Expr>) -> Option<()> {
        match &expr.node {
            Expr::Int(n) => {
                if let Ok(small) = i64::try_from(*n) {
                    self.emit(Op::LoadInt(small));
                } else {
                    let c = self.intern_const(Value::Int(*n));
                    self.emit(Op::LoadConst(c));
                }
                Some(())
            }
            Expr::BigInt(raw) => {
                let b = parse_raw_bigint(raw).ok()?;
                let c = self.intern_const(bigint_to_value(b));
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::Float(x) => {
                let c = self.intern_const(Value::Float(*x));
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::Bool(b) => {
                let c = self.intern_const(Value::Bool(*b));
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::Str(s) => {
                let c = self.intern_const(Value::Str(s.clone()));
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::Bits { raw, width } => {
                let b = parse_raw_bigint(raw).ok()?;
                let val = match width {
                    Some(8) => Value::Int(math::mod_norm(&b, &BigInt::from(256)).to_i128().unwrap_or(0)),
                    Some(w) if *w >= 16 => Value::Bytes(bigint_to_be_bytes_fixed(&b, (*w + 7) / 8)),
                    Some(w) => bigint_to_value(b & ((BigInt::from(1u8) << *w) - 1)),
                    None => bigint_to_value(b),
                };
                let c = self.intern_const(val);
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::HexBytes(bs) => {
                let c = self.intern_const(Value::Bytes(bs.clone()));
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::Ident(name) => {
                if let Some(slot) = self.lookup_local(name) {
                    if self.local_always_init[slot] {
                        self.emit(Op::LoadLocal(slot));
                    } else {
                        let name_idx = self.intern_name(name);
                        self.emit(Op::LoadLocalOrGlobal { slot, name_idx });
                    }
                } else {
                    let name_idx = self.intern_name(name);
                    self.emit(Op::LoadGlobal(name_idx));
                }
                Some(())
            }
            Expr::Unary { op, expr } => {
                self.compile_expr(expr)?;
                match op {
                    UnaryOp::Neg => self.emit(Op::Neg),
                    UnaryOp::BitNot => self.emit(Op::BitNot),
                    UnaryOp::Not => self.emit(Op::Not),
                };
                Some(())
            }
            Expr::Binary { op, lhs, rhs } => {
                if matches!(op, BinOp::And) {
                    self.compile_expr(lhs)?;
                    let jf = self.emit(Op::JumpIfFalseKeep(0));
                    self.compile_expr(rhs)?;
                    let end = self.code.len();
                    self.patch_jump(jf, end);
                    return Some(());
                }
                if matches!(op, BinOp::Or) {
                    self.compile_expr(lhs)?;
                    let jt = self.emit(Op::JumpIfTrueKeep(0));
                    self.compile_expr(rhs)?;
                    let end = self.code.len();
                    self.patch_jump(jt, end);
                    return Some(());
                }
                self.compile_expr(lhs)?;
                self.compile_expr(rhs)?;
                let vm_op = match op {
                    BinOp::Add => Op::Add,
                    BinOp::Sub => Op::Sub,
                    BinOp::Mul => Op::Mul,
                    BinOp::Div => Op::Div,
                    BinOp::Mod => Op::Mod,
                    BinOp::Pow => Op::Pow,
                    BinOp::ClMul => Op::ClMul,
                    BinOp::Xor => Op::BitXor,
                    BinOp::BitAnd => Op::BitAnd,
                    BinOp::BitOr => Op::BitOr,
                    BinOp::Shl => Op::Shl,
                    BinOp::Shr => Op::Shr,
                    BinOp::RotL => Op::RotL,
                    BinOp::RotR => Op::RotR,
                    BinOp::Concat => Op::Concat,
                    BinOp::Inter => Op::Inter,
                    BinOp::Union => Op::Union,
                    BinOp::In => Op::In,
                    BinOp::Implies => Op::Implies,
                    BinOp::Iff => Op::Iff,
                    BinOp::Indist => Op::Indist,
                    BinOp::Tensor | BinOp::After => Op::Tensor,
                    BinOp::Eq => Op::Eq,
                    BinOp::Ne => Op::Ne,
                    BinOp::Lt => Op::Lt,
                    BinOp::Le => Op::Le,
                    BinOp::Gt => Op::Gt,
                    BinOp::Ge => Op::Ge,
                    BinOp::And | BinOp::Or => unreachable!(),
                };
                self.emit(vm_op);
                Some(())
            }
            Expr::Call { callee, using, args } => self.compile_call(callee, using, args),
            Expr::Field { base, field } => {
                self.compile_expr(base)?;
                let field_idx = self.intern_name(field);
                self.emit(Op::FieldGet(field_idx));
                Some(())
            }
            Expr::Index { base, index } => {
                // Fast zero-clone path for `a[i][j]` when `a` is a local
                if let Expr::Index {
                    base: inner_base,
                    index: idx1,
                } = &base.node
                {
                    if let Expr::Ident(name) = &inner_base.node {
                        if let Some(slot) = self.lookup_local(name) {
                            self.compile_expr(idx1)?;
                            self.compile_expr(index)?;
                            self.emit(Op::IndexLocalGet2 { slot });
                            return Some(());
                        }
                    }
                }
                // Fast zero-clone path for `a[i]` when `a` is a local
                if let Expr::Ident(name) = &base.node {
                    if let Some(slot) = self.lookup_local(name) {
                        self.compile_expr(index)?;
                        self.emit(Op::IndexLocalGet { slot });
                        return Some(());
                    }
                }
                self.compile_expr(base)?;
                self.compile_expr(index)?;
                self.emit(Op::IndexGet);
                Some(())
            }
            Expr::Slice { base, start, end } => {
                self.compile_expr(base)?;
                let has_start = if let Some(s) = start {
                    self.compile_expr(s)?;
                    true
                } else {
                    false
                };
                let has_end = if let Some(e) = end {
                    self.compile_expr(e)?;
                    true
                } else {
                    false
                };
                self.emit(Op::Slice { has_start, has_end });
                Some(())
            }
            Expr::Range { start, end, inclusive } => {
                self.compile_expr(start)?;
                self.compile_expr(end)?;
                self.emit(Op::MakeRange {
                    inclusive: *inclusive,
                });
                Some(())
            }
            Expr::Tuple(xs) => {
                for x in xs {
                    self.compile_expr(x)?;
                }
                self.emit(Op::MakeTuple(xs.len()));
                Some(())
            }
            Expr::List(xs) => {
                for x in xs {
                    self.compile_expr(x)?;
                }
                self.emit(Op::MakeList(xs.len()));
                Some(())
            }
            Expr::Set(xs) => {
                for x in xs {
                    self.compile_expr(x)?;
                }
                self.emit(Op::MakeSet(xs.len()));
                Some(())
            }
            Expr::Map(pairs) => {
                for (k, v) in pairs {
                    match &k.node {
                        Expr::Ident(s) => {
                            let c = self.intern_const(Value::Str(s.clone()));
                            self.emit(Op::LoadConst(c));
                        }
                        _ => self.compile_expr(k)?,
                    }
                    self.compile_expr(v)?;
                }
                self.emit(Op::MakeMap(pairs.len()));
                Some(())
            }
            Expr::ListComp {
                elem,
                var,
                iter,
                filter,
            } => self.compile_list_comp(elem, var, iter, filter.as_deref()),
            Expr::Card(inner) => {
                if let Expr::Ident(name) = &inner.node {
                    if let Some(slot) = self.lookup_local(name) {
                        self.emit(Op::LenLocal(slot));
                        return Some(());
                    }
                }
                self.compile_expr(inner)?;
                self.emit(Op::Len);
                Some(())
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                self.compile_expr(cond)?;
                let jf = self.emit(Op::JumpIfFalse(0));
                self.compile_expr(then_expr)?;
                let je = self.emit(Op::Jump(0));
                let else_pc = self.code.len();
                self.patch_jump(jf, else_pc);
                self.compile_expr(else_expr)?;
                let end_pc = self.code.len();
                self.patch_jump(je, end_pc);
                Some(())
            }
            Expr::SetComp { .. }
            | Expr::Lambda { .. }
            | Expr::InlineSample(_)
            | Expr::Prob(_)
            | Expr::Realizes { .. } => None,
        }
    }

    fn compile_call(
        &mut self,
        callee: &Spanned<Expr>,
        using: &[(String, Spanned<Expr>)],
        args: &[CallArg],
    ) -> Option<()> {
        if !using.is_empty() || args.iter().any(|a| a.name.is_some()) {
            return None;
        }
        // Method shortcuts matching eval.rs: `.len()`, `.to_hex()`, `.map(f)`, `.map2d(f)`, `.map_deep(f)`
        if let Expr::Field { base, field } = &callee.node {
            if field == "ThresholdExp" {
                return None;
            }
            if args.is_empty() && matches!(field.as_str(), "len" | "to_hex") {
                self.compile_expr(base)?;
                let field_idx = self.intern_name(field);
                self.emit(Op::FieldGet(field_idx));
                return Some(());
            }
            if args.len() == 1 && matches!(field.as_str(), "map" | "map2d" | "map_deep") {
                self.compile_expr(base)?;
                self.compile_expr(&args[0].value)?;
                let name_idx = self.intern_name(field);
                self.emit(Op::CallMethod1 { name_idx });
                return Some(());
            }
        }
        if let Expr::Ident(name) = &callee.node {
            if self.lookup_local(name).is_none() {
                for a in args {
                    self.compile_expr(&a.value)?;
                }
                let name_idx = self.intern_name(name);
                if let Some(&fn_id) = self.fn_ids.get(name) {
                    self.emit(Op::CallDirect {
                        fn_id,
                        name_idx,
                        argc: args.len(),
                    });
                } else {
                    self.emit(Op::CallGlobal {
                        name_idx,
                        argc: args.len(),
                    });
                }
                return Some(());
            }
        }
        self.compile_expr(callee)?;
        for a in args {
            self.compile_expr(&a.value)?;
        }
        self.emit(Op::CallValue { argc: args.len() });
        Some(())
    }

    fn compile_list_comp(
        &mut self,
        elem: &Spanned<Expr>,
        var: &Pattern,
        iter: &Spanned<Expr>,
        filter: Option<&Spanned<Expr>>,
    ) -> Option<()> {
        let iter_slot = self.alloc_iter();
        let acc_slot = self.alloc_anon_local();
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
        let loop_head = self.code.len();
        let (var_slot, need_unpack) = match var {
            Pattern::Ident(n) if n == "_" => (usize::MAX, false),
            Pattern::Wildcard => (usize::MAX, false),
            Pattern::Ident(n) => (self.declare_fresh_local(n), false),
            Pattern::Tuple(_) => (self.alloc_anon_local(), true),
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
            self.compile_expr(f)?;
            Some(self.emit(Op::JumpIfFalse(0)))
        } else {
            None
        };

        self.compile_expr(elem)?;
        self.emit(Op::ListPush { slot: acc_slot });

        if let Some(sp) = skip_patch {
            let cont_pc = self.code.len();
            self.patch_jump(sp, cont_pc);
        }
        self.emit(Op::Jump(loop_head));

        let exit_pc = self.code.len();
        self.patch_jump(next_pc, exit_pc);
        self.pop_scope();
        self.free_iter();
        self.emit(Op::TakeLocal(acc_slot));
        Some(())
    }
}

pub fn try_compile_fn(
    name: &str,
    def: &FnDef,
    fn_ids: &BTreeMap<String, usize>,
) -> Option<BytecodeChunk> {
    if def.env.is_some() {
        return None;
    }
    if def.params.iter().any(|p| p.default.is_some()) {
        return None;
    }
    let mut c = Compiler::new(fn_ids);
    for p in &def.params {
        c.declare_fresh_local(&p.name);
    }
    c.compile_block(&def.body, true)?;
    c.emit(Op::Return);
    Some(BytecodeChunk {
        name: name.to_string(),
        code: c.code,
        consts: c.consts.into_iter().map(VmVal::from_value).collect(),
        names: c.names,
        num_locals: c.num_locals,
        num_iters: c.max_iters,
        params: def.params.len(),
        param_is_byte: def
            .params
            .iter()
            .map(|p| is_scalar_byte_type(p.ty.as_ref()))
            .collect(),
        ret_is_byte: is_scalar_byte_type(def.ret.as_ref()),
    })
}

#[cold]
#[inline(never)]
fn call_bin_val_fallback(
    stack: &mut Vec<VmVal>,
    lv: VmVal,
    rv: VmVal,
    func: fn(Value, Value) -> Result<Value, crate::eval::ControlFlow>,
) -> Result<(), String> {
    match func(lv.into_value(), rv.into_value()) {
        Ok(v) => {
            stack.push(VmVal::from_value(v));
            Ok(())
        }
        Err(cf) => Err(cf.into_error_string()),
    }
}

#[cold]
#[inline(never)]
fn call_cmp_fallback(
    stack: &mut Vec<VmVal>,
    lv: VmVal,
    rv: VmVal,
    op: BinOp,
) -> Result<(), String> {
    match eval_bin_cmp(op, &lv.into_value(), &rv.into_value()) {
        Ok(v) => {
            stack.push(VmVal::from_value(v));
            Ok(())
        }
        Err(cf) => Err(cf.into_error_string()),
    }
}

#[cold]
#[inline(never)]
fn call_bin_fallback(
    stack: &mut Vec<VmVal>,
    lv: VmVal,
    rv: VmVal,
    func: fn(&Value, &Value) -> Result<Value, crate::eval::ControlFlow>,
) -> Result<(), String> {
    let lv = lv.into_value();
    let rv = rv.into_value();
    match func(&lv, &rv) {
        Ok(v) => {
            stack.push(VmVal::from_value(v));
            Ok(())
        }
        Err(cf) => Err(cf.into_error_string()),
    }
}

#[inline]
fn val_from_index(container: &Value, idx: i128, raw_index: Option<&Value>) -> Result<VmVal, String> {
    match container {
        Value::List(xs) | Value::Tuple(xs) => {
            let i = if idx < 0 {
                (xs.len() as i128 + idx) as usize
            } else {
                idx as usize
            };
            xs.get(i)
                .map(VmVal::from_value_ref)
                .ok_or_else(|| format!("index {idx} out of bounds (len {})", xs.len()))
        }
        Value::Bytes(bs) => {
            let i = if idx < 0 {
                (bs.len() as i128 + idx) as usize
            } else {
                idx as usize
            };
            bs.get(i)
                .map(|b| VmVal::Byte(*b))
                .ok_or_else(|| format!("byte index {idx} out of bounds (len {})", bs.len()))
        }
        Value::Matrix {
            rows, cols, data, ..
        } => {
            let i = if idx < 0 {
                (*rows as i128 + idx) as usize
            } else {
                idx as usize
            };
            if i >= *rows {
                return Err(format!("matrix row index {idx} out of bounds (rows {})", *rows));
            }
            Ok(VmVal::Boxed(Box::new(Value::List(
                data[i * *cols..(i + 1) * *cols].to_vec(),
            ))))
        }
        Value::Str(s) => {
            let chars: Vec<char> = s.chars().collect();
            let i = if idx < 0 {
                (chars.len() as i128 + idx) as usize
            } else {
                idx as usize
            };
            chars
                .get(i)
                .map(|c| VmVal::Boxed(Box::new(Value::Str(c.to_string()))))
                .ok_or_else(|| format!("string index {idx} out of bounds"))
        }
        Value::Map(m) => {
            let k = match raw_index {
                Some(Value::Str(s)) => s.clone(),
                Some(other) => other.to_display_string(),
                None => idx.to_string(),
            };
            m.get(&k)
                .map(VmVal::from_value_ref)
                .ok_or_else(|| format!("map key '{k}' not found"))
        }
        Value::Int(n) => Ok(VmVal::Int((n >> (idx.max(0) as u32)) & 1)),
        other => Err(format!("cannot index into {}", other.type_name())),
    }
}

#[inline]
fn lookup_global_in_session(session: &EvalSession, name: &str) -> Option<Value> {
    for u in session.using_stack.iter().rev() {
        if let Some(v) = u.get(name) {
            return Some(v.clone());
        }
    }
    session.scopes.first().and_then(|s| s.get(name).cloned())
}

#[inline]
fn using_overrides_name(session: &EvalSession, name: &str) -> bool {
    for u in session.using_stack.iter().rev() {
        if u.contains_key(name) {
            return true;
        }
    }
    false
}

pub fn exec_vm(
    session: &mut EvalSession,
    entry_fn_id: usize,
    args: &[Value],
) -> Result<Value, String> {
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

    let max_steps = session.opts.max_steps;
    let mut steps = session.step_budget_used + 1;
    let mut ops_added: u64 = 1;
    if steps > max_steps {
        session.op_count += ops_added;
        session.step_budget_used = steps;
        return Err(format!("step limit exceeded ({max_steps} steps)"));
    }

    let mut stack: Vec<VmVal> = Vec::with_capacity(64);
    let mut locals: Vec<VmVal> = Vec::with_capacity(256);
    let mut iters: Vec<IterState> = Vec::with_capacity(32);
    let mut frames: Vec<Frame> = Vec::with_capacity(32);

    let mut cur_id = entry_fn_id;
    let mut cur_chunk: &BytecodeChunk = entry_chunk.as_ref();
    let mut pc: usize = 0;
    let mut local_base: usize = 0;
    let mut iter_base: usize = 0;

    locals.resize(cur_chunk.num_locals, VmVal::Uninit);
    for (i, a) in args.iter().take(cur_chunk.params).enumerate() {
        let mut v = VmVal::from_value_ref(a);
        if cur_chunk.param_is_byte.get(i).copied().unwrap_or(false) {
            match v.as_u8() {
                Ok(b) => v = VmVal::Byte(b),
                Err(e) => {
                    session.op_count += ops_added;
                    session.step_budget_used = steps;
                    return Err(e);
                }
            }
        }
        locals[i] = v;
    }
    for i in args.len()..cur_chunk.params {
        locals[i] = VmVal::Unit;
    }
    iters.resize_with(cur_chunk.num_iters, || IterState::Empty);

    macro_rules! flush_budget {
        () => {
            session.op_count += ops_added;
            session.step_budget_used = steps;
            ops_added = 0;
        };
    }

    macro_rules! reload_budget {
        () => {
            steps = session.step_budget_used;
        };
    }

    macro_rules! bail_err {
        ($msg:expr) => {{
            session.op_count += ops_added;
            session.step_budget_used = steps;
            return Err($msg);
        }};
    }

    macro_rules! tick_step {
        () => {
            ops_added += 1;
            steps += 1;
            if steps > max_steps {
                bail_err!(format!("step limit exceeded ({max_steps} steps)"));
            }
        };
    }

    macro_rules! pop_stack {
        () => {
            match stack.pop() {
                Some(v) => v,
                None => bail_err!("VM stack underflow".to_string()),
            }
        };
    }

    macro_rules! bin_op_fallback {
        ($lv:expr, $rv:expr, $func:ident) => {{
            if let Err(msg) = call_bin_fallback(&mut stack, $lv, $rv, $func) {
                bail_err!(msg);
            }
        }};
    }

    macro_rules! int_bin_op_in_place {
        ($op_expr:expr, $fallback:ident) => {{
            let len = stack.len();
            if len < 2 {
                bail_err!("VM stack underflow".to_string());
            }
            let res = match (&stack[len - 2], &stack[len - 1]) {
                (VmVal::Int(a), VmVal::Int(b)) => $op_expr(*a, *b),
                _ => None,
            };
            if let Some(r) = res {
                stack[len - 2] = VmVal::Int(r);
                stack.truncate(len - 1);
            } else {
                let rv = stack.pop().unwrap();
                let lv = stack.pop().unwrap();
                if let Err(msg) = call_bin_fallback(&mut stack, lv, rv, $fallback) {
                    bail_err!(msg);
                }
            }
            pc += 1;
        }};
    }

    macro_rules! int_cmp_op_in_place {
        ($cmp:tt, $bin_op:expr) => {{
            let len = stack.len();
            if len < 2 {
                bail_err!("VM stack underflow".to_string());
            }
            let fast = match (&stack[len - 2], &stack[len - 1]) {
                (VmVal::Int(a), VmVal::Int(b)) => Some(a $cmp b),
                _ => None,
            };
            if let Some(res) = fast {
                stack[len - 2] = VmVal::Bool(res);
                stack.truncate(len - 1);
            } else {
                let rv = stack.pop().unwrap();
                let lv = stack.pop().unwrap();
                if let Err(msg) = call_cmp_fallback(&mut stack, lv, rv, $bin_op) {
                    bail_err!(msg);
                }
            }
            pc += 1;
        }};
    }

    loop {
        let op = &cur_chunk.code[pc];
        let next_pc = pc + 1;
        match op {
            Op::LoadInt(n) => {
                stack.push(VmVal::Int(*n as i128));
                pc = next_pc;
            }
            Op::LoadConst(idx) => {
                stack.push(cur_chunk.consts[*idx].clone());
                pc = next_pc;
            }
            Op::LoadLocal(slot) => {
                let v = match &locals[local_base + *slot] {
                    VmVal::Int(n) => VmVal::Int(*n),
                    VmVal::Byte(b) => VmVal::Byte(*b),
                    VmVal::Bool(b) => VmVal::Bool(*b),
                    VmVal::Unit => VmVal::Unit,
                    VmVal::Uninit => bail_err!(format!("undefined local variable at slot {slot}")),
                    VmVal::Boxed(b) => VmVal::Boxed(b.clone()),
                };
                stack.push(v);
                pc = next_pc;
            }
            Op::LoadLocalOrGlobal { slot, name_idx } => {
                let v = match &locals[local_base + *slot] {
                    VmVal::Int(n) => VmVal::Int(*n),
                    VmVal::Byte(b) => VmVal::Byte(*b),
                    VmVal::Bool(b) => VmVal::Bool(*b),
                    VmVal::Unit => VmVal::Unit,
                    VmVal::Boxed(b) => VmVal::Boxed(b.clone()),
                    VmVal::Uninit => {
                        let name = &cur_chunk.names[*name_idx];
                        match lookup_global_in_session(session, name) {
                            Some(gv) => VmVal::from_value(gv),
                            None => bail_err!(format!("undefined identifier: {name}")),
                        }
                    }
                };
                stack.push(v);
                pc = next_pc;
            }
            Op::StoreLocal(slot) => {
                let v = pop_stack!();
                let dst = &mut locals[local_base + *slot];
                match (&mut *dst, v) {
                    (VmVal::Int(d), VmVal::Int(s)) => *d = s,
                    (VmVal::Byte(d), VmVal::Byte(s)) => *d = s,
                    (VmVal::Bool(d), VmVal::Bool(s)) => *d = s,
                    (d, val) => *d = val,
                }
                pc = next_pc;
            }
            Op::TakeLocal(slot) => {
                let v = std::mem::replace(&mut locals[local_base + *slot], VmVal::Unit);
                stack.push(v);
                pc = next_pc;
            }
            Op::LoadGlobal(name_idx) => {
                let name = &cur_chunk.names[*name_idx];
                match lookup_global_in_session(session, name) {
                    Some(v) => stack.push(VmVal::from_value(v)),
                    None => bail_err!(format!("undefined identifier: {name}")),
                }
                pc = next_pc;
            }
            Op::Pop => {
                stack.pop();
                pc = next_pc;
            }
            Op::Dup => {
                if let Some(v) = stack.last().cloned() {
                    stack.push(v);
                } else {
                    bail_err!("VM stack underflow on Dup".to_string());
                }
                pc = next_pc;
            }
            Op::Add => int_bin_op_in_place!(|a: i128, b: i128| a.checked_add(b), eval_bin_add),
            Op::Sub => int_bin_op_in_place!(|a: i128, b: i128| a.checked_sub(b), eval_bin_sub),
            Op::Mul => int_bin_op_in_place!(|a: i128, b: i128| a.checked_mul(b), eval_bin_mul),
            Op::Div => int_bin_op_in_place!(|a: i128, b: i128| if b == 0 { None } else { a.checked_div(b) }, eval_bin_div),
            Op::Mod => int_bin_op_in_place!(|a: i128, b: i128| if b == 0 { None } else if a == i128::MIN && b == -1 { Some(0) } else { Some(a.rem_euclid(b)) }, eval_bin_mod),
            Op::Pow => {
                let rv = pop_stack!();
                let lv = pop_stack!();
                bin_op_fallback!(lv, rv, eval_bin_pow);
                pc = next_pc;
            }
            Op::ClMul => {
                let rv = pop_stack!();
                let lv = pop_stack!();
                bin_op_fallback!(lv, rv, eval_bin_clmul);
                pc = next_pc;
            }
            Op::BitXor => {
                let len = stack.len();
                if len < 2 {
                    bail_err!("VM stack underflow".to_string());
                }
                let fast = match (&stack[len - 2], &stack[len - 1]) {
                    (VmVal::Int(a), VmVal::Int(b)) => Some(VmVal::Int(*a ^ *b)),
                    (VmVal::Byte(a), VmVal::Byte(b)) => Some(VmVal::Byte(*a ^ *b)),
                    (VmVal::Byte(a), VmVal::Int(b)) => Some(VmVal::Byte(*a ^ ((*b & 0xFF) as u8))),
                    (VmVal::Int(a), VmVal::Byte(b)) => Some(VmVal::Byte(((*a & 0xFF) as u8) ^ *b)),
                    (VmVal::Bool(a), VmVal::Bool(b)) => Some(VmVal::Bool(*a ^ *b)),
                    _ => None,
                };
                if let Some(r) = fast {
                    stack[len - 2] = r;
                    stack.truncate(len - 1);
                } else {
                    let rv = stack.pop().unwrap();
                    let lv = stack.pop().unwrap();
                    if let Err(msg) = call_bin_fallback(&mut stack, lv, rv, eval_bin_xor) {
                        bail_err!(msg);
                    }
                }
                pc = next_pc;
            }
            Op::BitAnd => {
                let len = stack.len();
                if len < 2 {
                    bail_err!("VM stack underflow".to_string());
                }
                let fast = match (&stack[len - 2], &stack[len - 1]) {
                    (VmVal::Int(a), VmVal::Int(b)) => Some(VmVal::Int(*a & *b)),
                    (VmVal::Byte(a), VmVal::Byte(b)) => Some(VmVal::Byte(*a & *b)),
                    (VmVal::Byte(a), VmVal::Int(b)) => Some(VmVal::Byte(*a & ((*b & 0xFF) as u8))),
                    (VmVal::Int(a), VmVal::Byte(b)) => Some(VmVal::Byte(((*a & 0xFF) as u8) & *b)),
                    _ => None,
                };
                if let Some(r) = fast {
                    stack[len - 2] = r;
                    stack.truncate(len - 1);
                } else {
                    let rv = stack.pop().unwrap();
                    let lv = stack.pop().unwrap();
                    if let Err(msg) = call_bin_fallback(&mut stack, lv, rv, eval_bin_bitand) {
                        bail_err!(msg);
                    }
                }
                pc = next_pc;
            }
            Op::BitOr => {
                let len = stack.len();
                if len < 2 {
                    bail_err!("VM stack underflow".to_string());
                }
                let fast = match (&stack[len - 2], &stack[len - 1]) {
                    (VmVal::Int(a), VmVal::Int(b)) => Some(VmVal::Int(*a | *b)),
                    (VmVal::Byte(a), VmVal::Byte(b)) => Some(VmVal::Byte(*a | *b)),
                    (VmVal::Byte(a), VmVal::Int(b)) => Some(VmVal::Byte(*a | ((*b & 0xFF) as u8))),
                    (VmVal::Int(a), VmVal::Byte(b)) => Some(VmVal::Byte(((*a & 0xFF) as u8) | *b)),
                    _ => None,
                };
                if let Some(r) = fast {
                    stack[len - 2] = r;
                    stack.truncate(len - 1);
                } else {
                    let rv = stack.pop().unwrap();
                    let lv = stack.pop().unwrap();
                    if let Err(msg) = call_bin_fallback(&mut stack, lv, rv, eval_bin_bitor) {
                        bail_err!(msg);
                    }
                }
                pc = next_pc;
            }
            Op::Shl => {
                let len = stack.len();
                if len < 2 {
                    bail_err!("VM stack underflow".to_string());
                }
                let fast = match (&stack[len - 2], &stack[len - 1]) {
                    (VmVal::Int(a), VmVal::Int(b)) => Some(VmVal::Int(*a << (*b as usize).min(127))),
                    (VmVal::Byte(a), VmVal::Int(b)) => {
                        let s = *b as usize;
                        Some(VmVal::Byte(if s >= 8 { 0 } else { *a << s }))
                    }
                    (VmVal::Byte(a), VmVal::Byte(b)) => {
                        let s = *b as usize;
                        Some(VmVal::Byte(if s >= 8 { 0 } else { *a << s }))
                    }
                    _ => None,
                };
                if let Some(r) = fast {
                    stack[len - 2] = r;
                    stack.truncate(len - 1);
                } else {
                    let rv = stack.pop().unwrap();
                    let lv = stack.pop().unwrap();
                    if let Err(msg) = call_bin_val_fallback(&mut stack, lv, rv, eval_bin_shl) {
                        bail_err!(msg);
                    }
                }
                pc = next_pc;
            }
            Op::Shr => {
                let len = stack.len();
                if len < 2 {
                    bail_err!("VM stack underflow".to_string());
                }
                let fast = match (&stack[len - 2], &stack[len - 1]) {
                    (VmVal::Int(a), VmVal::Int(b)) => Some(VmVal::Int(*a >> (*b as usize).min(127))),
                    (VmVal::Byte(a), VmVal::Int(b)) => {
                        let s = *b as usize;
                        Some(VmVal::Byte(if s >= 8 { 0 } else { *a >> s }))
                    }
                    (VmVal::Byte(a), VmVal::Byte(b)) => {
                        let s = *b as usize;
                        Some(VmVal::Byte(if s >= 8 { 0 } else { *a >> s }))
                    }
                    _ => None,
                };
                if let Some(r) = fast {
                    stack[len - 2] = r;
                    stack.truncate(len - 1);
                } else {
                    let rv = stack.pop().unwrap();
                    let lv = stack.pop().unwrap();
                    if let Err(msg) = call_bin_val_fallback(&mut stack, lv, rv, eval_bin_shr) {
                        bail_err!(msg);
                    }
                }
                pc = next_pc;
            }
            Op::RotL => {
                let rv = pop_stack!();
                let lv = pop_stack!();
                if let (VmVal::Byte(a), VmVal::Int(b)) = (&lv, &rv) {
                    stack.push(VmVal::Byte(a.rotate_left(b.rem_euclid(8) as u32)));
                } else if let (VmVal::Int(a), VmVal::Int(b)) = (&lv, &rv) {
                    let s = b.rem_euclid(64) as u32;
                    stack.push(VmVal::Int(((*a as u64).rotate_left(s)) as i128));
                } else if let Err(msg) = call_bin_val_fallback(&mut stack, lv, rv, eval_bin_rotl) {
                    bail_err!(msg);
                }
                pc = next_pc;
            }
            Op::RotR => {
                let rv = pop_stack!();
                let lv = pop_stack!();
                if let (VmVal::Byte(a), VmVal::Int(b)) = (&lv, &rv) {
                    stack.push(VmVal::Byte(a.rotate_right(b.rem_euclid(8) as u32)));
                } else if let (VmVal::Int(a), VmVal::Int(b)) = (&lv, &rv) {
                    let s = b.rem_euclid(64) as u32;
                    stack.push(VmVal::Int(((*a as u64).rotate_right(s)) as i128));
                } else if let Err(msg) = call_bin_val_fallback(&mut stack, lv, rv, eval_bin_rotr) {
                    bail_err!(msg);
                }
                pc = next_pc;
            }
            Op::Concat => {
                let rv = pop_stack!();
                let lv = pop_stack!();
                bin_op_fallback!(lv, rv, eval_bin_concat);
                pc = next_pc;
            }
            Op::Inter => {
                let rv = pop_stack!();
                let lv = pop_stack!();
                bin_op_fallback!(lv, rv, eval_bin_inter);
                pc = next_pc;
            }
            Op::Union => {
                let rv = pop_stack!();
                let lv = pop_stack!();
                bin_op_fallback!(lv, rv, eval_bin_union);
                pc = next_pc;
            }
            Op::In => {
                let rv = pop_stack!();
                let lv = pop_stack!();
                bin_op_fallback!(lv, rv, eval_bin_in);
                pc = next_pc;
            }
            Op::Implies => {
                let rv = pop_stack!();
                let lv = pop_stack!();
                let l = match lv.as_bool() {
                    Ok(b) => b,
                    Err(e) => bail_err!(e),
                };
                let r = match rv.as_bool() {
                    Ok(b) => b,
                    Err(e) => bail_err!(e),
                };
                stack.push(VmVal::Bool(!l || r));
                pc = next_pc;
            }
            Op::Iff => {
                let rv = pop_stack!();
                let lv = pop_stack!();
                let l = match lv.as_bool() {
                    Ok(b) => b,
                    Err(e) => bail_err!(e),
                };
                let r = match rv.as_bool() {
                    Ok(b) => b,
                    Err(e) => bail_err!(e),
                };
                stack.push(VmVal::Bool(l == r));
                pc = next_pc;
            }
            Op::Indist => {
                let rv = pop_stack!();
                let lv = pop_stack!();
                let eq = match (&lv, &rv) {
                    (VmVal::Int(a), VmVal::Int(b)) => a == b,
                    (VmVal::Bool(a), VmVal::Bool(b)) => a == b,
                    _ => values_equal(&lv.into_value(), &rv.into_value()),
                };
                stack.push(VmVal::Bool(eq));
                pc = next_pc;
            }
            Op::Tensor => {
                let rv = pop_stack!();
                let lv = pop_stack!();
                stack.push(VmVal::Boxed(Box::new(Value::Tuple(vec![
                    lv.into_value(),
                    rv.into_value(),
                ]))));
                pc = next_pc;
            }
            Op::Neg => {
                let v = pop_stack!();
                match v {
                    VmVal::Int(n) => stack.push(VmVal::Int(-n)),
                    VmVal::Byte(b) => stack.push(VmVal::Int(-(b as i128))),
                    other => match eval_unary_neg(other.into_value()) {
                        Ok(r) => stack.push(VmVal::from_value(r)),
                        Err(cf) => bail_err!(cf.into_error_string()),
                    },
                }
                pc = next_pc;
            }
            Op::BitNot => {
                let v = pop_stack!();
                match v {
                    VmVal::Int(n) => stack.push(VmVal::Int(!n)),
                    VmVal::Byte(b) => stack.push(VmVal::Byte(!b)),
                    other => match eval_unary_bitnot(other.into_value()) {
                        Ok(r) => stack.push(VmVal::from_value(r)),
                        Err(cf) => bail_err!(cf.into_error_string()),
                    },
                }
                pc = next_pc;
            }
            Op::Not => {
                let v = pop_stack!();
                match v.as_bool() {
                    Ok(b) => stack.push(VmVal::Bool(!b)),
                    Err(e) => bail_err!(e),
                }
                pc = next_pc;
            }
            Op::Eq => {
                let len = stack.len();
                if len < 2 {
                    bail_err!("VM stack underflow".to_string());
                }
                let fast = match (&stack[len - 2], &stack[len - 1]) {
                    (VmVal::Int(a), VmVal::Int(b)) => Some(a == b),
                    (VmVal::Byte(a), VmVal::Byte(b)) => Some(a == b),
                    (VmVal::Byte(a), VmVal::Int(b)) => Some((*a as i128) == *b),
                    (VmVal::Int(a), VmVal::Byte(b)) => Some(*a == (*b as i128)),
                    (VmVal::Bool(a), VmVal::Bool(b)) => Some(a == b),
                    (VmVal::Unit, VmVal::Unit) => Some(true),
                    _ => None,
                };
                if let Some(eq) = fast {
                    stack[len - 2] = VmVal::Bool(eq);
                    stack.truncate(len - 1);
                } else {
                    let rv = stack.pop().unwrap();
                    let lv = stack.pop().unwrap();
                    let eq = values_equal(&lv.into_value(), &rv.into_value());
                    stack.push(VmVal::Bool(eq));
                }
                pc = next_pc;
            }
            Op::Ne => {
                let len = stack.len();
                if len < 2 {
                    bail_err!("VM stack underflow".to_string());
                }
                let fast = match (&stack[len - 2], &stack[len - 1]) {
                    (VmVal::Int(a), VmVal::Int(b)) => Some(a != b),
                    (VmVal::Byte(a), VmVal::Byte(b)) => Some(a != b),
                    (VmVal::Byte(a), VmVal::Int(b)) => Some((*a as i128) != *b),
                    (VmVal::Int(a), VmVal::Byte(b)) => Some(*a != (*b as i128)),
                    (VmVal::Bool(a), VmVal::Bool(b)) => Some(a != b),
                    (VmVal::Unit, VmVal::Unit) => Some(false),
                    _ => None,
                };
                if let Some(ne) = fast {
                    stack[len - 2] = VmVal::Bool(ne);
                    stack.truncate(len - 1);
                } else {
                    let rv = stack.pop().unwrap();
                    let lv = stack.pop().unwrap();
                    let eq = values_equal(&lv.into_value(), &rv.into_value());
                    stack.push(VmVal::Bool(!eq));
                }
                pc = next_pc;
            }
            Op::Lt => int_cmp_op_in_place!(<, BinOp::Lt),
            Op::Le => int_cmp_op_in_place!(<=, BinOp::Le),
            Op::Gt => int_cmp_op_in_place!(>, BinOp::Gt),
            Op::Ge => int_cmp_op_in_place!(>=, BinOp::Ge),
            Op::Jump(target) => {
                if *target <= pc {
                    tick_step!();
                }
                pc = *target;
            }
            Op::JumpIfFalse(target) => {
                let cond = pop_stack!();
                let ok = match cond.as_bool() {
                    Ok(b) => b,
                    Err(e) => bail_err!(e),
                };
                if !ok {
                    pc = *target;
                } else {
                    pc = next_pc;
                }
            }
            Op::JumpIfFalseKeep(target) => {
                let cond = pop_stack!();
                let ok = match cond.as_bool() {
                    Ok(b) => b,
                    Err(e) => bail_err!(e),
                };
                if !ok {
                    stack.push(VmVal::Bool(false));
                    pc = *target;
                } else {
                    pc = next_pc;
                }
            }
            Op::JumpIfTrueKeep(target) => {
                let cond = pop_stack!();
                let ok = match cond.as_bool() {
                    Ok(b) => b,
                    Err(e) => bail_err!(e),
                };
                if ok {
                    stack.push(VmVal::Bool(true));
                    pc = *target;
                } else {
                    pc = next_pc;
                }
            }
            Op::ForRangeInit {
                iter_slot,
                inclusive,
            } => {
                let end = pop_stack!();
                let start = pop_stack!();
                let s = match start.as_i128() {
                    Ok(n) => n,
                    Err(e) => bail_err!(e),
                };
                let e = match end.as_i128() {
                    Ok(n) => n,
                    Err(e) => bail_err!(e),
                };
                iters[iter_base + *iter_slot] = IterState::Range {
                    cur: s,
                    end: e,
                    inclusive: *inclusive,
                };
                pc = next_pc;
            }
            Op::ForRangeNext {
                iter_slot,
                var_slot,
                exit_pc,
            } => {
                let go = match &mut iters[iter_base + *iter_slot] {
                    IterState::Range {
                        cur,
                        end,
                        inclusive,
                    } => {
                        let ok = if *inclusive { *cur <= *end } else { *cur < *end };
                        if ok {
                            let val = *cur;
                            *cur = cur.saturating_add(1);
                            if *var_slot != usize::MAX {
                                locals[local_base + *var_slot] = VmVal::Int(val);
                            }
                            true
                        } else {
                            false
                        }
                    }
                    _ => bail_err!("invalid range iterator state".to_string()),
                };
                if go {
                    tick_step!();
                    pc = next_pc;
                } else {
                    pc = *exit_pc;
                }
            }
            Op::ForIterInit { iter_slot } => {
                let val = pop_stack!().into_value();
                let items = if dist::is_range_value(&val) {
                    match dist::range_to_vec(&val) {
                        Ok(v) => v,
                        Err(e) => bail_err!(e),
                    }
                } else {
                    match val {
                        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => xs,
                        Value::Bytes(bs) => bs.into_iter().map(Value::Byte).collect(),
                        Value::Matrix {
                            rows, cols, data, ..
                        } => {
                            let mut out = Vec::with_capacity(rows);
                            for r in 0..rows {
                                out.push(Value::List(data[r * cols..(r + 1) * cols].to_vec()));
                            }
                            out
                        }
                        Value::Str(s) => s.chars().map(|c| Value::Str(c.to_string())).collect(),
                        other => bail_err!(format!(
                            "value of type {} is not iterable",
                            other.type_name()
                        )),
                    }
                };
                iters[iter_base + *iter_slot] = IterState::Items { items, idx: 0 };
                pc = next_pc;
            }
            Op::ForIterNext {
                iter_slot,
                var_slot,
                exit_pc,
            } => {
                let next_val = match &mut iters[iter_base + *iter_slot] {
                    IterState::Items { items, idx } => {
                        if *idx < items.len() {
                            let v = VmVal::from_value_ref(&items[*idx]);
                            *idx += 1;
                            Some(v)
                        } else {
                            None
                        }
                    }
                    _ => bail_err!("invalid iterable iterator state".to_string()),
                };
                if let Some(v) = next_val {
                    tick_step!();
                    if *var_slot != usize::MAX {
                        locals[local_base + *var_slot] = v;
                    }
                    pc = next_pc;
                } else {
                    pc = *exit_pc;
                }
            }
            Op::MakeList(n) => {
                let start = stack.len().saturating_sub(*n);
                let out: Vec<Value> = stack.drain(start..).map(VmVal::into_value).collect();
                stack.push(VmVal::Boxed(Box::new(Value::List(out))));
                pc = next_pc;
            }
            Op::MakeTuple(n) => {
                let start = stack.len().saturating_sub(*n);
                let out: Vec<Value> = stack.drain(start..).map(VmVal::into_value).collect();
                stack.push(VmVal::Boxed(Box::new(Value::Tuple(out))));
                pc = next_pc;
            }
            Op::MakeSet(n) => {
                let start = stack.len().saturating_sub(*n);
                let out: Vec<Value> = stack.drain(start..).map(VmVal::into_value).collect();
                stack.push(VmVal::Boxed(Box::new(Value::Set(set_dedup(out)))));
                pc = next_pc;
            }
            Op::MakeMap(n) => {
                let start = stack.len().saturating_sub(*n * 2);
                let mut m = BTreeMap::new();
                {
                    let mut drained = stack.drain(start..);
                    while let (Some(k), Some(v)) = (drained.next(), drained.next()) {
                        let kv = match k.into_value() {
                            Value::Str(s) => s,
                            other => other.to_display_string(),
                        };
                        m.insert(kv, v.into_value());
                    }
                }
                stack.push(VmVal::Boxed(Box::new(Value::Map(m))));
                pc = next_pc;
            }
            Op::MakeRange { inclusive } => {
                let end = pop_stack!();
                let start = pop_stack!();
                let s = match start.as_i128() {
                    Ok(n) => n,
                    Err(e) => bail_err!(e),
                };
                let e = match end.as_i128() {
                    Ok(n) => n,
                    Err(e) => bail_err!(e),
                };
                stack.push(VmVal::Boxed(Box::new(dist::make_range_value(
                    s, e, *inclusive,
                ))));
                pc = next_pc;
            }
            Op::ListNewCap { slot, cap } => {
                locals[local_base + *slot] =
                    VmVal::Boxed(Box::new(Value::List(Vec::with_capacity(*cap))));
                pc = next_pc;
            }
            Op::ListNewRangeCap { slot, iter_slot } => {
                let cap = match &iters[iter_base + *iter_slot] {
                    IterState::Range {
                        cur,
                        end,
                        inclusive,
                    } => {
                        let span = end.saturating_sub(*cur);
                        let count = if *inclusive {
                            span.saturating_add(1)
                        } else {
                            span
                        };
                        count.max(0).min(1_048_576) as usize
                    }
                    _ => 0,
                };
                locals[local_base + *slot] =
                    VmVal::Boxed(Box::new(Value::List(Vec::with_capacity(cap))));
                pc = next_pc;
            }
            Op::ListPush { slot } => {
                let val = pop_stack!().into_value();
                match &mut locals[local_base + *slot] {
                    VmVal::Boxed(b) => match b.as_mut() {
                        Value::List(xs) => xs.push(val),
                        _ => bail_err!("ListPush target is not a List".to_string()),
                    },
                    _ => bail_err!("ListPush target is not a List".to_string()),
                }
                pc = next_pc;
            }
            Op::IndexGet => {
                let iv = pop_stack!();
                let bv = pop_stack!().into_value();
                if stdlib::is_domain(&bv) {
                    let len = match iv.as_i128() {
                        Ok(n) => n as usize,
                        Err(e) => bail_err!(e),
                    };
                    stack.push(VmVal::Boxed(Box::new(stdlib::make_array_domain(bv, len))));
                } else {
                    match (&bv, &iv) {
                        (Value::Map(_), _) => {
                            let ival = iv.into_value();
                            match val_from_index(&bv, 0, Some(&ival)) {
                                Ok(v) => stack.push(v),
                                Err(e) => bail_err!(e),
                            }
                        }
                        _ => {
                            let idx = match iv.as_i128() {
                                Ok(n) => n,
                                Err(e) => bail_err!(e),
                            };
                            match val_from_index(&bv, idx, None) {
                                Ok(v) => stack.push(v),
                                Err(e) => bail_err!(e),
                            }
                        }
                    }
                }
                pc = next_pc;
            }
            Op::IndexLocalGet { slot } => {
                let iv = pop_stack!();
                let res = match &locals[local_base + *slot] {
                    VmVal::Int(n) => match iv.as_i128() {
                        Ok(idx) => Ok(VmVal::Int((n >> (idx.max(0) as u32)) & 1)),
                        Err(e) => Err(e),
                    },
                    VmVal::Boxed(b) => {
                        let container = b.as_ref();
                        if stdlib::is_domain(container) {
                            iv.as_i128()
                                .map(|len| VmVal::Boxed(Box::new(stdlib::make_array_domain(container.clone(), len as usize))))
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
                    Ok(v) => stack.push(v),
                    Err(e) => bail_err!(e),
                }
                pc = next_pc;
            }
            Op::IndexLocalGet2 { slot } => {
                let iv2 = pop_stack!();
                let iv1 = pop_stack!();
                let idx1 = match iv1.as_i128() {
                    Ok(n) => n,
                    Err(e) => bail_err!(e),
                };
                let idx2 = match iv2.as_i128() {
                    Ok(n) => n,
                    Err(e) => bail_err!(e),
                };
                let res = match &locals[local_base + *slot] {
                    VmVal::Boxed(b) => match b.as_ref() {
                        Value::List(rows) | Value::Tuple(rows) => {
                            let i1 = if idx1 < 0 {
                                (rows.len() as i128 + idx1) as usize
                            } else {
                                idx1 as usize
                            };
                            match rows.get(i1) {
                                Some(row) => val_from_index(row, idx2, None),
                                None => Err(format!(
                                    "index {idx1} out of bounds (len {})",
                                    rows.len()
                                )),
                            }
                        }
                        other => val_from_index(other, idx1, None).and_then(|inner| {
                            let inner_v = inner.into_value();
                            val_from_index(&inner_v, idx2, None)
                        }),
                    },
                    other => Err(format!("cannot index into {}", other.type_name())),
                };
                match res {
                    Ok(v) => stack.push(v),
                    Err(e) => bail_err!(e),
                }
                pc = next_pc;
            }
            Op::IndexSetLocal { slot } => {
                let iv = pop_stack!();
                let val = pop_stack!().into_value();
                let idx = match iv.as_i128() {
                    Ok(n) => n,
                    Err(e) => bail_err!(e),
                };
                let target = &mut locals[local_base + *slot];
                match target {
                    VmVal::Boxed(b) => match b.as_mut() {
                        Value::List(xs) => {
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
                                bail_err!(format!(
                                    "list index {idx} out of bounds (len {})",
                                    xs.len()
                                ));
                            }
                        }
                        Value::Bytes(bs) => {
                            let i = if idx < 0 {
                                (bs.len() as i128 + idx) as usize
                            } else {
                                idx as usize
                            };
                            let byte_v = match val.as_u8() {
                                Ok(b) => b,
                                Err(e) => bail_err!(e),
                            };
                            if i < bs.len() {
                                bs[i] = byte_v;
                            } else if i == bs.len() {
                                bs.push(byte_v);
                            } else {
                                bail_err!(format!("bytes index {idx} out of bounds"));
                            }
                        }
                        Value::Matrix {
                            field,
                            rows,
                            cols,
                            data,
                        } => {
                            let i = if idx < 0 {
                                (*rows as i128 + idx) as usize
                            } else {
                                idx as usize
                            };
                            if i >= *rows {
                                bail_err!(format!("matrix row index {idx} out of bounds"));
                            }
                            let new_row = match val {
                                Value::List(xs) if xs.len() == *cols => xs,
                                Value::Bytes(bs) if bs.len() == *cols => {
                                    bs.into_iter().map(Value::Byte).collect()
                                }
                                other => bail_err!(format!(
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
                            bail_err!(format!("cannot index-assign into {}", other.type_name()));
                        }
                    },
                    other => {
                        bail_err!(format!("cannot index-assign into {}", other.type_name()));
                    }
                }
                pc = next_pc;
            }
            Op::IndexSet2Local { slot } => {
                let iv2 = pop_stack!();
                let iv1 = pop_stack!();
                let val = pop_stack!().into_value();
                let idx1 = match iv1.as_i128() {
                    Ok(n) => n,
                    Err(e) => bail_err!(e),
                };
                let idx2 = match iv2.as_i128() {
                    Ok(n) => n,
                    Err(e) => bail_err!(e),
                };
                let target = &mut locals[local_base + *slot];
                match target {
                    VmVal::Boxed(b) => match b.as_mut() {
                        Value::List(rows) => {
                            let i1 = if idx1 < 0 {
                                (rows.len() as i128 + idx1) as usize
                            } else {
                                idx1 as usize
                            };
                            let Some(row) = rows.get_mut(i1) else {
                                bail_err!(format!("list index {idx1} out of bounds (len {})", rows.len()));
                            };
                            match row {
                                Value::List(xs) => {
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
                                        bail_err!(format!("list index {idx2} out of bounds (len {})", xs.len()));
                                    }
                                }
                                Value::Bytes(bs) => {
                                    let i2 = if idx2 < 0 {
                                        (bs.len() as i128 + idx2) as usize
                                    } else {
                                        idx2 as usize
                                    };
                                    let byte_v = match val.as_u8() {
                                        Ok(bv) => bv,
                                        Err(e) => bail_err!(e),
                                    };
                                    if i2 < bs.len() {
                                        bs[i2] = byte_v;
                                    } else if i2 == bs.len() {
                                        bs.push(byte_v);
                                    } else {
                                        bail_err!(format!("bytes index {idx2} out of bounds"));
                                    }
                                }
                                other => bail_err!(format!(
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
                                bail_err!(format!(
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
                        other => bail_err!(format!("cannot index-assign into {}", other.type_name())),
                    },
                    other => bail_err!(format!("cannot index-assign into {}", other.type_name())),
                }
                pc = next_pc;
            }
            Op::ToByte => {
                let v = pop_stack!();
                match v.as_u8() {
                    Ok(b) => stack.push(VmVal::Byte(b)),
                    Err(e) => bail_err!(e),
                }
                pc = next_pc;
            }
            Op::FieldGet(field_idx) => {
                let bv = pop_stack!().into_value();
                let field = &cur_chunk.names[*field_idx];
                match session.eval_field(bv, field) {
                    Ok(v) => stack.push(VmVal::from_value(v)),
                    Err(cf) => bail_err!(cf.into_error_string()),
                }
                pc = next_pc;
            }
            Op::FieldSetLocal { slot, field_idx } => {
                let val = pop_stack!().into_value();
                let field = &cur_chunk.names[*field_idx];
                match &mut locals[local_base + *slot] {
                    VmVal::Boxed(b) => match b.as_mut() {
                        Value::Map(m) => {
                            m.insert(field.clone(), val);
                        }
                        other => {
                            bail_err!(format!("cannot field-assign on {}", other.type_name()));
                        }
                    },
                    other => {
                        bail_err!(format!("cannot field-assign on {}", other.type_name()));
                    }
                }
                pc = next_pc;
            }
            Op::Slice { has_start, has_end } => {
                let end = if *has_end {
                    match pop_stack!().as_i128() {
                        Ok(n) => Some(n),
                        Err(e) => bail_err!(e),
                    }
                } else {
                    None
                };
                let start = if *has_start {
                    match pop_stack!().as_i128() {
                        Ok(n) => Some(n),
                        Err(e) => bail_err!(e),
                    }
                } else {
                    None
                };
                let bv = pop_stack!().into_value();
                match session.eval_slice(&bv, start, end) {
                    Ok(v) => stack.push(VmVal::from_value(v)),
                    Err(cf) => bail_err!(cf.into_error_string()),
                }
                pc = next_pc;
            }
            Op::Len => {
                let bv = pop_stack!().into_value();
                match math::value_len(&bv) {
                    Ok(n) => stack.push(VmVal::Int(n as i128)),
                    Err(e) => bail_err!(e),
                }
                pc = next_pc;
            }
            Op::LenLocal(slot) => {
                let res = match &locals[local_base + *slot] {
                    VmVal::Boxed(b) => math::value_len(b.as_ref()),
                    other => Err(format!("len() unsupported for {}", other.type_name())),
                };
                match res {
                    Ok(n) => stack.push(VmVal::Int(n as i128)),
                    Err(e) => bail_err!(e),
                }
                pc = next_pc;
            }
            Op::UnpackTuple(n) => {
                let val = pop_stack!().into_value();
                let items = match val {
                    Value::Tuple(xs) | Value::List(xs) => xs,
                    other => bail_err!(format!(
                        "cannot destructure {} into tuple pattern",
                        other.type_name()
                    )),
                };
                if items.len() != *n {
                    bail_err!(format!(
                        "tuple destructuring length mismatch: expected {n}, got {}",
                        items.len()
                    ));
                }
                for item in items.into_iter().rev() {
                    stack.push(VmVal::from_value(item));
                }
                pc = next_pc;
            }
            Op::Assert { msg_idx } => {
                let cond = pop_stack!();
                let ok = match cond.as_bool() {
                    Ok(b) => b,
                    Err(e) => bail_err!(e),
                };
                if !ok {
                    let m = if *msg_idx == usize::MAX {
                        "assertion failed"
                    } else {
                        cur_chunk.names[*msg_idx].as_str()
                    };
                    bail_err!(format!("assertion failed: {m}"));
                }
                pc = next_pc;
            }
            Op::Print(n) => {
                let start = stack.len().saturating_sub(*n);
                let mut parts = Vec::with_capacity(*n);
                for v in stack.drain(start..) {
                    parts.push(match v.into_value() {
                        Value::Str(s) => s,
                        other => other.to_display_string(),
                    });
                }
                session.prints.push(parts.join(" "));
                pc = next_pc;
            }
            Op::Log(n) => {
                let start = stack.len().saturating_sub(*n);
                if session.suppress_logs {
                    stack.truncate(start);
                } else {
                    let mut parts = Vec::with_capacity(*n);
                    for v in stack.drain(start..) {
                        parts.push(match v.into_value() {
                            Value::Str(s) => s,
                            other => other.to_display_string(),
                        });
                    }
                    let line = parts.join(" ");
                    session.logs.push(line.clone());
                    session.record_trace("log", line);
                }
                pc = next_pc;
            }
            Op::CallDirect {
                fn_id,
                name_idx,
                argc,
            } => {
                let name = &cur_chunk.names[*name_idx];
                let overridden = !session.using_stack.is_empty()
                    && using_overrides_name(session, name);
                let target_chunk = if !overridden {
                    chunks.get(*fn_id).and_then(|c| c.as_ref())
                } else {
                    None
                };
                if let Some(callee_chunk) = target_chunk {
                    tick_step!();
                    if frames.len() >= 16_384 {
                        bail_err!("call stack overflow".to_string());
                    }
                    let argc = *argc;
                    let arg_start = stack.len().saturating_sub(argc);
                    let new_local_base = locals.len();
                    let new_iter_base = iters.len();
                    let callee = callee_chunk.as_ref();
                    locals.resize(new_local_base + callee.num_locals, VmVal::Uninit);
                    let copy_n = argc.min(callee.params);
                    for i in 0..copy_n {
                        let mut v = std::mem::replace(
                            &mut stack[arg_start + i],
                            VmVal::Unit,
                        );
                        if callee.param_is_byte.get(i).copied().unwrap_or(false) {
                            match v.as_u8() {
                                Ok(b) => v = VmVal::Byte(b),
                                Err(e) => bail_err!(e),
                            }
                        }
                        locals[new_local_base + i] = v;
                    }
                    for i in copy_n..callee.params {
                        locals[new_local_base + i] = VmVal::Unit;
                    }
                    stack.truncate(arg_start);
                    iters.resize_with(new_iter_base + callee.num_iters, || IterState::Empty);

                    frames.push(Frame {
                        chunk_id: cur_id,
                        pc: next_pc,
                        local_base,
                        iter_base,
                    });
                    cur_id = *fn_id;
                    cur_chunk = callee;
                    local_base = new_local_base;
                    iter_base = new_iter_base;
                    pc = 0;
                } else {
                    let arg_start = stack.len().saturating_sub(*argc);
                    let pos_args: Vec<Value> =
                        stack.drain(arg_start..).map(VmVal::into_value).collect();
                    flush_budget!();
                    let res = if let Some(callee_val) = lookup_global_in_session(session, name) {
                        session.invoke_value(&callee_val, pos_args, Vec::new(), Vec::new())
                    } else {
                        session.exec_user_fn(name, &pos_args, &[])
                    };
                    reload_budget!();
                    match res {
                        Ok(v) => stack.push(VmVal::from_value(v)),
                        Err(e) => bail_err!(e),
                    }
                    pc = next_pc;
                }
            }
            Op::CallGlobal { name_idx, argc } => {
                let name = &cur_chunk.names[*name_idx];
                // Fast path for table-based sbox calls (e.g., `aes_sbox(x)`)
                if *argc == 1 && session.using_stack.is_empty() {
                    if let Some(sbox) = session.sboxes.get(name.as_str()) {
                        if let Some(tbl) = &sbox.table {
                            let arg = pop_stack!();
                            let idx = if is_scalar_byte_type(sbox.param.ty.as_ref()) {
                                match arg.as_u8() {
                                    Ok(b) => b as usize,
                                    Err(e) => bail_err!(e),
                                }
                            } else {
                                match arg.as_i128() {
                                    Ok(n) => n as usize,
                                    Err(e) => bail_err!(e),
                                }
                            };
                            match tbl.get(idx) {
                                Some(&v) => {
                                    if is_scalar_byte_type(sbox.ret.as_ref()) {
                                        stack.push(VmVal::Byte((v & 0xFF) as u8));
                                    } else {
                                        stack.push(VmVal::Int(v));
                                    }
                                    pc = next_pc;
                                    continue;
                                }
                                None => bail_err!(format!("sbox {name} index {idx} out of bounds")),
                            }
                        }
                    }
                }
                let arg_start = stack.len().saturating_sub(*argc);
                let pos_args: Vec<Value> =
                    stack.drain(arg_start..).map(VmVal::into_value).collect();
                let Some(callee) = lookup_global_in_session(session, name) else {
                    bail_err!(format!("undefined identifier: {name}"));
                };
                flush_budget!();
                let res = session.invoke_value(&callee, pos_args, Vec::new(), Vec::new());
                reload_budget!();
                match res {
                    Ok(v) => stack.push(VmVal::from_value(v)),
                    Err(e) => bail_err!(e),
                }
                pc = next_pc;
            }
            Op::CallMethod1 { name_idx } => {
                let arg0 = pop_stack!().into_value();
                let recv = pop_stack!().into_value();
                let method = &cur_chunk.names[*name_idx];
                flush_budget!();
                let res = if matches!(recv, Value::List(_) | Value::Bytes(_) | Value::Matrix { .. })
                {
                    stdlib::call_builtin(method, &[recv, arg0], &[], session)
                } else {
                    match session.eval_field(recv, method) {
                        Ok(mval) => session.invoke_value(&mval, vec![arg0], Vec::new(), Vec::new()),
                        Err(cf) => Err(cf.into_error_string()),
                    }
                };
                reload_budget!();
                match res {
                    Ok(v) => stack.push(VmVal::from_value(v)),
                    Err(e) => bail_err!(e),
                }
                pc = next_pc;
            }
            Op::CallValue { argc } => {
                let arg_start = stack.len().saturating_sub(*argc);
                let pos_args: Vec<Value> =
                    stack.drain(arg_start..).map(VmVal::into_value).collect();
                let callee = pop_stack!().into_value();
                flush_budget!();
                let res = session.invoke_value(&callee, pos_args, Vec::new(), Vec::new());
                reload_budget!();
                match res {
                    Ok(v) => stack.push(VmVal::from_value(v)),
                    Err(e) => bail_err!(e),
                }
                pc = next_pc;
            }
            Op::Return => {
                let mut ret_val = pop_stack!();
                if cur_chunk.ret_is_byte {
                    match ret_val.as_u8() {
                        Ok(b) => ret_val = VmVal::Byte(b),
                        Err(e) => bail_err!(e),
                    }
                }
                if let Some(frame) = frames.pop() {
                    locals.truncate(local_base);
                    iters.truncate(iter_base);
                    local_base = frame.local_base;
                    iter_base = frame.iter_base;
                    cur_id = frame.chunk_id;
                    cur_chunk = chunks[cur_id].as_ref().unwrap().as_ref();
                    pc = frame.pc;
                    stack.push(ret_val);
                } else {
                    session.op_count += ops_added;
                    session.step_budget_used = steps;
                    return Ok(ret_val.into_value());
                }
            }
        }
    }
}
