use crate::eval::{
    eval_bin_add, eval_bin_bitand, eval_bin_bitor, eval_bin_clmul, eval_bin_cmp, eval_bin_concat,
    eval_bin_div, eval_bin_in, eval_bin_inter, eval_bin_mod, eval_bin_mul, eval_bin_pow,
    eval_bin_rotl, eval_bin_rotr, eval_bin_shl, eval_bin_shr, eval_bin_sub, eval_bin_union,
    eval_bin_xor, eval_unary_bitnot, eval_unary_neg, extract_nested_lhs_path, is_scalar_byte_type,
    EvalSession, FnDef, LhsStep, ProtocolDef, SBoxDef,
};
use crate::stdlib::{
    self, bigint_to_be_bytes_fixed, bigint_to_value, dist, math, parse_raw_bigint, set_dedup,
    values_equal,
};
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use proofoven_syntax::{Attr, BinOp, CallArg, Expr, Pattern, Spanned, Stmt, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};

pub const MAX_CALL_DEPTH: usize = 16_384;
pub const MAX_LUT_FUNCTIONS: usize = 256;

const NO_SLOT: u32 = u32::MAX;
const NO_MSG: u32 = u32::MAX;

static STDLIB_VM_GLOBALS: OnceLock<BTreeMap<String, VmVal>> = OnceLock::new();

fn lookup_stdlib_vmval(name: &str) -> Option<VmVal> {
    let map = STDLIB_VM_GLOBALS.get_or_init(|| {
        stdlib::stdlib_entries()
            .iter()
            .map(|(k, v)| (k.clone(), VmVal::from_value_ref(v)))
            .collect()
    });
    map.get(name).cloned()
}

pub fn has_constant_time_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(|a| {
        a.name == "constant_time"
            || a.args.iter().any(|arg| {
                arg.name.as_deref() == Some("constant_time")
                    || matches!(&arg.value.node, Expr::Ident(id) if id == "constant_time")
            })
    })
}

#[derive(Debug, Clone)]
pub enum Op {
    LoadInt(i64),
    LoadConst(u32),
    LoadLocal(u32),
    LoadLocalOrGlobal { slot: u32, name_idx: u32 },
    StoreLocal(u32),
    TakeLocal(u32),
    LoadGlobal(u32),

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

    // Hot immediate arithmetic & bitwise ops
    BitAndImm(i64),
    BitXorImm(i64),
    BitOrImm(i64),
    ShlImm(u8),
    ShrImm(u8),
    AddImm(i64),
    SubImm(i64),
    ModImm(i64),

    // Hot fused local ops for tight crypto loops
    LoadLocalBitAndImm { slot: u32, imm: i64 },
    StoreLocalXorLocal { dst: u32, src: u32 },
    StoreLocalXorImm { slot: u16, imm: i64 },
    StoreLocalShrImm { slot: u32, shift: u8 },
    JumpIfLocalBitZero { slot: u16, target: u32, mask: i64 },
    JumpIfLocalZero { slot: u32, target: u32 },

    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,

    Jump(u32),
    JumpIfFalse(u32),
    JumpIfFalseKeep(u32),
    JumpIfTrueKeep(u32),

    ForRangeInit { iter_slot: u16, inclusive: bool },
    ForRangeNext { iter_slot: u16, var_slot: u32, exit_pc: u32 },
    ForIterInit { iter_slot: u16 },
    ForIterNext { iter_slot: u16, var_slot: u32, exit_pc: u32 },

    MakeList(u32),
    MakeTuple(u32),
    MakeSet(u32),
    MakeMap(u32),
    MakeRange { inclusive: bool },
    ListNewCap { slot: u32, cap: u32 },
    ListNewRangeCap { slot: u32, iter_slot: u16 },
    ListPush { slot: u32 },
    IndexGet,
    IndexLocalGet { slot: u32 },
    IndexLocalGet2 { slot: u32 },
    IndexSetLocal { slot: u32 },
    IndexSet2Local { slot: u32 },
    FieldGet(u32),
    FieldSetLocal { slot: u32, field_idx: u32 },
    Slice { has_start: bool, has_end: bool },
    Len,
    LenLocal(u32),
    UnpackTuple(u32),
    ToByte,

    Assert { msg_idx: u32 },
    Print(u32),
    Log(u32),

    CallDirect { fn_id: u32, name_idx: u32, argc: u16 },
    CallGlobal { name_idx: u32, argc: u16 },
    CallMethod1 { name_idx: u32 },
    CallValue { argc: u16 },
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
    pub is_constant_time: bool,
    pub is_pure: bool,
    pub pure_byte_lut_eligible: bool,
}

#[derive(Debug, Clone)]
pub enum VmVal {
    Uninit,
    Unit,
    Bool(bool),
    Byte(u8),
    Int(i64),
    BigInt128(Box<i128>),
    Shared(Arc<Value>),
}

impl VmVal {
    #[inline(always)]
    pub fn from_i128(n: i128) -> Self {
        if let Ok(small) = i64::try_from(n) {
            VmVal::Int(small)
        } else {
            VmVal::BigInt128(Box::new(n))
        }
    }

    #[inline(always)]
    pub fn from_value(v: Value) -> Self {
        match v {
            Value::Unit => VmVal::Unit,
            Value::Bool(b) => VmVal::Bool(b),
            Value::Byte(b) => VmVal::Byte(b),
            Value::Int(n) => Self::from_i128(n),
            other => VmVal::Shared(Arc::new(other)),
        }
    }

    #[inline(always)]
    pub fn from_value_ref(v: &Value) -> Self {
        match v {
            Value::Unit => VmVal::Unit,
            Value::Bool(b) => VmVal::Bool(*b),
            Value::Byte(b) => VmVal::Byte(*b),
            Value::Int(n) => Self::from_i128(*n),
            other => VmVal::Shared(Arc::new(other.clone())),
        }
    }

    #[inline(always)]
    pub fn into_value(self) -> Value {
        match self {
            VmVal::Uninit | VmVal::Unit => Value::Unit,
            VmVal::Bool(b) => Value::Bool(b),
            VmVal::Byte(b) => Value::Byte(b),
            VmVal::Int(n) => Value::Int(n as i128),
            VmVal::BigInt128(n) => Value::Int(*n),
            VmVal::Shared(arc) => Arc::unwrap_or_clone(arc),
        }
    }

    #[inline(always)]
    fn as_bool(&self) -> Result<bool, String> {
        match self {
            VmVal::Bool(b) => Ok(*b),
            VmVal::Uninit | VmVal::Unit => Err("expected Bool, got Unit".to_string()),
            VmVal::Byte(_) => Err("expected Bool, got Byte".to_string()),
            VmVal::Int(_) | VmVal::BigInt128(_) => Err("expected Bool, got Int".to_string()),
            VmVal::Shared(arc) => arc.as_bool(),
        }
    }

    #[inline(always)]
    fn as_i128(&self) -> Result<i128, String> {
        match self {
            VmVal::Int(n) => Ok(*n as i128),
            VmVal::Byte(b) => Ok(*b as i128),
            VmVal::BigInt128(n) => Ok(**n),
            VmVal::Shared(arc) => arc.as_i128(),
            VmVal::Bool(_) => Err("expected Int, got Bool".to_string()),
            VmVal::Unit | VmVal::Uninit => Err("expected Int, got Unit".to_string()),
        }
    }

    #[inline(always)]
    fn as_u8(&self) -> Result<u8, String> {
        match self {
            VmVal::Byte(b) => Ok(*b),
            VmVal::Int(n) => Ok((*n & 0xFF) as u8),
            VmVal::BigInt128(n) => Ok((**n & 0xFF) as u8),
            VmVal::Shared(arc) => arc.as_u8(),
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
            VmVal::Int(_) | VmVal::BigInt128(_) => "Int",
            VmVal::Shared(arc) => arc.type_name(),
        }
    }
}

enum IterState {
    Empty,
    RangeI64 { cur: i64, end: i64 },
    RangeI128 { cur: i128, end: i128, inclusive: bool, exhausted: bool },
    ItemsArc { arc: Arc<Value>, idx: usize },
    Items { items: Vec<Value>, idx: usize },
}

struct Frame {
    chunk_id: usize,
    pc: usize,
    local_base: usize,
    iter_base: usize,
    lut_fill: Option<(usize, u8)>,
}

struct LoopCtx {
    continue_target: Option<u32>,
    continue_patches: Vec<usize>,
    break_patches: Vec<usize>,
    break_result_slot: Option<u32>,
}

#[inline]
fn extract_i64_imm(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(n) => i64::try_from(*n).ok(),
        _ => None,
    }
}

#[inline]
fn is_zero_int_expr(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(0))
}

struct Compiler<'a> {
    fn_ids: &'a BTreeMap<String, usize>,
    code: Vec<Op>,
    consts: Vec<Value>,
    names: Vec<String>,
    name_map: BTreeMap<String, u32>,
    scopes: Vec<BTreeMap<String, u32>>,
    local_always_init: Vec<bool>,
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
            self.scopes.last_mut().unwrap().insert(name.to_string(), slot);
            Some(slot)
        }
    }

    fn declare_fresh_local(&mut self, name: &str) -> Option<u32> {
        let slot = self.alloc_local(true)?;
        self.scopes.last_mut().unwrap().insert(name.to_string(), slot);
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
            other => panic!("patch_jump called on non-jump op: {other:?}"),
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

                // Hot peephole fusion for `dst = dst xor src`, `dst = dst xor imm`, `dst = dst >> shift`
                if !need_val && !is_scalar_byte_type(ty.as_ref()) {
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
                        }
                    }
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
            Stmt::Time { .. } | Stmt::BigO { .. } | Stmt::Plot { .. } => {
                if need_val {
                    let c = self.intern_const(Value::Unit)?;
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
            _ => None,
        }
    }

    fn compile_expr(&mut self, expr: &Spanned<Expr>) -> Option<()> {
        match &expr.node {
            Expr::Int(n) => {
                if let Ok(small) = i64::try_from(*n) {
                    self.emit(Op::LoadInt(small));
                } else {
                    let c = self.intern_const(Value::Int(*n))?;
                    self.emit(Op::LoadConst(c));
                }
                Some(())
            }
            Expr::BigInt(raw) => {
                let b = parse_raw_bigint(raw).ok()?;
                let c = self.intern_const(bigint_to_value(b))?;
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::Float(x) => {
                let c = self.intern_const(Value::Float(*x))?;
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::Bool(b) => {
                let c = self.intern_const(Value::Bool(*b))?;
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::Str(s) => {
                let c = self.intern_const(Value::Str(s.clone()))?;
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::Bits { raw, width } => {
                let b = parse_raw_bigint(raw).ok()?;
                let val = match width {
                    Some(8) => Value::Int(
                        math::mod_norm(&b, &BigInt::from(256))
                            .to_i128()
                            .unwrap_or(0),
                    ),
                    Some(w) if *w >= 16 => Value::Bytes(bigint_to_be_bytes_fixed(&b, (*w + 7) / 8)),
                    Some(w) => bigint_to_value(b & ((BigInt::from(1u8) << *w) - 1)),
                    None => bigint_to_value(b),
                };
                let c = self.intern_const(val)?;
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::HexBytes(bs) => {
                let c = self.intern_const(Value::Bytes(bs.clone()))?;
                self.emit(Op::LoadConst(c));
                Some(())
            }
            Expr::Ident(name) => {
                if let Some(slot) = self.lookup_local(name) {
                    if self.local_always_init[slot as usize] {
                        self.emit(Op::LoadLocal(slot));
                    } else {
                        let name_idx = self.intern_name(name)?;
                        self.emit(Op::LoadLocalOrGlobal { slot, name_idx });
                    }
                } else {
                    let name_idx = self.intern_name(name)?;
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
                    let end = self.cur_pc()?;
                    self.patch_jump(jf, end);
                    return Some(());
                }
                if matches!(op, BinOp::Or) {
                    self.compile_expr(lhs)?;
                    let jt = self.emit(Op::JumpIfTrueKeep(0));
                    self.compile_expr(rhs)?;
                    let end = self.cur_pc()?;
                    self.patch_jump(jt, end);
                    return Some(());
                }

                // Fused `local & imm`
                if matches!(op, BinOp::BitAnd) {
                    if let (Expr::Ident(name), Some(imm)) = (&lhs.node, extract_i64_imm(&rhs.node)) {
                        if let Some(slot) = self.lookup_always_init_local(name) {
                            self.emit(Op::LoadLocalBitAndImm { slot, imm });
                            return Some(());
                        }
                    }
                }

                // Immediate binary op emissions
                if let Some(imm) = extract_i64_imm(&rhs.node) {
                    match op {
                        BinOp::BitAnd => {
                            self.compile_expr(lhs)?;
                            self.emit(Op::BitAndImm(imm));
                            return Some(());
                        }
                        BinOp::Xor => {
                            self.compile_expr(lhs)?;
                            self.emit(Op::BitXorImm(imm));
                            return Some(());
                        }
                        BinOp::BitOr => {
                            self.compile_expr(lhs)?;
                            self.emit(Op::BitOrImm(imm));
                            return Some(());
                        }
                        BinOp::Shl if (0..=63).contains(&imm) => {
                            self.compile_expr(lhs)?;
                            self.emit(Op::ShlImm(imm as u8));
                            return Some(());
                        }
                        BinOp::Shr if (0..=63).contains(&imm) => {
                            self.compile_expr(lhs)?;
                            self.emit(Op::ShrImm(imm as u8));
                            return Some(());
                        }
                        BinOp::Add => {
                            self.compile_expr(lhs)?;
                            self.emit(Op::AddImm(imm));
                            return Some(());
                        }
                        BinOp::Sub => {
                            self.compile_expr(lhs)?;
                            self.emit(Op::SubImm(imm));
                            return Some(());
                        }
                        BinOp::Mod if imm > 0 => {
                            self.compile_expr(lhs)?;
                            self.emit(Op::ModImm(imm));
                            return Some(());
                        }
                        _ => {}
                    }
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
            Expr::Call {
                callee,
                using,
                args,
            } => self.compile_call(callee, using, args),
            Expr::Field { base, field } => {
                self.compile_expr(base)?;
                let field_idx = self.intern_name(field)?;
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
            Expr::Range {
                start,
                end,
                inclusive,
            } => {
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
                let n = u32::try_from(xs.len()).ok()?;
                self.emit(Op::MakeTuple(n));
                Some(())
            }
            Expr::List(xs) => {
                for x in xs {
                    self.compile_expr(x)?;
                }
                let n = u32::try_from(xs.len()).ok()?;
                self.emit(Op::MakeList(n));
                Some(())
            }
            Expr::Set(xs) => {
                for x in xs {
                    self.compile_expr(x)?;
                }
                let n = u32::try_from(xs.len()).ok()?;
                self.emit(Op::MakeSet(n));
                Some(())
            }
            Expr::Map(pairs) => {
                for (k, v) in pairs {
                    match &k.node {
                        Expr::Ident(s) => {
                            let c = self.intern_const(Value::Str(s.clone()))?;
                            self.emit(Op::LoadConst(c));
                        }
                        _ => self.compile_expr(k)?,
                    }
                    self.compile_expr(v)?;
                }
                let n = u32::try_from(pairs.len()).ok()?;
                self.emit(Op::MakeMap(n));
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
                let jf = self.compile_jump_if_false(cond)?;
                self.compile_expr(then_expr)?;
                let je = self.emit(Op::Jump(0));
                let else_pc = self.cur_pc()?;
                self.patch_jump(jf, else_pc);
                self.compile_expr(else_expr)?;
                let end_pc = self.cur_pc()?;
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
        if let Expr::Ident(name) = &callee.node {
            if self.lookup_local(name).is_none() {
                for a in args {
                    self.compile_expr(&a.value)?;
                }
                let name_idx = self.intern_name(name)?;
                if let Some(&fn_id) = self.fn_ids.get(name) {
                    let fn_id_u32 = u32::try_from(fn_id).ok()?;
                    self.emit(Op::CallDirect {
                        fn_id: fn_id_u32,
                        name_idx,
                        argc,
                    });
                } else {
                    self.emit(Op::CallGlobal { name_idx, argc });
                }
                return Some(());
            }
        }
        self.compile_expr(callee)?;
        for a in args {
            self.compile_expr(&a.value)?;
        }
        self.emit(Op::CallValue { argc });
        Some(())
    }

    fn compile_list_comp(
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
        c.declare_fresh_local(&p.name)?;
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
        is_constant_time: has_constant_time_attr(&def.attrs),
        is_pure: false,
        pure_byte_lut_eligible: false,
    })
}

fn is_pure_stdlib_call(name: &str) -> bool {
    matches!(
        name,
        "Byte"
            | "rotl"
            | "rotr"
            | "gf_mul"
            | "abs"
            | "min"
            | "max"
            | "gcd"
            | "lcm"
            | "mod_inv"
            | "mod_pow"
            | "is_prime"
            | "int"
            | "len"
            | "sum"
            | "prod"
            | "reverse"
            | "sort"
            | "to_bytes_be"
            | "to_bytes_le"
            | "from_bytes_be"
            | "from_bytes_le"
            | "to_bits"
            | "from_bits"
            | "xor_bytes"
            | "set"
            | "diff"
            | "set_diff"
            | "is_subset"
            | "is_superset"
            | "sym_diff"
    )
}

fn is_pure_global_callee(
    name: &str,
    root_scope: &BTreeMap<String, Value>,
    sboxes: &BTreeMap<String, SBoxDef>,
    stubs: &BTreeMap<String, String>,
    protocols: &BTreeMap<String, ProtocolDef>,
) -> bool {
    if name == "io" || stubs.contains_key(name) || protocols.contains_key(name) {
        return false;
    }
    if let Some(v) = root_scope.get(name) {
        // Pure if it is a GF / Z field descriptor (e.g. `field F = GF(2^8, ...)`)
        if math::extract_gf_desc(v).is_some() || math::extract_mod_ring_desc(v).is_some() {
            return true;
        }
        // Pure if it is a table-backed sbox
        if let Some(sb) = sboxes.get(name) {
            return sb.table.is_some();
        }
        return false;
    }
    if let Some(sb) = sboxes.get(name) {
        return sb.table.is_some();
    }
    is_pure_stdlib_call(name)
}

fn is_pure_global_load(
    name: &str,
    root_scope: &BTreeMap<String, Value>,
    stubs: &BTreeMap<String, String>,
    protocols: &BTreeMap<String, ProtocolDef>,
) -> bool {
    if name == "io" || stubs.contains_key(name) || protocols.contains_key(name) {
        return false;
    }
    if let Some(v) = root_scope.get(name) {
        return !matches!(
            v,
            Value::ProtocolRef(_) | Value::ModuleRef(_) | Value::PartyViewVal(_)
        );
    }
    if let Some(v) = stdlib::lookup_stdlib(name) {
        return !matches!(v, Value::BuiltinFn(n) if n == "RandomOracle" || n.starts_with("io."));
    }
    false
}

/// Analyze compiled chunks for transitive purity and `fn(Byte) -> Byte` LUT eligibility.
/// Returns the set of root-scope global names referenced by LUT-eligible functions so any
/// subsequent mutation of those globals invalidates the per-session LUT cache cleanly.
pub fn analyze_purity_and_luts(
    chunks: &mut [Option<Arc<BytecodeChunk>>],
    root_scope: &BTreeMap<String, Value>,
    sboxes: &BTreeMap<String, SBoxDef>,
    stubs: &BTreeMap<String, String>,
    protocols: &BTreeMap<String, ProtocolDef>,
) -> BTreeSet<String> {
    let n = chunks.len();
    let mut pure = vec![false; n];
    let mut direct_deps: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut global_deps: Vec<BTreeSet<String>> = vec![BTreeSet::new(); n];

    for (id, slot) in chunks.iter().enumerate() {
        let Some(chunk) = slot else {
            continue;
        };
        let mut ok = true;
        let mut ddeps = Vec::new();
        let mut gdeps = BTreeSet::new();
        for op in &chunk.code {
            match op {
                Op::Print(_)
                | Op::Log(_)
                | Op::Assert { .. }
                | Op::CallValue { .. }
                | Op::CallMethod1 { .. } => {
                    ok = false;
                    break;
                }
                Op::CallDirect { fn_id, .. } => {
                    ddeps.push(*fn_id as usize);
                }
                Op::CallGlobal { name_idx, .. } => {
                    let name = &chunk.names[*name_idx as usize];
                    if !is_pure_global_callee(name, root_scope, sboxes, stubs, protocols) {
                        ok = false;
                        break;
                    }
                    if root_scope.contains_key(name) {
                        gdeps.insert(name.clone());
                    }
                }
                Op::LoadGlobal(name_idx) => {
                    let name = &chunk.names[*name_idx as usize];
                    if !is_pure_global_load(name, root_scope, stubs, protocols) {
                        ok = false;
                        break;
                    }
                    if root_scope.contains_key(name) {
                        gdeps.insert(name.clone());
                    }
                }
                Op::LoadLocalOrGlobal { name_idx, .. } => {
                    let name = &chunk.names[*name_idx as usize];
                    if name == "io"
                        || stubs.contains_key(name)
                        || protocols.contains_key(name)
                    {
                        ok = false;
                        break;
                    }
                    if root_scope.contains_key(name) {
                        if !is_pure_global_load(name, root_scope, stubs, protocols) {
                            ok = false;
                            break;
                        }
                        gdeps.insert(name.clone());
                    } else if stdlib::lookup_stdlib(name).is_some()
                        && !is_pure_global_load(name, root_scope, stubs, protocols)
                    {
                        ok = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        pure[id] = ok;
        direct_deps[id] = ddeps;
        global_deps[id] = gdeps;
    }

    // Fixed-point propagation: a function is pure iff all direct callees are compiled & pure
    let mut changed = true;
    while changed {
        changed = false;
        for id in 0..n {
            if !pure[id] {
                continue;
            }
            for &callee_id in &direct_deps[id] {
                if callee_id >= n || chunks[callee_id].is_none() || !pure[callee_id] {
                    pure[id] = false;
                    changed = true;
                    break;
                }
            }
        }
    }

    // Propagate watched global dependencies transitively for pure functions
    let mut gchanged = true;
    while gchanged {
        gchanged = false;
        for id in 0..n {
            if !pure[id] {
                continue;
            }
            let callees = direct_deps[id].clone();
            for callee_id in callees {
                let extra: Vec<String> = global_deps[callee_id].iter().cloned().collect();
                for g in extra {
                    if global_deps[id].insert(g) {
                        gchanged = true;
                    }
                }
            }
        }
    }

    let mut watched_globals = BTreeSet::new();
    for (id, slot) in chunks.iter_mut().enumerate() {
        let Some(arc_chunk) = slot else {
            continue;
        };
        let is_pure = pure[id];
        let eligible = is_pure
            && arc_chunk.params == 1
            && arc_chunk.param_is_byte.first().copied().unwrap_or(false)
            && arc_chunk.ret_is_byte
            && !arc_chunk.is_constant_time;
        if arc_chunk.is_pure != is_pure || arc_chunk.pure_byte_lut_eligible != eligible {
            let chunk = Arc::make_mut(arc_chunk);
            chunk.is_pure = is_pure;
            chunk.pure_byte_lut_eligible = eligible;
        }
        if eligible {
            for g in &global_deps[id] {
                watched_globals.insert(g.clone());
            }
        }
    }

    watched_globals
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
                return Err(format!(
                    "matrix row index {idx} out of bounds (rows {})",
                    *rows
                ));
            }
            Ok(VmVal::Shared(Arc::new(Value::List(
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
                .map(|c| VmVal::Shared(Arc::new(Value::Str(c.to_string()))))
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
        Value::Int(n) => Ok(VmVal::from_i128((n >> (idx.max(0) as u32)) & 1)),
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
    if let Some(v) = session.scopes.first().and_then(|s| s.get(name)) {
        return Some(v.clone());
    }
    stdlib::lookup_stdlib(name).cloned()
}

#[inline]
fn lookup_global_vmval(session: &EvalSession, name: &str) -> Option<VmVal> {
    for u in session.using_stack.iter().rev() {
        if let Some(v) = u.get(name) {
            return Some(VmVal::from_value_ref(v));
        }
    }
    if let Some(v) = session.scopes.first().and_then(|s| s.get(name)) {
        return Some(VmVal::from_value_ref(v));
    }
    lookup_stdlib_vmval(name)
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

#[inline]
fn store_byte_lut(session: &mut EvalSession, fn_id: usize, input: u8, output: u8) {
    if !session.using_stack.is_empty() {
        return;
    }
    if fn_id < session.vm_byte_luts.len() {
        if let Some(lut) = session.vm_byte_luts[fn_id].as_mut() {
            lut[input as usize] = Some(output);
            return;
        }
    }
    if session.vm_lut_count >= MAX_LUT_FUNCTIONS {
        return;
    }
    if fn_id >= session.vm_byte_luts.len() {
        session.vm_byte_luts.resize_with(fn_id + 1, || None);
    }
    let mut table = Box::new([None; 256]);
    table[input as usize] = Some(output);
    session.vm_byte_luts[fn_id] = Some(table);
    session.vm_lut_count += 1;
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
    let mut cur_lut_fill: Option<(usize, u8)> = None;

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
    if cur_chunk.pure_byte_lut_eligible && args.len() == 1 && session.using_stack.is_empty() {
        if let VmVal::Byte(in_b) = locals[0] {
            cur_lut_fill = Some((entry_fn_id, in_b));
        }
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

    macro_rules! int_cmp_op_in_place {
        ($cmp:tt, $bin_op:expr) => {{
            let len = stack.len();
            if len < 2 {
                bail_err!("VM stack underflow".to_string());
            }
            let fast = match (&stack[len - 2], &stack[len - 1]) {
                (VmVal::Int(a), VmVal::Int(b)) => Some(a $cmp b),
                (VmVal::Byte(a), VmVal::Byte(b)) => Some(a $cmp b),
                (VmVal::Byte(a), VmVal::Int(b)) => Some((*a as i64) $cmp *b),
                (VmVal::Int(a), VmVal::Byte(b)) => Some(*a $cmp (*b as i64)),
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
                stack.push(VmVal::Int(*n));
                pc = next_pc;
            }
            Op::LoadConst(idx) => {
                stack.push(cur_chunk.consts[*idx as usize].clone());
                pc = next_pc;
            }
            Op::LoadLocal(slot) => {
                let v = match &locals[local_base + *slot as usize] {
                    VmVal::Int(n) => VmVal::Int(*n),
                    VmVal::Byte(b) => VmVal::Byte(*b),
                    VmVal::Bool(b) => VmVal::Bool(*b),
                    VmVal::Unit => VmVal::Unit,
                    VmVal::Uninit => bail_err!(format!("undefined local variable at slot {slot}")),
                    VmVal::BigInt128(b) => VmVal::BigInt128(b.clone()),
                    VmVal::Shared(arc) => VmVal::Shared(Arc::clone(arc)),
                };
                stack.push(v);
                pc = next_pc;
            }
            Op::LoadLocalOrGlobal { slot, name_idx } => {
                let v = match &locals[local_base + *slot as usize] {
                    VmVal::Int(n) => VmVal::Int(*n),
                    VmVal::Byte(b) => VmVal::Byte(*b),
                    VmVal::Bool(b) => VmVal::Bool(*b),
                    VmVal::Unit => VmVal::Unit,
                    VmVal::BigInt128(b) => VmVal::BigInt128(b.clone()),
                    VmVal::Shared(arc) => VmVal::Shared(Arc::clone(arc)),
                    VmVal::Uninit => {
                        let name = &cur_chunk.names[*name_idx as usize];
                        match lookup_global_vmval(session, name) {
                            Some(gv) => gv,
                            None => bail_err!(format!("undefined identifier: {name}")),
                        }
                    }
                };
                stack.push(v);
                pc = next_pc;
            }
            Op::StoreLocal(slot) => {
                let v = pop_stack!();
                let dst = &mut locals[local_base + *slot as usize];
                match (&mut *dst, v) {
                    (VmVal::Int(d), VmVal::Int(s)) => *d = s,
                    (VmVal::Byte(d), VmVal::Byte(s)) => *d = s,
                    (VmVal::Bool(d), VmVal::Bool(s)) => *d = s,
                    (d, val) => *d = val,
                }
                pc = next_pc;
            }
            Op::TakeLocal(slot) => {
                let v = std::mem::replace(&mut locals[local_base + *slot as usize], VmVal::Unit);
                stack.push(v);
                pc = next_pc;
            }
            Op::LoadGlobal(name_idx) => {
                let name = &cur_chunk.names[*name_idx as usize];
                match lookup_global_vmval(session, name) {
                    Some(v) => stack.push(v),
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

            // Arithmetic ops with i64 fast path + exact widening to BigInt128 / BigInt
            Op::Add => {
                let len = stack.len();
                if len < 2 {
                    bail_err!("VM stack underflow".to_string());
                }
                let fast = match (&stack[len - 2], &stack[len - 1]) {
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
                    stack[len - 2] = r;
                    stack.truncate(len - 1);
                } else {
                    let rv = stack.pop().unwrap();
                    let lv = stack.pop().unwrap();
                    bin_op_fallback!(lv, rv, eval_bin_add);
                }
                pc = next_pc;
            }
            Op::Sub => {
                let len = stack.len();
                if len < 2 {
                    bail_err!("VM stack underflow".to_string());
                }
                let fast = match (&stack[len - 2], &stack[len - 1]) {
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
                    stack[len - 2] = r;
                    stack.truncate(len - 1);
                } else {
                    let rv = stack.pop().unwrap();
                    let lv = stack.pop().unwrap();
                    bin_op_fallback!(lv, rv, eval_bin_sub);
                }
                pc = next_pc;
            }
            Op::Mul => {
                let len = stack.len();
                if len < 2 {
                    bail_err!("VM stack underflow".to_string());
                }
                let fast = match (&stack[len - 2], &stack[len - 1]) {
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
                    stack[len - 2] = r;
                    stack.truncate(len - 1);
                } else {
                    let rv = stack.pop().unwrap();
                    let lv = stack.pop().unwrap();
                    bin_op_fallback!(lv, rv, eval_bin_mul);
                }
                pc = next_pc;
            }
            Op::Div => {
                let len = stack.len();
                if len < 2 {
                    bail_err!("VM stack underflow".to_string());
                }
                let fast = match (&stack[len - 2], &stack[len - 1]) {
                    (VmVal::Int(a), VmVal::Int(b)) if *b != 0 => Some(match a.checked_div(*b) {
                        Some(r) => VmVal::Int(r),
                        None => VmVal::from_i128(*a as i128 / *b as i128),
                    }),
                    _ => None,
                };
                if let Some(r) = fast {
                    stack[len - 2] = r;
                    stack.truncate(len - 1);
                } else {
                    let rv = stack.pop().unwrap();
                    let lv = stack.pop().unwrap();
                    bin_op_fallback!(lv, rv, eval_bin_div);
                }
                pc = next_pc;
            }
            Op::Mod => {
                let len = stack.len();
                if len < 2 {
                    bail_err!("VM stack underflow".to_string());
                }
                let fast = match (&stack[len - 2], &stack[len - 1]) {
                    (VmVal::Int(a), VmVal::Int(b))
                        if *b != 0 && *b != i64::MIN && !(*a == i64::MIN && *b == -1) =>
                    {
                        Some(VmVal::Int(a.rem_euclid(*b)))
                    }
                    (VmVal::Byte(a), VmVal::Int(b)) if *b > 0 => {
                        Some(VmVal::Int((*a as i64).rem_euclid(*b)))
                    }
                    _ => None,
                };
                if let Some(r) = fast {
                    stack[len - 2] = r;
                    stack.truncate(len - 1);
                } else {
                    let rv = stack.pop().unwrap();
                    let lv = stack.pop().unwrap();
                    bin_op_fallback!(lv, rv, eval_bin_mod);
                }
                pc = next_pc;
            }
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
                    bin_op_fallback!(lv, rv, eval_bin_xor);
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
                    bin_op_fallback!(lv, rv, eval_bin_bitand);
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
                    bin_op_fallback!(lv, rv, eval_bin_bitor);
                }
                pc = next_pc;
            }
            Op::Shl => {
                let len = stack.len();
                if len < 2 {
                    bail_err!("VM stack underflow".to_string());
                }
                let fast = match (&stack[len - 2], &stack[len - 1]) {
                    (VmVal::Int(a), VmVal::Int(b)) if *b >= 0 && *b < 64 => {
                        let s = *b as u32;
                        let shifted = a.wrapping_shl(s);
                        if (shifted >> s) == *a {
                            Some(VmVal::Int(shifted))
                        } else {
                            Some(VmVal::from_i128((*a as i128) << s))
                        }
                    }
                    (VmVal::Byte(a), VmVal::Int(b)) if *b >= 0 => {
                        Some(VmVal::Byte(if *b >= 8 { 0 } else { *a << (*b as u32) }))
                    }
                    (VmVal::Byte(a), VmVal::Byte(b)) => {
                        Some(VmVal::Byte(if *b >= 8 { 0 } else { *a << *b }))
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
                    (VmVal::Int(a), VmVal::Int(b)) if *b >= 0 => {
                        if *b < 64 {
                            Some(VmVal::Int(*a >> (*b as u32)))
                        } else {
                            Some(VmVal::Int(if *a < 0 { -1 } else { 0 }))
                        }
                    }
                    (VmVal::Byte(a), VmVal::Int(b)) if *b >= 0 => {
                        Some(VmVal::Byte(if *b >= 8 { 0 } else { *a >> (*b as u32) }))
                    }
                    (VmVal::Byte(a), VmVal::Byte(b)) => {
                        Some(VmVal::Byte(if *b >= 8 { 0 } else { *a >> *b }))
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
                    stack.push(VmVal::from_i128(((*a as u64).rotate_left(s)) as i128));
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
                    stack.push(VmVal::from_i128(((*a as u64).rotate_right(s)) as i128));
                } else if let Err(msg) = call_bin_val_fallback(&mut stack, lv, rv, eval_bin_rotr) {
                    bail_err!(msg);
                }
                pc = next_pc;
            }

            // Immediate arithmetic & bitwise opcodes
            Op::BitAndImm(imm) => {
                let Some(top) = stack.last_mut() else {
                    bail_err!("VM stack underflow".to_string());
                };
                match top {
                    VmVal::Int(a) => *a &= *imm,
                    VmVal::Byte(a) => *a &= (*imm & 0xFF) as u8,
                    _ => {
                        let lv = stack.pop().unwrap();
                        bin_op_fallback!(lv, VmVal::Int(*imm), eval_bin_bitand);
                    }
                }
                pc = next_pc;
            }
            Op::BitXorImm(imm) => {
                let Some(top) = stack.last_mut() else {
                    bail_err!("VM stack underflow".to_string());
                };
                match top {
                    VmVal::Int(a) => *a ^= *imm,
                    VmVal::Byte(a) => *a ^= (*imm & 0xFF) as u8,
                    _ => {
                        let lv = stack.pop().unwrap();
                        bin_op_fallback!(lv, VmVal::Int(*imm), eval_bin_xor);
                    }
                }
                pc = next_pc;
            }
            Op::BitOrImm(imm) => {
                let Some(top) = stack.last_mut() else {
                    bail_err!("VM stack underflow".to_string());
                };
                match top {
                    VmVal::Int(a) => *a |= *imm,
                    VmVal::Byte(a) => *a |= (*imm & 0xFF) as u8,
                    _ => {
                        let lv = stack.pop().unwrap();
                        bin_op_fallback!(lv, VmVal::Int(*imm), eval_bin_bitor);
                    }
                }
                pc = next_pc;
            }
            Op::ShlImm(shift) => {
                let Some(top) = stack.last_mut() else {
                    bail_err!("VM stack underflow".to_string());
                };
                let s = *shift as u32;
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
                    VmVal::Byte(a) => {
                        *a = if *shift >= 8 { 0 } else { *a << *shift };
                    }
                    _ => {
                        let lv = stack.pop().unwrap();
                        if let Err(msg) = call_bin_val_fallback(
                            &mut stack,
                            lv,
                            VmVal::Int(*shift as i64),
                            eval_bin_shl,
                        ) {
                            bail_err!(msg);
                        }
                    }
                }
                pc = next_pc;
            }
            Op::ShrImm(shift) => {
                let Some(top) = stack.last_mut() else {
                    bail_err!("VM stack underflow".to_string());
                };
                match top {
                    VmVal::Int(a) => *a >>= *shift as u32,
                    VmVal::Byte(a) => {
                        *a = if *shift >= 8 { 0 } else { *a >> *shift };
                    }
                    _ => {
                        let lv = stack.pop().unwrap();
                        if let Err(msg) = call_bin_val_fallback(
                            &mut stack,
                            lv,
                            VmVal::Int(*shift as i64),
                            eval_bin_shr,
                        ) {
                            bail_err!(msg);
                        }
                    }
                }
                pc = next_pc;
            }
            Op::AddImm(imm) => {
                let Some(top) = stack.last_mut() else {
                    bail_err!("VM stack underflow".to_string());
                };
                match top {
                    VmVal::Int(a) => {
                        if let Some(r) = a.checked_add(*imm) {
                            *a = r;
                        } else {
                            *top = VmVal::from_i128(*a as i128 + *imm as i128);
                        }
                    }
                    VmVal::Byte(a) => {
                        let av = *a;
                        *top = match (av as i64).checked_add(*imm) {
                            Some(r) => VmVal::Int(r),
                            None => VmVal::from_i128(av as i128 + *imm as i128),
                        };
                    }
                    _ => {
                        let lv = stack.pop().unwrap();
                        bin_op_fallback!(lv, VmVal::Int(*imm), eval_bin_add);
                    }
                }
                pc = next_pc;
            }
            Op::SubImm(imm) => {
                let Some(top) = stack.last_mut() else {
                    bail_err!("VM stack underflow".to_string());
                };
                match top {
                    VmVal::Int(a) => {
                        if let Some(r) = a.checked_sub(*imm) {
                            *a = r;
                        } else {
                            *top = VmVal::from_i128(*a as i128 - *imm as i128);
                        }
                    }
                    VmVal::Byte(a) => {
                        let av = *a;
                        *top = match (av as i64).checked_sub(*imm) {
                            Some(r) => VmVal::Int(r),
                            None => VmVal::from_i128(av as i128 - *imm as i128),
                        };
                    }
                    _ => {
                        let lv = stack.pop().unwrap();
                        bin_op_fallback!(lv, VmVal::Int(*imm), eval_bin_sub);
                    }
                }
                pc = next_pc;
            }
            Op::ModImm(imm) => {
                let Some(top) = stack.last_mut() else {
                    bail_err!("VM stack underflow".to_string());
                };
                let m = *imm;
                match top {
                    VmVal::Int(a) if m > 0 => *a = a.rem_euclid(m),
                    VmVal::Byte(a) if m > 0 => {
                        let av = *a;
                        *top = VmVal::Int((av as i64).rem_euclid(m));
                    }
                    _ => {
                        let lv = stack.pop().unwrap();
                        bin_op_fallback!(lv, VmVal::Int(m), eval_bin_mod);
                    }
                }
                pc = next_pc;
            }

            // Hot fused local ops
            Op::LoadLocalBitAndImm { slot, imm } => {
                match &locals[local_base + *slot as usize] {
                    VmVal::Int(a) => stack.push(VmVal::Int(*a & *imm)),
                    VmVal::Byte(a) => stack.push(VmVal::Byte(*a & ((*imm & 0xFF) as u8))),
                    other => {
                        let lv = other.clone();
                        bin_op_fallback!(lv, VmVal::Int(*imm), eval_bin_bitand);
                    }
                }
                pc = next_pc;
            }
            Op::StoreLocalXorLocal { dst, src } => {
                let di = local_base + *dst as usize;
                let si = local_base + *src as usize;
                let fast = match (&locals[di], &locals[si]) {
                    (VmVal::Int(a), VmVal::Int(b)) => Some(VmVal::Int(*a ^ *b)),
                    (VmVal::Byte(a), VmVal::Byte(b)) => Some(VmVal::Byte(*a ^ *b)),
                    (VmVal::Byte(a), VmVal::Int(b)) => Some(VmVal::Byte(*a ^ ((*b & 0xFF) as u8))),
                    (VmVal::Int(a), VmVal::Byte(b)) => Some(VmVal::Byte(((*a & 0xFF) as u8) ^ *b)),
                    (VmVal::Bool(a), VmVal::Bool(b)) => Some(VmVal::Bool(*a ^ *b)),
                    _ => None,
                };
                if let Some(r) = fast {
                    locals[di] = r;
                } else {
                    let lv = locals[di].clone().into_value();
                    let rv = locals[si].clone().into_value();
                    match eval_bin_xor(&lv, &rv) {
                        Ok(v) => locals[di] = VmVal::from_value(v),
                        Err(cf) => bail_err!(cf.into_error_string()),
                    }
                }
                pc = next_pc;
            }
            Op::StoreLocalXorImm { slot, imm } => {
                let idx = local_base + *slot as usize;
                match &mut locals[idx] {
                    VmVal::Int(a) => *a ^= *imm,
                    VmVal::Byte(a) => *a ^= (*imm & 0xFF) as u8,
                    other => {
                        let lv = other.clone().into_value();
                        match eval_bin_xor(&lv, &Value::Int(*imm as i128)) {
                            Ok(v) => locals[idx] = VmVal::from_value(v),
                            Err(cf) => bail_err!(cf.into_error_string()),
                        }
                    }
                }
                pc = next_pc;
            }
            Op::StoreLocalShrImm { slot, shift } => {
                let idx = local_base + *slot as usize;
                match &mut locals[idx] {
                    VmVal::Int(a) => *a >>= *shift as u32,
                    VmVal::Byte(a) => {
                        *a = if *shift >= 8 { 0 } else { *a >> *shift };
                    }
                    other => {
                        let lv = other.clone().into_value();
                        match eval_bin_shr(lv, Value::Int(*shift as i128)) {
                            Ok(v) => locals[idx] = VmVal::from_value(v),
                            Err(cf) => bail_err!(cf.into_error_string()),
                        }
                    }
                }
                pc = next_pc;
            }
            Op::JumpIfLocalBitZero { slot, target, mask } => {
                let is_zero = match &locals[local_base + *slot as usize] {
                    VmVal::Int(a) => (*a & *mask) == 0,
                    VmVal::Byte(a) => (*a & ((*mask & 0xFF) as u8)) == 0,
                    other => {
                        let lv = other.clone().into_value();
                        match eval_bin_bitand(&lv, &Value::Int(*mask as i128)) {
                            Ok(masked) => values_equal(&masked, &Value::Int(0)),
                            Err(cf) => bail_err!(cf.into_error_string()),
                        }
                    }
                };
                pc = if is_zero { *target as usize } else { next_pc };
            }
            Op::JumpIfLocalZero { slot, target } => {
                let is_zero = match &locals[local_base + *slot as usize] {
                    VmVal::Int(a) => *a == 0,
                    VmVal::Byte(a) => *a == 0,
                    other => {
                        let lv = other.clone().into_value();
                        values_equal(&lv, &Value::Int(0))
                    }
                };
                pc = if is_zero { *target as usize } else { next_pc };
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
                stack.push(VmVal::Shared(Arc::new(Value::Tuple(vec![
                    lv.into_value(),
                    rv.into_value(),
                ]))));
                pc = next_pc;
            }
            Op::Neg => {
                let v = pop_stack!();
                match v {
                    VmVal::Int(n) => {
                        if let Some(r) = n.checked_neg() {
                            stack.push(VmVal::Int(r));
                        } else {
                            stack.push(VmVal::from_i128(-(n as i128)));
                        }
                    }
                    VmVal::Byte(b) => stack.push(VmVal::Int(-(b as i64))),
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
                    (VmVal::Byte(a), VmVal::Int(b)) => Some((*a as i64) == *b),
                    (VmVal::Int(a), VmVal::Byte(b)) => Some(*a == (*b as i64)),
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
                    (VmVal::Byte(a), VmVal::Int(b)) => Some((*a as i64) != *b),
                    (VmVal::Int(a), VmVal::Byte(b)) => Some(*a != (*b as i64)),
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
                let t = *target as usize;
                if t <= pc {
                    tick_step!();
                }
                pc = t;
            }
            Op::JumpIfFalse(target) => {
                let cond = pop_stack!();
                let ok = match cond.as_bool() {
                    Ok(b) => b,
                    Err(e) => bail_err!(e),
                };
                pc = if !ok { *target as usize } else { next_pc };
            }
            Op::JumpIfFalseKeep(target) => {
                let cond = pop_stack!();
                let ok = match cond.as_bool() {
                    Ok(b) => b,
                    Err(e) => bail_err!(e),
                };
                if !ok {
                    stack.push(VmVal::Bool(false));
                    pc = *target as usize;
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
                    pc = *target as usize;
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
                iters[iter_base + *iter_slot as usize] =
                    if let (Ok(s64), Ok(e64)) = (i64::try_from(s), i64::try_from(e)) {
                        if !*inclusive || e64 < i64::MAX {
                            let excl_end = if *inclusive { e64 + 1 } else { e64 };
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
                            inclusive: *inclusive,
                            exhausted: false,
                        }
                    };
                pc = next_pc;
            }
            Op::ForRangeNext {
                iter_slot,
                var_slot,
                exit_pc,
            } => {
                let go = match &mut iters[iter_base + *iter_slot as usize] {
                    IterState::RangeI64 { cur, end } => {
                        if *cur < *end {
                            let val = *cur;
                            *cur += 1;
                            if *var_slot != NO_SLOT {
                                locals[local_base + *var_slot as usize] = VmVal::Int(val);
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
                            if *var_slot != NO_SLOT {
                                locals[local_base + *var_slot as usize] = VmVal::from_i128(val);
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
                    pc = *exit_pc as usize;
                }
            }
            Op::ForIterInit { iter_slot } => {
                let raw = pop_stack!();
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
                                        out.push(Value::List(
                                            data[r * cols..(r + 1) * cols].to_vec(),
                                        ));
                                    }
                                    out
                                }
                                Value::Str(s) => {
                                    s.chars().map(|c| Value::Str(c.to_string())).collect()
                                }
                                other => bail_err!(format!(
                                    "value of type {} is not iterable",
                                    other.type_name()
                                )),
                            }
                        };
                        IterState::Items { items, idx: 0 }
                    }
                };
                iters[iter_base + *iter_slot as usize] = state;
                pc = next_pc;
            }
            Op::ForIterNext {
                iter_slot,
                var_slot,
                exit_pc,
            } => {
                let next_val = match &mut iters[iter_base + *iter_slot as usize] {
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
                    _ => bail_err!("invalid iterable iterator state".to_string()),
                };
                if let Some(v) = next_val {
                    tick_step!();
                    if *var_slot != NO_SLOT {
                        locals[local_base + *var_slot as usize] = v;
                    }
                    pc = next_pc;
                } else {
                    pc = *exit_pc as usize;
                }
            }
            Op::MakeList(n) => {
                let start = stack.len().saturating_sub(*n as usize);
                let out: Vec<Value> = stack.drain(start..).map(VmVal::into_value).collect();
                stack.push(VmVal::Shared(Arc::new(Value::List(out))));
                pc = next_pc;
            }
            Op::MakeTuple(n) => {
                let start = stack.len().saturating_sub(*n as usize);
                let out: Vec<Value> = stack.drain(start..).map(VmVal::into_value).collect();
                stack.push(VmVal::Shared(Arc::new(Value::Tuple(out))));
                pc = next_pc;
            }
            Op::MakeSet(n) => {
                let start = stack.len().saturating_sub(*n as usize);
                let out: Vec<Value> = stack.drain(start..).map(VmVal::into_value).collect();
                stack.push(VmVal::Shared(Arc::new(Value::Set(set_dedup(out)))));
                pc = next_pc;
            }
            Op::MakeMap(n) => {
                let start = stack.len().saturating_sub((*n as usize) * 2);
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
                stack.push(VmVal::Shared(Arc::new(Value::Map(m))));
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
                stack.push(VmVal::Shared(Arc::new(dist::make_range_value(
                    s, e, *inclusive,
                ))));
                pc = next_pc;
            }
            Op::ListNewCap { slot, cap } => {
                locals[local_base + *slot as usize] =
                    VmVal::Shared(Arc::new(Value::List(Vec::with_capacity(*cap as usize))));
                pc = next_pc;
            }
            Op::ListNewRangeCap { slot, iter_slot } => {
                let cap = match &iters[iter_base + *iter_slot as usize] {
                    IterState::RangeI64 { cur, end } => {
                        ((*end as i128) - (*cur as i128)).max(0).min(1_048_576) as usize
                    }
                    IterState::RangeI128 {
                        cur,
                        end,
                        inclusive,
                        ..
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
                locals[local_base + *slot as usize] =
                    VmVal::Shared(Arc::new(Value::List(Vec::with_capacity(cap))));
                pc = next_pc;
            }
            Op::ListPush { slot } => {
                let val = pop_stack!().into_value();
                match &mut locals[local_base + *slot as usize] {
                    VmVal::Shared(arc) => match Arc::make_mut(arc) {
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
                    stack.push(VmVal::Shared(Arc::new(stdlib::make_array_domain(bv, len))));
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
                let res = match &locals[local_base + *slot as usize] {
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
                            iv.as_i128().map(|len| {
                                VmVal::Shared(Arc::new(stdlib::make_array_domain(
                                    container.clone(),
                                    len as usize,
                                )))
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
                let res = match &locals[local_base + *slot as usize] {
                    VmVal::Shared(arc) => match arc.as_ref() {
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
                        Value::Matrix {
                            rows, cols, data, ..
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
                let target = &mut locals[local_base + *slot as usize];
                match target {
                    VmVal::Shared(arc) => match Arc::make_mut(arc) {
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
                let target = &mut locals[local_base + *slot as usize];
                match target {
                    VmVal::Shared(arc) => match Arc::make_mut(arc) {
                        Value::List(rows) => {
                            let i1 = if idx1 < 0 {
                                (rows.len() as i128 + idx1) as usize
                            } else {
                                idx1 as usize
                            };
                            let Some(row) = rows.get_mut(i1) else {
                                bail_err!(format!(
                                    "list index {idx1} out of bounds (len {})",
                                    rows.len()
                                ));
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
                                        bail_err!(format!(
                                            "list index {idx2} out of bounds (len {})",
                                            xs.len()
                                        ));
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
                        other => {
                            bail_err!(format!("cannot index-assign into {}", other.type_name()))
                        }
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
                let field = &cur_chunk.names[*field_idx as usize];
                match session.eval_field(bv, field) {
                    Ok(v) => stack.push(VmVal::from_value(v)),
                    Err(cf) => bail_err!(cf.into_error_string()),
                }
                pc = next_pc;
            }
            Op::FieldSetLocal { slot, field_idx } => {
                let val = pop_stack!().into_value();
                let field = &cur_chunk.names[*field_idx as usize];
                match &mut locals[local_base + *slot as usize] {
                    VmVal::Shared(arc) => match Arc::make_mut(arc) {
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
                    Ok(n) => stack.push(VmVal::from_i128(n as i128)),
                    Err(e) => bail_err!(e),
                }
                pc = next_pc;
            }
            Op::LenLocal(slot) => {
                let res = match &locals[local_base + *slot as usize] {
                    VmVal::Shared(arc) => math::value_len(arc.as_ref()),
                    other => Err(format!("len() unsupported for {}", other.type_name())),
                };
                match res {
                    Ok(n) => stack.push(VmVal::from_i128(n as i128)),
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
                if items.len() != *n as usize {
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
                    let m = if *msg_idx == NO_MSG {
                        "assertion failed"
                    } else {
                        cur_chunk.names[*msg_idx as usize].as_str()
                    };
                    bail_err!(format!("assertion failed: {m}"));
                }
                pc = next_pc;
            }
            Op::Print(n) => {
                let n_usize = *n as usize;
                let start = stack.len().saturating_sub(n_usize);
                let mut parts = Vec::with_capacity(n_usize);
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
                let n_usize = *n as usize;
                let start = stack.len().saturating_sub(n_usize);
                if session.suppress_logs {
                    stack.truncate(start);
                } else {
                    let mut parts = Vec::with_capacity(n_usize);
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
                let fn_id_usize = *fn_id as usize;
                let no_overrides = session.using_stack.is_empty();
                let overridden = if no_overrides {
                    false
                } else {
                    let name = &cur_chunk.names[*name_idx as usize];
                    using_overrides_name(session, name)
                };
                let target_chunk = if !overridden {
                    chunks.get(fn_id_usize).and_then(|c| c.as_ref())
                } else {
                    None
                };
                if let Some(callee_chunk) = target_chunk {
                    let argc = *argc as usize;
                    let callee = callee_chunk.as_ref();

                    // Pure fn(Byte) -> Byte lazy LUT fast path (disabled when using_stack non-empty or @constant_time)
                    let mut next_lut_fill: Option<(usize, u8)> = None;
                    if callee.pure_byte_lut_eligible && argc == 1 && no_overrides {
                        if let Some(arg_val) = stack.last() {
                            if let Ok(input_b) = arg_val.as_u8() {
                                if let Some(Some(lut)) = session.vm_byte_luts.get(fn_id_usize) {
                                    if let Some(cached) = lut[input_b as usize] {
                                        tick_step!();
                                        *stack.last_mut().unwrap() = VmVal::Byte(cached);
                                        pc = next_pc;
                                        continue;
                                    }
                                }
                                next_lut_fill = Some((fn_id_usize, input_b));
                            }
                        }
                    }

                    tick_step!();
                    if frames.len() >= MAX_CALL_DEPTH {
                        bail_err!("call stack overflow".to_string());
                    }
                    let arg_start = stack.len().saturating_sub(argc);
                    let new_local_base = locals.len();
                    let new_iter_base = iters.len();
                    locals.resize(new_local_base + callee.num_locals, VmVal::Uninit);
                    let copy_n = argc.min(callee.params);
                    for i in 0..copy_n {
                        let mut v = std::mem::replace(&mut stack[arg_start + i], VmVal::Unit);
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
                        lut_fill: cur_lut_fill,
                    });
                    cur_id = fn_id_usize;
                    cur_chunk = callee;
                    local_base = new_local_base;
                    iter_base = new_iter_base;
                    cur_lut_fill = next_lut_fill;
                    pc = 0;
                } else {
                    let name = &cur_chunk.names[*name_idx as usize];
                    let arg_start = stack.len().saturating_sub(*argc as usize);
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
                let name = &cur_chunk.names[*name_idx as usize];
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
                                        stack.push(VmVal::from_i128(v));
                                    }
                                    pc = next_pc;
                                    continue;
                                }
                                None => {
                                    bail_err!(format!("sbox {name} index {idx} out of bounds"))
                                }
                            }
                        }
                    }
                }
                let arg_start = stack.len().saturating_sub(*argc as usize);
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
                let method = &cur_chunk.names[*name_idx as usize];
                flush_budget!();
                let res = if matches!(
                    recv,
                    Value::List(_) | Value::Bytes(_) | Value::Matrix { .. }
                ) {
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
                let arg_start = stack.len().saturating_sub(*argc as usize);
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
                if let Some((fid, in_b)) = cur_lut_fill {
                    if let VmVal::Byte(out_b) = ret_val {
                        store_byte_lut(session, fid, in_b, out_b);
                    }
                }
                if let Some(frame) = frames.pop() {
                    locals.truncate(local_base);
                    iters.truncate(iter_base);
                    local_base = frame.local_base;
                    iter_base = frame.iter_base;
                    cur_id = frame.chunk_id;
                    cur_chunk = chunks[cur_id].as_ref().unwrap().as_ref();
                    cur_lut_fill = frame.lut_fill;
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vmval_and_op_are_compact_16_bytes() {
        assert!(
            std::mem::size_of::<VmVal>() <= 16,
            "VmVal size is {} bytes (expected <= 16)",
            std::mem::size_of::<VmVal>()
        );
        assert!(
            std::mem::size_of::<Op>() <= 16,
            "Op size is {} bytes (expected <= 16)",
            std::mem::size_of::<Op>()
        );
    }
}
