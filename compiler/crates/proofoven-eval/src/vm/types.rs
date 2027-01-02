use crate::value::Value;
use proofoven_syntax::{Attr, Expr, TypeExpr};
use std::sync::Arc;

pub const MAX_CALL_DEPTH: usize = 16_384;
pub const MAX_LUT_FUNCTIONS: usize = 256;

pub(super) const NO_SLOT: u32 = u32::MAX;
pub(super) const NO_MSG: u32 = u32::MAX;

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
    LoadGlobalOrIdentStr(u32),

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
    EnsureBool,
    Inv,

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
    EqLit,
    NeLit,
    LtLit,
    LeLit,
    GtLit,
    GeLit,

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
    ListNewRangeCap { slot: u32, iter_slot: u16, check_cap: bool },
    ListPush { slot: u32 },
    IndexGet,
    IndexLocalGet { slot: u32 },
    IndexLocalGet2 { slot: u32 },
    IndexSetLocal { slot: u32 },
    IndexSet2Local { slot: u32 },
    PlaceSetLocal { slot: u32, plan_idx: u32 },
    FieldGet(u32),
    FieldSetLocal { slot: u32, field_idx: u32 },
    Slice { has_start: bool, has_end: bool, inclusive: bool },
    Len,
    LenLocal(u32),
    UnpackTuple(u32),
    ToByte,
    ToByteLossy,
    CoerceType(u32),

    Assert { msg_idx: u32 },
    Print(u32),
    Log(u32),

    CallDirect { fn_id: u32, name_idx: u32, argc: u16 },
    CallBuiltinDirect { site_idx: u32, argc: u16 },
    CallGlobalField { mod_idx: u32, field_idx: u32, argc: u16 },
    StoreLocalPush { slot: u32, site_idx: u32 },
    CallGlobal { name_idx: u32, argc: u16 },
    CallMethod1 { name_idx: u32 },
    CallValue { argc: u16 },
    Return,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BuiltinDispatch {
    Byte1,
    Len1,
    XorBytes2,
    Push2,
    TextBytes,
    Math,
    Lattice,
    Dist,
    Crypto,
    Frontier,
    PkSymExtra,
    TracePrimitives,
    Legacy,
    Generic,
}

#[derive(Debug, Clone)]
pub struct BuiltinCallSite {
    pub root: String,
    pub fields: Vec<String>,
    pub builtin: &'static str,
    pub dispatch: BuiltinDispatch,
    /// For each argument position: `Some(slot)` if the argument is a pure read of
    /// an always-initialized local variable (read directly from `locals` without
    /// pushing onto the operand stack); `None` if evaluated onto `stack`.
    pub arg_slots: Vec<Option<u32>>,
    /// Number of arguments evaluated onto `stack` (`arg_slots.iter().filter(|x| x.is_none()).count()`).
    pub stack_argc: usize,
}

impl BuiltinCallSite {
    #[inline]
    pub(super) fn matches_root_value(&self, root_val: &Value) -> bool {
        let mut cur = root_val;
        for field in &self.fields {
            match cur {
                Value::Map(m) => match m.get(field.as_str()) {
                    Some(v) => cur = v,
                    None => return false,
                },
                _ => return false,
            }
        }
        match cur {
            Value::BuiltinFn(s) => s.as_str() == self.builtin,
            Value::Map(m) => {
                matches!(m.get("__call"), Some(Value::Str(s)) if s.as_str() == self.builtin)
            }
            _ => false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VmPlaceStep {
    Index,
    Field(u32),
}

#[derive(Debug, Clone)]
pub struct BytecodeChunk {
    pub name: String,
    pub code: Vec<Op>,
    pub consts: Vec<VmVal>,
    pub names: Vec<String>,
    pub builtin_sites: Vec<BuiltinCallSite>,
    pub type_exprs: Vec<TypeExpr>,
    pub place_plans: Vec<Vec<VmPlaceStep>>,
    pub num_locals: usize,
    pub num_iters: usize,
    pub params: usize,
    pub required_params: usize,
    pub param_has_default: Vec<bool>,
    pub param_is_byte: Vec<bool>,
    pub param_is_bits8: Vec<bool>,
    pub param_types: Vec<Option<TypeExpr>>,
    pub ret_is_byte: bool,
    pub ret_is_bits8: bool,
    pub ret_type: Option<TypeExpr>,
    pub has_non_byte_param_coercion: bool,
    pub has_non_byte_ret_coercion: bool,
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
    pub(super) fn as_bool(&self) -> Result<bool, String> {
        match self {
            VmVal::Bool(b) => Ok(*b),
            VmVal::Uninit | VmVal::Unit => Err("expected Bool, got Unit".to_string()),
            VmVal::Byte(_) => Err("expected Bool, got Byte".to_string()),
            VmVal::Int(_) | VmVal::BigInt128(_) => Err("expected Bool, got Int".to_string()),
            VmVal::Shared(arc) => arc.as_bool(),
        }
    }

    #[inline(always)]
    pub(super) fn as_i128(&self) -> Result<i128, String> {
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
    pub(super) fn as_u8_wrapping(&self) -> Result<u8, String> {
        match self {
            VmVal::Byte(b) => Ok(*b),
            VmVal::Int(n) => Ok((*n & 0xFF) as u8),
            VmVal::BigInt128(n) => Ok((**n & 0xFF) as u8),
            VmVal::Shared(arc) => arc.as_u8_wrapping(),
            VmVal::Bool(_) => Err("expected Byte/Int, got Bool".to_string()),
            VmVal::Unit | VmVal::Uninit => Err("expected Byte/Int, got Unit".to_string()),
        }
    }

    #[inline(always)]
    pub(super) fn as_u8(&self) -> Result<u8, String> {
        match self {
            VmVal::Byte(b) => Ok(*b),
            VmVal::Int(n) if (0..=255).contains(n) => Ok(*n as u8),
            VmVal::Int(n) => Err(format!("Byte value out of range: {n} is not in 0..=255")),
            VmVal::BigInt128(n) if (0..=255).contains(&**n) => Ok(**n as u8),
            VmVal::BigInt128(n) => Err(format!("Byte value out of range: {n} is not in 0..=255")),
            VmVal::Shared(arc) => arc.as_u8(),
            VmVal::Bool(_) => Err("expected Byte/Int, got Bool".to_string()),
            VmVal::Unit | VmVal::Uninit => Err("expected Byte/Int, got Unit".to_string()),
        }
    }

    #[inline]
    pub(super) fn type_name(&self) -> &'static str {
        match self {
            VmVal::Uninit | VmVal::Unit => "Unit",
            VmVal::Bool(_) => "Bool",
            VmVal::Byte(_) => "Byte",
            VmVal::Int(_) | VmVal::BigInt128(_) => "Int",
            VmVal::Shared(arc) => arc.type_name(),
        }
    }
}

pub(super) enum IterState {
    Empty,
    RangeI64 { cur: i64, end: i64 },
    RangeI128 { cur: i128, end: i128, inclusive: bool, exhausted: bool },
    RangeValue {
        cur: i128,
        start: i128,
        end: i128,
        inclusive: bool,
        step: i128,
        done: bool,
    },
    ItemsArc { arc: Arc<Value>, idx: usize },
    Items { items: Vec<Value>, idx: usize },
}

pub(super) struct Frame {
    pub(super) chunk_id: usize,
    pub(super) pc: usize,
    pub(super) local_base: usize,
    pub(super) iter_base: usize,
    pub(super) lut_fill: Option<(usize, u8)>,
    pub(super) site_checked_mask: u64,
    pub(super) site_fast_mask: u64,
}

pub(super) struct LoopCtx {
    pub(super) continue_target: Option<u32>,
    pub(super) continue_patches: Vec<usize>,
    pub(super) break_patches: Vec<usize>,
    pub(super) break_result_slot: Option<u32>,
}
