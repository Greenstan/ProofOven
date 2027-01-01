use crate::eval::{
    coerce_for_type_expr, eval_bin_add, eval_bin_bitand, eval_bin_bitor, eval_bin_clmul,
    eval_bin_cmp, eval_bin_cmp_with_literal, eval_bin_concat, eval_bin_div, eval_bin_in,
    eval_bin_inter, eval_bin_mod, eval_bin_mul, eval_bin_pow, eval_bin_rotl, eval_bin_rotr,
    eval_bin_shl, eval_bin_shr, eval_bin_sub, eval_bin_union, eval_bin_xor,
    comparison_allows_literal, eval_unary_bitnot, eval_unary_neg, extract_nested_lhs_path,
    is_bits8_type_with_aliases, is_scalar_byte_type_with_aliases, type_needs_non_byte_coercion,
    EvalSession, FnDef, LhsStep, ProtocolDef, SBoxDef,
};
use crate::stdlib::{
    self, bigint_to_be_bytes_fixed, bigint_to_value, dist, math, parse_raw_bigint, set_dedup,
    try_values_equal, values_equal, values_equal_with_literal,
};
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use proofoven_syntax::{Attr, BinOp, CallArg, Expr, Pattern, Spanned, Stmt, TypeExpr, UnaryOp};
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
    FieldGet(u32),
    FieldSetLocal { slot: u32, field_idx: u32 },
    Slice { has_start: bool, has_end: bool },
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
    fn matches_root_value(&self, root_val: &Value) -> bool {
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

#[derive(Debug, Clone)]
pub struct BytecodeChunk {
    pub name: String,
    pub code: Vec<Op>,
    pub consts: Vec<VmVal>,
    pub names: Vec<String>,
    pub builtin_sites: Vec<BuiltinCallSite>,
    pub type_exprs: Vec<TypeExpr>,
    pub num_locals: usize,
    pub num_iters: usize,
    pub params: usize,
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
    fn as_u8_wrapping(&self) -> Result<u8, String> {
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
    fn as_u8(&self) -> Result<u8, String> {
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
    RangeValue {
        cur: i128,
        start: i128,
        end: i128,
        inclusive: bool,
        reversed: bool,
        done: bool,
    },
    ItemsArc { arc: Arc<Value>, idx: usize },
    Items { items: Vec<Value>, idx: usize },
}

struct Frame {
    chunk_id: usize,
    pc: usize,
    local_base: usize,
    iter_base: usize,
    lut_fill: Option<(usize, u8)>,
    site_checked_mask: u64,
    site_fast_mask: u64,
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

fn extract_ident_field_path(expr: &Expr) -> Option<(&str, Vec<&str>)> {
    let mut fields = Vec::new();
    let mut cur = expr;
    while let Expr::Field { base, field } = cur {
        fields.push(field.as_str());
        cur = &base.node;
    }
    if let Expr::Ident(root) = cur {
        fields.reverse();
        Some((root.as_str(), fields))
    } else {
        None
    }
}

fn lookup_stdlib_arg_order_path(
    full: &str,
) -> Option<&'static proofoven_ir::stdlib_api::StdlibArgOrderSpec> {
    if let Some(spec) = proofoven_ir::stdlib_api::lookup_arg_order(full) {
        return Some(spec);
    }
    if let Some((_, method)) = full.rsplit_once('.') {
        if let Some((owner, _)) = full.rsplit_once('.').and_then(|(prefix, _)| prefix.rsplit_once('.')) {
            let two = format!("{owner}.{method}");
            if let Some(spec) = proofoven_ir::stdlib_api::lookup_arg_order(&two) {
                return Some(spec);
            }
        }
        if let Some((owner, _)) = full.split_once('.') {
            let two = format!("{owner}.{method}");
            if let Some(spec) = proofoven_ir::stdlib_api::lookup_arg_order(&two) {
                return Some(spec);
            }
        }
    }
    None
}

/// Lower named arguments for a canonical stdlib API into positional canonical
/// order so bytecode compilation remains possible for Step 8b call sites.
fn lower_named_stdlib_args(path: &str, args: &[CallArg]) -> Option<Vec<CallArg>> {
    use proofoven_ir::stdlib_api::canonical_named_param;
    let spec = lookup_stdlib_arg_order_path(path)?;
    let mut positional: Vec<&CallArg> = Vec::new();
    let mut named: Vec<(&'static str, &CallArg)> = Vec::new();
    for a in args {
        if let Some(name) = &a.name {
            let canonical = canonical_named_param(spec, name)?;
            if named.iter().any(|(k, _)| *k == canonical) {
                return None;
            }
            named.push((canonical, a));
        } else {
            positional.push(a);
        }
    }
    if positional.len() > spec.params.len() {
        return None;
    }
    let mut out = Vec::with_capacity(spec.params.len());
    for (idx, param) in spec.params.iter().enumerate() {
        let picked = named
            .iter()
            .find(|(k, _)| k == param)
            .map(|(_, a)| *a)
            .or_else(|| positional.get(idx).copied());
        if let Some(a) = picked {
            out.push(CallArg {
                name: None,
                value: a.value.clone(),
            });
        } else {
            return None;
        }
    }
    Some(out)
}

fn resolve_stdlib_callable(root: &str, fields: &[&str]) -> Option<&'static str> {
    let mut cur: &'static Value = stdlib::lookup_stdlib(root)?;
    for &f in fields {
        match cur {
            Value::Map(m) => cur = m.get(f)?,
            _ => return None,
        }
    }
    match cur {
        Value::BuiltinFn(canonical) => {
            if canonical.contains(':') {
                return None;
            }
            Some(canonical.as_str())
        }
        Value::Map(m) => match m.get("__call") {
            Some(Value::Str(target)) => Some(target.as_str()),
            _ => None,
        },
        _ => None,
    }
}

fn classify_builtin_dispatch(builtin: &'static str, argc: u16) -> BuiltinDispatch {
    if builtin.starts_with("self_hosted:") || stdlib::self_hosted::is_self_hosted_builtin(builtin) {
        return BuiltinDispatch::Generic;
    }
    if builtin == "Byte" && argc == 1 {
        return BuiltinDispatch::Byte1;
    }
    if builtin == "len" && argc == 1 {
        return BuiltinDispatch::Len1;
    }
    if builtin == "xor_bytes" && argc == 2 {
        return BuiltinDispatch::XorBytes2;
    }
    if (builtin == "push" || builtin == "append") && argc == 2 {
        return BuiltinDispatch::Push2;
    }
    if let Some((prefix, _)) = builtin.split_once('.') {
        return match prefix {
            "Lattice" => BuiltinDispatch::Lattice,
            "Alpha26" | "Hex" | "Utf8" | "io" => BuiltinDispatch::TextBytes,
            "AES128"
            | "AES_GCM"
            | "ChaCha20_Poly1305"
            | "AES_CMAC"
            | "AES_CFB"
            | "AES_OFB"
            | "AES_CTR"
            | "ChaCha20"
            | "MLKEM"
            | "P256"
            | "Ristretto255"
            | "BLS12_381"
            | "Shamir"
            | "ElGamal"
            | "Rabin"
            | "GoldwasserMicali"
            | "Paillier"
            | "ZKP"
            | "SigmaBullets"
            | "Poseidon2" => BuiltinDispatch::Crypto,
            "TraitorTracing"
            | "BroadcastEnc"
            | "IPFE"
            | "ABE"
            | "PuncturedPRF"
            | "iO"
            | "VDF"
            | "TLP"
            | "FROST"
            | "AdaptorSig"
            | "PathORAM" => BuiltinDispatch::Frontier,
            "RSA_OAEP" | "RSA_PSS" | "SPECK" | "Ascon" => BuiltinDispatch::PkSymExtra,
            "Caesar"
            | "Vigenere"
            | "Atbash"
            | "Affine"
            | "Playfair"
            | "Hill"
            | "Enigma"
            | "DES"
            | "TDES"
            | "TripleDES"
            | "RC4"
            | "MD5"
            | "SHA1"
            | "DSA"
            | "LFSR"
            | "RSA_textbook"
            | "AES_ECB"
            | "AES_CBC" => BuiltinDispatch::Legacy,
            _ => BuiltinDispatch::Generic,
        };
    }
    match builtin {
        "SHA256"
        | "SHA3_256"
        | "HMAC_SHA256"
        | "BLAKE3"
        | "Poseidon2"
        | "RandomOracle"
        | "goldreich_levin_bit"
        | "merkle_root"
        | "batch_ec_mul" => BuiltinDispatch::Crypto,
        "to_bytes_be"
        | "to_bytes_le"
        | "from_bytes_be"
        | "from_bytes_le"
        | "to_bits"
        | "from_bits"
        | "chunks"
        | "reshape"
        | "flatten"
        | "pad_pkcs7"
        | "unpad_pkcs7"
        | "pad_10star"
        | "transcript_encode"
        | "xor_bytes"
        | "__bit_slice" => BuiltinDispatch::TextBytes,
        "crt"
        | "egcd"
        | "mod_inv"
        | "mod_pow"
        | "is_prime"
        | "gcd"
        | "lcm"
        | "totient"
        | "is_primitive_root"
        | "find_generator"
        | "sum"
        | "prod"
        | "zip"
        | "len"
        | "map"
        | "map2d"
        | "map_deep"
        | "filter"
        | "fold"
        | "range"
        | "abs"
        | "min"
        | "max"
        | "GF"
        | "Z"
        | "Matrix"
        | "gf_mul"
        | "transpose"
        | "mat_mul"
        | "det"
        | "inv"
        | "rref"
        | "poly_eval"
        | "lagrange_interp"
        | "ntt"
        | "intt"
        | "push"
        | "append"
        | "reverse"
        | "reversed"
        | "sort"
        | "keys"
        | "values"
        | "str"
        | "int"
        | "float"
        | "bytes"
        | "bits"
        | "set"
        | "list"
        | "diff"
        | "set_diff"
        | "is_subset"
        | "is_superset"
        | "sym_diff"
        | "rotl"
        | "rotr" => BuiltinDispatch::Math,
        "uniform"
        | "bernoulli"
        | "cbd"
        | "discrete_gauss"
        | "laplace"
        | "choose"
        | "tvd"
        | "shannon_entropy"
        | "entropy"
        | "min_entropy"
        | "hist" => BuiltinDispatch::Dist,
        "SHA256_trace" | "AES128_trace" | "ChaCha20_trace" | "NTT_trace" => {
            BuiltinDispatch::TracePrimitives
        }
        "Lattice" => BuiltinDispatch::Lattice,
        _ => BuiltinDispatch::Generic,
    }
}

#[inline]
fn dispatch_stdlib_builtin(
    dispatch: BuiltinDispatch,
    builtin: &str,
    args: &[Value],
    session: &mut EvalSession,
) -> Result<Value, String> {
    // Step 8b deprecation guards and argument-order normalization must match
    // the generic `call_builtin` path for AST/VM parity.
    if proofoven_ir::stdlib_api::lookup_arg_order(builtin).is_some()
        || proofoven_ir::stdlib_api::lookup_alias(builtin).is_some_and(|a| a.deprecated)
    {
        return stdlib::call_builtin_ordered(builtin, args, &[], session);
    }
    let opt = match dispatch {
        BuiltinDispatch::Crypto => stdlib::crypto::call(builtin, args, &[], session),
        BuiltinDispatch::Math | BuiltinDispatch::Len1 | BuiltinDispatch::Push2 => {
            stdlib::math::call(builtin, args, &[], session)
        }
        BuiltinDispatch::Lattice => stdlib::lattice::call(builtin, args, &[], session),
        BuiltinDispatch::TextBytes | BuiltinDispatch::XorBytes2 => {
            stdlib::text_bytes::call(builtin, args, &[], session)
        }
        BuiltinDispatch::Frontier => stdlib::frontier::call(builtin, args, &[], session),
        BuiltinDispatch::Dist => stdlib::dist::call(builtin, args, &[], session),
        BuiltinDispatch::PkSymExtra => stdlib::pk_sym_extra::call(builtin, args, &[], session),
        BuiltinDispatch::TracePrimitives => {
            stdlib::trace_primitives::call(builtin, args, &[], session)
        }
        BuiltinDispatch::Legacy => stdlib::legacy::call(builtin, args, &[], session),
        BuiltinDispatch::Byte1 | BuiltinDispatch::Generic => None,
    };
    match opt {
        Some(res) => res,
        None => stdlib::call_builtin_ordered(builtin, args, &[], session),
    }
}

#[inline(always)]
fn with_value_ref<R>(v: &VmVal, f: impl FnOnce(&Value) -> R) -> R {
    match v {
        VmVal::Shared(arc) => f(arc.as_ref()),
        VmVal::Uninit | VmVal::Unit => f(&Value::Unit),
        VmVal::Bool(b) => f(&Value::Bool(*b)),
        VmVal::Byte(b) => f(&Value::Byte(*b)),
        VmVal::Int(n) => f(&Value::Int(*n as i128)),
        VmVal::BigInt128(n) => f(&Value::Int(**n)),
    }
}

#[inline]
fn is_heavy_to_clone(v: &Value) -> bool {
    match v {
        Value::Map(_)
        | Value::Matrix { .. }
        | Value::Lattice(_)
        | Value::BigInt(_)
        | Value::ModInt { .. } => true,
        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => !xs.is_empty(),
        Value::Bytes(bs) => bs.len() >= 32,
        Value::Str(s) => s.len() >= 32,
        _ => false,
    }
}

struct Compiler<'a> {
    fn_ids: &'a BTreeMap<String, usize>,
    type_aliases: &'a BTreeMap<String, TypeExpr>,
    code: Vec<Op>,
    consts: Vec<Value>,
    names: Vec<String>,
    name_map: BTreeMap<String, u32>,
    builtin_sites: Vec<BuiltinCallSite>,
    type_exprs: Vec<TypeExpr>,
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
        type_aliases: &'a BTreeMap<String, TypeExpr>,
    ) -> Self {
        Self {
            fn_ids,
            type_aliases,
            code: Vec::new(),
            consts: Vec::new(),
            names: Vec::new(),
            name_map: BTreeMap::new(),
            builtin_sites: Vec::new(),
            type_exprs: Vec::new(),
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
                    // EVL-28: If `Z_<ident>` / `F_<ident>` references a local variable `<ident>`,
                    // bail out of VM compilation so the tree-walker resolves `<ident>` in local scope.
                    if let Some(suffix) = name.strip_prefix("Z_").or_else(|| name.strip_prefix("F_")) {
                        if !suffix.is_empty()
                            && !suffix.bytes().all(|b| b.is_ascii_digit())
                            && self.lookup_local(suffix).is_some()
                        {
                            return None;
                        }
                    }
                    let name_idx = self.intern_name(name)?;
                    self.emit(Op::LoadGlobal(name_idx));
                }
                Some(())
            }
            Expr::Unary { op, expr } => {
                if *op == UnaryOp::Inv {
                    // Function/matrix/symbolic inversion needs session-aware resolution
                    // (including E_INVERSE_NOT_FOUND wrapping for unknown targets), so leave
                    // non-local targets to the tree-walker.
                    if matches!(&expr.node, Expr::Field { .. }) {
                        return None;
                    }
                    if let Expr::Ident(name) = &expr.node {
                        if self.lookup_local(name).is_none() {
                            return None;
                        }
                    }
                }
                self.compile_expr(expr)?;
                match op {
                    UnaryOp::Neg => self.emit(Op::Neg),
                    UnaryOp::BitNot => self.emit(Op::BitNot),
                    UnaryOp::Not => self.emit(Op::Not),
                    UnaryOp::Inv => self.emit(Op::Inv),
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

                if matches!(
                    op,
                    BinOp::Indist
                        | BinOp::IndistComp
                        | BinOp::IndistStat
                        | BinOp::IndistPerf
                        | BinOp::IsNotion
                        | BinOp::Tensor
                        | BinOp::After
                ) {
                    // Proof-only operators: let the tree-walker produce the diagnostic.
                    return None;
                }
                self.compile_expr(lhs)?;
                self.compile_expr(rhs)?;
                let literal_cmp = comparison_allows_literal(&lhs.node, &rhs.node);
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
                    BinOp::Indist
                    | BinOp::IndistComp
                    | BinOp::IndistStat
                    | BinOp::IndistPerf
                    | BinOp::IsNotion => Op::Indist,
                    BinOp::Tensor | BinOp::After => Op::Tensor,
                    BinOp::Eq => if literal_cmp { Op::EqLit } else { Op::Eq },
                    BinOp::Ne => if literal_cmp { Op::NeLit } else { Op::Ne },
                    BinOp::Lt => if literal_cmp { Op::LtLit } else { Op::Lt },
                    BinOp::Le => if literal_cmp { Op::LeLit } else { Op::Le },
                    BinOp::Gt => if literal_cmp { Op::GtLit } else { Op::Gt },
                    BinOp::Ge => if literal_cmp { Op::GeLit } else { Op::Ge },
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
                            if self.lookup_local(s).is_some() {
                                self.compile_expr(k)?;
                            } else {
                                let c = self.intern_const(Value::Str(s.clone()))?;
                                self.emit(Op::LoadConst(c));
                            }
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
            | Expr::Realizes { .. }
            | Expr::Indiff { .. } => None,
        }
    }

    fn compile_call(
        &mut self,
        callee: &Spanned<Expr>,
        using: &[(String, Spanned<Expr>)],
        args: &[CallArg],
    ) -> Option<()> {
        if !using.is_empty() {
            return None;
        }
        let had_positional = args.iter().any(|a| a.name.is_none());
        let callee_path = extract_ident_field_path(&callee.node).map(|(root, fields)| {
            if fields.is_empty() {
                root.to_string()
            } else {
                format!("{root}.{}", fields.join("."))
            }
        });
        if had_positional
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
        let args = if args.iter().any(|a| a.name.is_some()) {
            let full = callee_path?;
            lowered_args = lower_named_stdlib_args(&full, args)?;
            &lowered_args[..]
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
                if !self.fn_ids.contains_key(root) {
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

pub fn try_compile_fn(
    name: &str,
    def: &FnDef,
    fn_ids: &BTreeMap<String, usize>,
    type_aliases: &BTreeMap<String, TypeExpr>,
) -> Option<BytecodeChunk> {
    if def.env.is_some() {
        return None;
    }
    let mut c = Compiler::new(fn_ids, type_aliases);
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
    let param_types: Vec<Option<TypeExpr>> = def
        .params
        .iter()
        .map(|p| {
            if type_needs_non_byte_coercion(p.ty.as_ref(), type_aliases) {
                p.ty.clone()
            } else {
                None
            }
        })
        .collect();
    let has_non_byte_param_coercion = param_types.iter().any(|t| t.is_some());
    let ret_is_byte = is_scalar_byte_type_with_aliases(def.ret.as_ref(), type_aliases);
    let ret_is_bits8 = is_bits8_type_with_aliases(def.ret.as_ref(), type_aliases);
    let ret_type = if type_needs_non_byte_coercion(def.ret.as_ref(), type_aliases) {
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
        num_locals: c.num_locals,
        num_iters: c.max_iters,
        params: def.params.len(),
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
            | "bits"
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
            Value::ProtocolRef(_)
                | Value::PartyViewVal(_)
                | Value::Inverse { .. }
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
                | Op::CoerceType(_)
                | Op::CallValue { .. }
                | Op::CallMethod1 { .. }
                | Op::CallGlobalField { .. } => {
                    ok = false;
                    break;
                }
                Op::StoreLocalPush { site_idx, .. } => {
                    let site = &chunk.builtin_sites[*site_idx as usize];
                    if !is_pure_global_callee(&site.root, root_scope, sboxes, stubs, protocols) {
                        ok = false;
                        break;
                    }
                    if root_scope.contains_key(&site.root) {
                        gdeps.insert(site.root.clone());
                    }
                }
                Op::CallBuiltinDirect { site_idx, .. } => {
                    let site = &chunk.builtin_sites[*site_idx as usize];
                    if site.fields.is_empty() {
                        if !is_pure_global_callee(&site.root, root_scope, sboxes, stubs, protocols)
                        {
                            ok = false;
                            break;
                        }
                        if root_scope.contains_key(&site.root) {
                            gdeps.insert(site.root.clone());
                        }
                    } else {
                        if !is_pure_stdlib_call(site.builtin)
                            || site.root == "io"
                            || stubs.contains_key(&site.root)
                            || protocols.contains_key(&site.root)
                            || root_scope
                                .get(&site.root)
                                .is_some_and(|v| !site.matches_root_value(v))
                        {
                            ok = false;
                            break;
                        }
                        if root_scope.contains_key(&site.root) {
                            gdeps.insert(site.root.clone());
                        }
                    }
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
                    if let Some(suffix) = name.strip_prefix("Z_").or_else(|| name.strip_prefix("F_")) {
                        if !suffix.is_empty() && !suffix.bytes().all(|b| b.is_ascii_digit()) {
                            gdeps.insert(suffix.to_string());
                        }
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
            && !arc_chunk.has_non_byte_param_coercion
            && !arc_chunk.has_non_byte_ret_coercion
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
    match with_value_ref(&lv, |l| with_value_ref(&rv, |r| eval_bin_cmp(op, l, r))) {
        Ok(v) => {
            stack.push(VmVal::from_value(v));
            Ok(())
        }
        Err(cf) => Err(cf.into_error_string()),
    }
}

fn call_cmp_literal_fallback(
    stack: &mut Vec<VmVal>,
    lv: VmVal,
    rv: VmVal,
    op: BinOp,
) -> Result<(), String> {
    match with_value_ref(&lv, |l| with_value_ref(&rv, |r| eval_bin_cmp_with_literal(op, l, r))) {
        Ok(v) => {
            stack.push(VmVal::from_value(v));
            Ok(())
        }
        Err(cf) => Err(cf.into_error_string()),
    }
}

fn vm_eq_fallback(lv: &VmVal, rv: &VmVal, literal: bool) -> Result<bool, String> {
    with_value_ref(lv, |l| {
        with_value_ref(rv, |r| {
            if literal {
                values_equal_with_literal(l, r)
            } else {
                try_values_equal(l, r)
            }
        })
    })
}

#[cold]
#[inline(never)]
fn call_bin_fallback(
    stack: &mut Vec<VmVal>,
    lv: VmVal,
    rv: VmVal,
    func: fn(&Value, &Value) -> Result<Value, crate::eval::ControlFlow>,
) -> Result<(), String> {
    match with_value_ref(&lv, |l| with_value_ref(&rv, |r| func(l, r))) {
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
fn lookup_global_ref<'a>(session: &'a EvalSession, name: &str) -> Option<&'a Value> {
    for u in session.using_stack.iter().rev() {
        if let Some(v) = u.get(name) {
            return Some(v);
        }
    }
    if let Some(v) = session.scopes.first().and_then(|s| s.get(name)) {
        return Some(v);
    }
    stdlib::lookup_stdlib(name)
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
    if let Some(v) = session.resolve_dynamic_mod_ring(name) {
        return Some(v);
    }
    stdlib::lookup_stdlib(name).cloned()
}

#[inline]
fn classify_global_callee(session: &EvalSession, name: &str) -> Option<BorrowedCallee> {
    for u in session.using_stack.iter().rev() {
        if let Some(v) = u.get(name) {
            return Some(classify_callee_ref(v));
        }
    }
    if let Some(v) = session.scopes.first().and_then(|s| s.get(name)) {
        return Some(classify_callee_ref(v));
    }
    if let Some(v) = session.resolve_dynamic_mod_ring(name) {
        return Some(classify_callee_ref(&v));
    }
    stdlib::lookup_stdlib(name).map(classify_callee_ref)
}

enum BorrowedCallee {
    Builtin(String),
    UserFn(String),
    GfField { deg: u8, poly: u64 },
    ModRing(BigInt),
    Other(Value),
}

fn classify_callee_ref(callee: &Value) -> BorrowedCallee {
    match callee {
        Value::BuiltinFn(s) => {
            if let Some(fname) = s.strip_prefix("fn:") {
                BorrowedCallee::UserFn(fname.to_string())
            } else if !s.contains(':') {
                BorrowedCallee::Builtin(s.clone())
            } else {
                BorrowedCallee::Other(callee.clone())
            }
        }
        Value::Map(m) => {
            if let Some(Value::Str(target)) = m.get("__call") {
                return BorrowedCallee::Builtin(target.clone());
            }
            if matches!(m.get("__type"), Some(Value::Str(t)) if t == "GFField") {
                if let (Some(deg), Some(poly)) = (
                    m.get("deg").and_then(|v| v.as_i128().ok()),
                    m.get("poly").and_then(|v| v.as_i128().ok()),
                ) {
                    return BorrowedCallee::GfField {
                        deg: deg as u8,
                        poly: poly as u64,
                    };
                }
            }
            if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ModRing") {
                if let Some(Ok(modulus)) = m.get("modulus").map(stdlib::value_to_bigint) {
                    return BorrowedCallee::ModRing(modulus);
                }
            }
            BorrowedCallee::Other(callee.clone())
        }
        _ => BorrowedCallee::Other(callee.clone()),
    }
}

#[inline]
fn invoke_borrowed_value(
    session: &mut EvalSession,
    callee: &Value,
    arg_buf: &mut Vec<Value>,
) -> Result<Value, String> {
    match callee {
        Value::BuiltinFn(s) => {
            if let Some(fname) = s.strip_prefix("fn:") {
                session.exec_user_fn(fname, arg_buf, &[])
            } else if !s.contains(':') {
                stdlib::call_builtin_ordered(s, arg_buf, &[], session)
            } else {
                let owned: Vec<Value> = arg_buf.drain(..).collect();
                session.invoke_value(callee, owned, Vec::new(), Vec::new())
            }
        }
        Value::Map(m) => {
            if let Some(Value::Str(target)) = m.get("__call") {
                return stdlib::call_builtin_ordered(target, arg_buf, &[], session);
            }
            if matches!(m.get("__type"), Some(Value::Str(t)) if t == "LatticeMethod") {
                let method = m
                    .get("__method")
                    .and_then(|v| v.as_str().ok())
                    .ok_or("invalid LatticeMethod: missing __method")?;
                let Some(Value::Lattice(lat)) = m.get("__self") else {
                    return Err("invalid LatticeMethod: missing __self Lattice".to_string());
                };
                return stdlib::lattice::call_method(lat, method, arg_buf, &[], session);
            }
            if matches!(m.get("__type"), Some(Value::Str(t)) if t == "GFField") {
                let arg = arg_buf
                    .first()
                    .ok_or("GF field constructor expects 1 argument")?;
                let deg = m.get("deg").ok_or("GFField missing deg")?.as_i128()? as u8;
                let poly = m.get("poly").ok_or("GFField missing poly")?.as_i128()? as u64;
                return math::coerce_to_gf(arg, deg, poly);
            }
            if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ModRing") {
                let arg = arg_buf
                    .first()
                    .ok_or("Z(n) ring constructor expects 1 argument")?;
                let modulus = stdlib::value_to_bigint(
                    m.get("modulus").ok_or("ModRing missing modulus")?,
                )?;
                return math::coerce_to_mod_int(arg, &modulus);
            }
            let owned: Vec<Value> = arg_buf.drain(..).collect();
            session.invoke_value(callee, owned, Vec::new(), Vec::new())
        }
        _ => {
            let owned: Vec<Value> = arg_buf.drain(..).collect();
            session.invoke_value(callee, owned, Vec::new(), Vec::new())
        }
    }
}

#[inline]
fn invoke_classified_callee(
    session: &mut EvalSession,
    classified: BorrowedCallee,
    arg_buf: &mut Vec<Value>,
) -> Result<Value, String> {
    match classified {
        BorrowedCallee::Builtin(b) => stdlib::call_builtin_ordered(&b, arg_buf, &[], session),
        BorrowedCallee::UserFn(f) => session.exec_user_fn(&f, arg_buf, &[]),
        BorrowedCallee::GfField { deg, poly } => {
            let arg = arg_buf
                .first()
                .ok_or("GF field constructor expects 1 argument")?;
            math::coerce_to_gf(arg, deg, poly)
        }
        BorrowedCallee::ModRing(modulus) => {
            let arg = arg_buf
                .first()
                .ok_or("Z(n) ring constructor expects 1 argument")?;
            math::coerce_to_mod_int(arg, &modulus)
        }
        BorrowedCallee::Other(v) => {
            let owned: Vec<Value> = arg_buf.drain(..).collect();
            session.invoke_value(&v, owned, Vec::new(), Vec::new())
        }
    }
}

#[inline]
fn eval_field_borrowed(base: &Value, field: &str) -> Option<Result<VmVal, String>> {
    if field == "T" && matches!(base, Value::List(_) | Value::Matrix { .. }) {
        return Some(math::transpose_value(base).map(VmVal::from_value));
    }
    match base {
        Value::Matrix { rows, cols, .. } => Some(match field {
            "len" | "rows" => Ok(VmVal::from_i128(*rows as i128)),
            "cols" => Ok(VmVal::from_i128(*cols as i128)),
            other => Err(format!("unknown Matrix field '{other}'")),
        }),
        Value::Lattice(lat) => {
            Some(stdlib::lattice::get_field(lat, field).map(VmVal::from_value))
        }
        Value::Map(m) => {
            if let Some(v) = m.get(field) {
                return Some(Ok(VmVal::from_value_ref(v)));
            }
            if field == "len" {
                return Some(Ok(VmVal::from_i128(
                    m.keys().filter(|k| !k.starts_with("__")).count() as i128,
                )));
            }
            if field == "to_hex" && stdlib::crypto::is_ec_point(base) {
                return Some(
                    stdlib::crypto::ec_point_to_hex(base)
                        .map(|s| VmVal::Shared(Arc::new(Value::Str(s)))),
                );
            }
            Some(Err(format!("field '{field}' not found on map")))
        }
        Value::PartyViewVal(_) | Value::Inverse { .. } => None,
        Value::Bytes(bs) => Some(match field {
            "len" => Ok(VmVal::from_i128(bs.len() as i128)),
            "to_hex" => Ok(VmVal::Shared(Arc::new(Value::Str(
                stdlib::text_bytes::hex_encode(bs),
            )))),
            other => Err(format!("unknown Bytes field '{other}'")),
        }),
        Value::Tuple(xs) => {
            if field == "len" {
                return Some(Ok(VmVal::from_i128(xs.len() as i128)));
            }
            if let Ok(idx) = field.parse::<usize>() {
                return Some(xs.get(idx).map(VmVal::from_value_ref).ok_or_else(|| {
                    format!("tuple index '.{idx}' out of bounds (len {})", xs.len())
                }));
            }
            Some(Err(format!("field access '.{field}' unsupported on Tuple")))
        }
        Value::List(xs) => Some(match field {
            "len" => Ok(VmVal::from_i128(xs.len() as i128)),
            other => Err(format!("unknown List field '{other}'")),
        }),
        Value::Str(s) => Some(match field {
            "len" => Ok(VmVal::from_i128(s.chars().count() as i128)),
            "to_hex" => Ok(VmVal::Shared(Arc::new(Value::Str(
                stdlib::text_bytes::hex_encode(s.as_bytes()),
            )))),
            other => Err(format!("unknown Str field '{other}'")),
        }),
        other => Some(Err(format!(
            "field access '.{field}' unsupported on {}",
            other.type_name()
        ))),
    }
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
    if let Some(v) = session.resolve_dynamic_mod_ring(name) {
        return Some(VmVal::from_value(v));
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
    let mut arg_buf: Vec<Value> = Vec::with_capacity(8);
    let mut restore_locals: Vec<(usize, usize)> = Vec::with_capacity(8);

    let mut cur_id = entry_fn_id;
    let mut cur_chunk: &BytecodeChunk = entry_chunk.as_ref();
    let mut pc: usize = 0;
    let mut local_base: usize = 0;
    let mut iter_base: usize = 0;
    let mut cur_lut_fill: Option<(usize, u8)> = None;
    let mut site_checked_mask: u64 = 0;
    let mut site_fast_mask: u64 = 0;

    // CHK-02: Strict arity checking in VM entry binding (VM-compiled fns have no defaults).
    if args.len() != cur_chunk.params {
        session.op_count += ops_added;
        session.step_budget_used = steps;
        return Err(if args.len() < cur_chunk.params {
            format!(
                "missing required argument(s) in call to '{}': expected {}, got {}",
                cur_chunk.name, cur_chunk.params, args.len()
            )
        } else {
            format!(
                "too many positional arguments in call to '{}': expected {}, got {}",
                cur_chunk.name, cur_chunk.params, args.len()
            )
        });
    }
    locals.resize(cur_chunk.num_locals, VmVal::Uninit);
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
                Err(e) => {
                    session.op_count += ops_added;
                    session.step_budget_used = steps;
                    return Err(e);
                }
            }
        } else if cur_chunk.has_non_byte_param_coercion {
            if let Some(ty) = cur_chunk.param_types.get(i).and_then(|t| t.as_ref()) {
                match coerce_for_type_expr(v.into_value(), Some(ty), session) {
                    Ok(coerced) => v = VmVal::from_value(coerced),
                    Err(e) => {
                        session.op_count += ops_added;
                        session.step_budget_used = steps;
                        return Err(e);
                    }
                }
            }
        }
        locals[i] = v;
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

    macro_rules! int_cmp_op_in_place_lit {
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
                if let Err(msg) = call_cmp_literal_fallback(&mut stack, lv, rv, $bin_op) {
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
                    (VmVal::Byte(a), VmVal::Int(b)) if (0..=255).contains(b) => {
                        Some(VmVal::Byte(*a & (*b as u8)))
                    }
                    (VmVal::Int(a), VmVal::Byte(b)) if (0..=255).contains(a) => {
                        Some(VmVal::Byte((*a as u8) & *b))
                    }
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
                    (VmVal::Byte(a), VmVal::Int(b)) if (0..=255).contains(b) => {
                        Some(VmVal::Byte(*a | (*b as u8)))
                    }
                    (VmVal::Int(a), VmVal::Byte(b)) if (0..=255).contains(a) => {
                        Some(VmVal::Byte((*a as u8) | *b))
                    }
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
                    (VmVal::Byte(a), VmVal::Int(b)) if (0..=8).contains(b) => {
                        Some(VmVal::Byte(if *b >= 8 { 0 } else { *a << (*b as u32) }))
                    }
                    (VmVal::Byte(a), VmVal::Byte(b)) if *b <= 8 => {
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
                if let (VmVal::Byte(a), VmVal::Int(b)) = (&lv, &rv)
                    && (0..=8).contains(b)
                {
                    stack.push(VmVal::Byte(a.rotate_left((*b % 8) as u32)));
                } else if let (VmVal::Int(a), VmVal::Int(b)) = (&lv, &rv)
                    && (0..=128).contains(b)
                {
                    stack.push(VmVal::from_i128(
                        ((*a as u128).rotate_left((*b % 128) as u32)) as i128,
                    ));
                } else if let Err(msg) = call_bin_val_fallback(&mut stack, lv, rv, eval_bin_rotl) {
                    bail_err!(msg);
                }
                pc = next_pc;
            }
            Op::RotR => {
                let rv = pop_stack!();
                let lv = pop_stack!();
                if let (VmVal::Byte(a), VmVal::Int(b)) = (&lv, &rv)
                    && (0..=8).contains(b)
                {
                    stack.push(VmVal::Byte(a.rotate_right((*b % 8) as u32)));
                } else if let (VmVal::Int(a), VmVal::Int(b)) = (&lv, &rv)
                    && (0..=128).contains(b)
                {
                    stack.push(VmVal::from_i128(
                        ((*a as u128).rotate_right((*b % 128) as u32)) as i128,
                    ));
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
                    VmVal::Byte(a) if (0..=255).contains(imm) => *a &= *imm as u8,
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
                    VmVal::Byte(a) if (0..=255).contains(imm) => *a ^= *imm as u8,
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
                    VmVal::Byte(a) if (0..=255).contains(imm) => *a |= *imm as u8,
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
                    VmVal::Byte(a) if *shift <= 8 => {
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
                    VmVal::Byte(a) if *shift <= 8 => {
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
                    VmVal::Byte(a) if (0..=255).contains(imm) => {
                        stack.push(VmVal::Byte(*a & (*imm as u8)))
                    }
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
                    VmVal::Byte(a) if (0..=255).contains(imm) => *a ^= *imm as u8,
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
                    VmVal::Byte(a) if *shift <= 8 => {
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
                    VmVal::Byte(a) if (0..=255).contains(mask) => (*a & (*mask as u8)) == 0,
                    other => {
                        let lv = other.clone().into_value();
                        match eval_bin_bitand(&lv, &Value::Int(*mask as i128)) {
                            Ok(masked) => match values_equal_with_literal(&masked, &Value::Int(0)) {
                                Ok(b) => b,
                                Err(e) => bail_err!(e),
                            },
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
                        match values_equal_with_literal(&lv, &Value::Int(0)) {
                            Ok(b) => b,
                            Err(e) => bail_err!(e),
                        }
                    }
                };
                pc = if is_zero { *target as usize } else { next_pc };
            }

            Op::Concat => {
                let rv = pop_stack!();
                let lv = pop_stack!();
                match (lv, rv) {
                    (VmVal::Shared(mut l_arc), VmVal::Shared(r_arc)) => {
                        let done = match (Arc::get_mut(&mut l_arc), r_arc.as_ref()) {
                            (Some(Value::Bytes(lb)), Value::Bytes(rb)) => {
                                lb.extend_from_slice(rb);
                                true
                            }
                            (Some(Value::List(la)), Value::List(rb)) => {
                                la.extend_from_slice(rb);
                                true
                            }
                            _ => false,
                        };
                        if done {
                            stack.push(VmVal::Shared(l_arc));
                        } else {
                            match (l_arc.as_ref(), r_arc.as_ref()) {
                                (Value::Bytes(lb), Value::Bytes(rb)) => {
                                    let mut out = Vec::with_capacity(lb.len() + rb.len());
                                    out.extend_from_slice(lb);
                                    out.extend_from_slice(rb);
                                    stack.push(VmVal::Shared(Arc::new(Value::Bytes(out))));
                                }
                                (Value::Bytes(lb), Value::List(xs))
                                    if xs.iter().all(|x| matches!(x, Value::Byte(_))) =>
                                {
                                    let mut out = Vec::with_capacity(lb.len() + xs.len());
                                    out.extend_from_slice(lb);
                                    for x in xs {
                                        if let Value::Byte(b) = x {
                                            out.push(*b);
                                        }
                                    }
                                    stack.push(VmVal::Shared(Arc::new(Value::Bytes(out))));
                                }
                                _ => {
                                    bin_op_fallback!(
                                        VmVal::Shared(l_arc),
                                        VmVal::Shared(r_arc),
                                        eval_bin_concat
                                    );
                                }
                            }
                        }
                    }
                    (lv, rv) => {
                        bin_op_fallback!(lv, rv, eval_bin_concat);
                    }
                }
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
                    _ => with_value_ref(&lv, |l| with_value_ref(&rv, |r| values_equal(l, r))),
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
            Op::Inv => {
                let v = pop_stack!();
                let val = v.into_value();
                match session.eval_inverse_value(val) {
                    Ok(r) => stack.push(VmVal::from_value(r)),
                    Err(cf) => bail_err!(cf.into_error_string()),
                }
                pc = next_pc;
            }
            Op::Eq | Op::EqLit => {
                let len = stack.len();
                if len < 2 {
                    bail_err!("VM stack underflow".to_string());
                }
                let literal = matches!(op, Op::EqLit);
                let eq = match (&stack[len - 2], &stack[len - 1]) {
                    (VmVal::Int(a), VmVal::Int(b)) => Ok(a == b),
                    (VmVal::Byte(a), VmVal::Byte(b)) => Ok(a == b),
                    (VmVal::Byte(a), VmVal::Int(b)) => Ok((*a as i64) == *b),
                    (VmVal::Int(a), VmVal::Byte(b)) => Ok(*a == (*b as i64)),
                    (VmVal::Bool(a), VmVal::Bool(b)) => Ok(a == b),
                    (VmVal::Unit, VmVal::Unit) => Ok(true),
                    (lv, rv) => vm_eq_fallback(lv, rv, literal),
                };
                match eq {
                    Ok(eq) => {
                        stack[len - 2] = VmVal::Bool(eq);
                        stack.truncate(len - 1);
                    }
                    Err(msg) => bail_err!(msg),
                }
                pc = next_pc;
            }
            Op::Ne | Op::NeLit => {
                let len = stack.len();
                if len < 2 {
                    bail_err!("VM stack underflow".to_string());
                }
                let literal = matches!(op, Op::NeLit);
                let ne = match (&stack[len - 2], &stack[len - 1]) {
                    (VmVal::Int(a), VmVal::Int(b)) => Ok(a != b),
                    (VmVal::Byte(a), VmVal::Byte(b)) => Ok(a != b),
                    (VmVal::Byte(a), VmVal::Int(b)) => Ok((*a as i64) != *b),
                    (VmVal::Int(a), VmVal::Byte(b)) => Ok(*a != (*b as i64)),
                    (VmVal::Bool(a), VmVal::Bool(b)) => Ok(a != b),
                    (VmVal::Unit, VmVal::Unit) => Ok(false),
                    (lv, rv) => vm_eq_fallback(lv, rv, literal).map(|eq| !eq),
                };
                match ne {
                    Ok(ne) => {
                        stack[len - 2] = VmVal::Bool(ne);
                        stack.truncate(len - 1);
                    }
                    Err(msg) => bail_err!(msg),
                }
                pc = next_pc;
            }
            Op::Lt => int_cmp_op_in_place!(<, BinOp::Lt),
            Op::Le => int_cmp_op_in_place!(<=, BinOp::Le),
            Op::Gt => int_cmp_op_in_place!(>, BinOp::Gt),
            Op::Ge => int_cmp_op_in_place!(>=, BinOp::Ge),
            Op::LtLit => int_cmp_op_in_place_lit!(<, BinOp::Lt),
            Op::LeLit => int_cmp_op_in_place_lit!(<=, BinOp::Le),
            Op::GtLit => int_cmp_op_in_place_lit!(>, BinOp::Gt),
            Op::GeLit => int_cmp_op_in_place_lit!(>=, BinOp::Ge),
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
                        if dist::is_range_value(&val) {
                            let (start, end, inclusive, reversed) =
                                match dist::range_bounds(&val) {
                                    Ok(b) => b,
                                    Err(e) => bail_err!(e),
                                };
                            if reversed {
                                let nonempty =
                                    if inclusive { start <= end } else { start < end };
                                IterState::RangeValue {
                                    cur: if !nonempty {
                                        start
                                    } else if inclusive {
                                        end
                                    } else {
                                        end - 1
                                    },
                                    start,
                                    end,
                                    inclusive,
                                    reversed: true,
                                    done: !nonempty,
                                }
                            } else {
                                IterState::RangeValue {
                                    cur: start,
                                    start,
                                    end,
                                    inclusive,
                                    reversed: false,
                                    done: false,
                                }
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
                            other => bail_err!(format!(
                                "value of type {} is not iterable",
                                other.type_name()
                            )),
                        };
                        IterState::Items { items, idx: 0 }
                        }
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
                    IterState::RangeValue {
                        cur,
                        start,
                        end,
                        inclusive,
                        reversed,
                        done,
                    } => {
                        if *done {
                            None
                        } else if !*reversed {
                            let ok = if *inclusive { *cur <= *end } else { *cur < *end };
                            if !ok {
                                *done = true;
                                None
                            } else {
                                let val = *cur;
                                if let Some(next) = cur.checked_add(1) {
                                    *cur = next;
                                } else {
                                    *done = true;
                                }
                                Some(VmVal::from_i128(val))
                            }
                        } else if *cur < *start {
                            *done = true;
                            None
                        } else {
                            let val = *cur;
                            if *cur == i128::MIN {
                                *done = true;
                            } else {
                                *cur -= 1;
                            }
                            Some(VmVal::from_i128(val))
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
            Op::ListNewRangeCap {
                slot,
                iter_slot,
                check_cap,
            } => {
                let count = match &iters[iter_base + *iter_slot as usize] {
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
                        reversed,
                        done,
                    } => {
                        if *done {
                            0
                        } else if *reversed {
                            dist::range_len(*start, *cur, true)
                        } else {
                            dist::range_len(*cur, *end, *inclusive)
                        }
                    }
                    _ => 0,
                };
                if *check_cap && count > dist::MAX_RANGE_MATERIALIZE as u128 {
                    bail_err!(format!(
                        "range length {count} exceeds materialization limit ({})",
                        dist::MAX_RANGE_MATERIALIZE
                    ));
                }
                let cap = count.min(dist::MAX_RANGE_MATERIALIZE as u128) as usize;
                locals[local_base + *slot as usize] =
                    VmVal::Shared(Arc::new(Value::List(Vec::with_capacity(cap))));
                pc = next_pc;
            }
            Op::ListPush { slot } => {
                let val = pop_stack!().into_value();
                match &mut locals[local_base + *slot as usize] {
                    VmVal::Shared(arc) => match Arc::make_mut(arc) {
                        Value::List(xs) => {
                            if xs.len() >= dist::MAX_RANGE_MATERIALIZE {
                                bail_err!(format!(
                                    "range/list materialization exceeded limit ({})",
                                    dist::MAX_RANGE_MATERIALIZE
                                ));
                            }
                            xs.push(val);
                        }
                        _ => bail_err!("ListPush target is not a List".to_string()),
                    },
                    _ => bail_err!("ListPush target is not a List".to_string()),
                }
                pc = next_pc;
            }
            Op::IndexGet => {
                let iv = pop_stack!();
                let bv = pop_stack!();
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
                    Ok(v) => stack.push(v),
                    Err(e) => bail_err!(e),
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
                    Ok(v) => stack.push(v),
                    Err(e) => bail_err!(e),
                }
                pc = next_pc;
            }
            Op::IndexLocalGet2 { slot } => {
                let iv2 = pop_stack!();
                let iv1 = pop_stack!();
                let res = match &locals[local_base + *slot as usize] {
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
                                Err(e) => bail_err!(e),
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
                                Err(e) => bail_err!(e),
                            };
                            let idx2 = match iv2.as_i128() {
                                Ok(n) => n,
                                Err(e) => bail_err!(e),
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
                    Ok(v) => stack.push(v),
                    Err(e) => bail_err!(e),
                }
                pc = next_pc;
            }
            Op::IndexSetLocal { slot } => {
                let iv = pop_stack!();
                let val = pop_stack!().into_value();
                let target = &mut locals[local_base + *slot as usize];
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
                                Err(e) => bail_err!(e),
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
                                bail_err!(format!(
                                    "list index {idx} out of bounds (len {})",
                                    xs.len()
                                ));
                            }
                        }
                        Value::Bytes(bs) => {
                            let idx = match iv.as_i128() {
                                Ok(n) => n,
                                Err(e) => bail_err!(e),
                            };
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
                            let idx = match iv.as_i128() {
                                Ok(n) => n,
                                Err(e) => bail_err!(e),
                            };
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
                let target = &mut locals[local_base + *slot as usize];
                match target {
                    VmVal::Shared(arc) => match Arc::make_mut(arc) {
                        Value::Map(m) => {
                            let k1 = match iv1.into_value() {
                                Value::Str(s) => s,
                                other => other.to_display_string(),
                            };
                            let Some(inner) = m.get_mut(&k1) else {
                                bail_err!(format!("map key '{k1}' not found"));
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
                                        Err(e) => bail_err!(e),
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
                                        bail_err!(format!(
                                            "list index {idx2} out of bounds (len {})",
                                            xs.len()
                                        ));
                                    }
                                }
                                other => bail_err!(format!(
                                    "cannot index-assign into {}",
                                    other.type_name()
                                )),
                            }
                        }
                        Value::List(rows) => {
                            let idx1 = match iv1.as_i128() {
                                Ok(n) => n,
                                Err(e) => bail_err!(e),
                            };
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
                                        Err(e) => bail_err!(e),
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
                                        bail_err!(format!(
                                            "list index {idx2} out of bounds (len {})",
                                            xs.len()
                                        ));
                                    }
                                }
                                Value::Bytes(bs) => {
                                    let idx2 = match iv2.as_i128() {
                                        Ok(n) => n,
                                        Err(e) => bail_err!(e),
                                    };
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
                            let idx1 = match iv1.as_i128() {
                                Ok(n) => n,
                                Err(e) => bail_err!(e),
                            };
                            let idx2 = match iv2.as_i128() {
                                Ok(n) => n,
                                Err(e) => bail_err!(e),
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
            Op::ToByteLossy => {
                let v = pop_stack!();
                match v.as_u8_wrapping() {
                    Ok(b) => stack.push(VmVal::Byte(b)),
                    Err(e) => bail_err!(e),
                }
                pc = next_pc;
            }
            Op::CoerceType(ty_idx) => {
                let v = pop_stack!().into_value();
                let ty = &cur_chunk.type_exprs[*ty_idx as usize];
                flush_budget!();
                let res = coerce_for_type_expr(v, Some(ty), session);
                reload_budget!();
                match res {
                    Ok(coerced) => stack.push(VmVal::from_value(coerced)),
                    Err(e) => bail_err!(e),
                }
                pc = next_pc;
            }
            Op::FieldGet(field_idx) => {
                let bv = pop_stack!();
                let field = &cur_chunk.names[*field_idx as usize];
                let fast = with_value_ref(&bv, |base| eval_field_borrowed(base, field));
                match fast {
                    Some(Ok(v)) => stack.push(v),
                    Some(Err(e)) => bail_err!(e),
                    None => match session.eval_field(bv.into_value(), field) {
                        Ok(v) => stack.push(VmVal::from_value(v)),
                        Err(cf) => bail_err!(cf.into_error_string()),
                    },
                }
                pc = next_pc;
            }
            Op::FieldSetLocal { slot, field_idx } => {
                let val = pop_stack!().into_value();
                let field = &cur_chunk.names[*field_idx as usize];
                match &mut locals[local_base + *slot as usize] {
                    VmVal::Shared(arc) => match Arc::make_mut(arc) {
                        Value::Map(m) => {
                            if let Err(e) =
                                crate::eval::assign_map_field(m, field, val, &session.structs)
                            {
                                bail_err!(e);
                            }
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
                let bv = pop_stack!();
                let res = with_value_ref(&bv, |base| session.eval_slice(base, start, end));
                match res {
                    Ok(v) => stack.push(VmVal::from_value(v)),
                    Err(cf) => bail_err!(cf.into_error_string()),
                }
                pc = next_pc;
            }
            Op::Len => {
                let Some(top) = stack.last_mut() else {
                    bail_err!("VM stack underflow".to_string());
                };
                match with_value_ref(top, math::value_len) {
                    Ok(n) => *top = VmVal::from_i128(n as i128),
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
                let raw = pop_stack!();
                match raw {
                    VmVal::Shared(arc) => match Arc::try_unwrap(arc) {
                        Ok(Value::Tuple(items) | Value::List(items)) => {
                            if items.len() != *n as usize {
                                bail_err!(format!(
                                    "tuple destructuring length mismatch: expected {n}, got {}",
                                    items.len()
                                ));
                            }
                            for item in items.into_iter().rev() {
                                stack.push(VmVal::from_value(item));
                            }
                        }
                        Ok(other) => bail_err!(format!(
                            "cannot destructure {} into tuple pattern",
                            other.type_name()
                        )),
                        Err(arc) => match arc.as_ref() {
                            Value::Tuple(items) | Value::List(items) => {
                                if items.len() != *n as usize {
                                    bail_err!(format!(
                                        "tuple destructuring length mismatch: expected {n}, got {}",
                                        items.len()
                                    ));
                                }
                                for item in items.iter().rev() {
                                    stack.push(VmVal::from_value_ref(item));
                                }
                            }
                            other => bail_err!(format!(
                                "cannot destructure {} into tuple pattern",
                                other.type_name()
                            )),
                        },
                    },
                    other => bail_err!(format!(
                        "cannot destructure {} into tuple pattern",
                        other.type_name()
                    )),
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
                    // CHK-02: Strict arity checking in VM direct call binding.
                    if argc != callee.params {
                        bail_err!(if argc < callee.params {
                            format!(
                                "missing required argument(s) in call to '{}': expected {}, got {}",
                                callee.name, callee.params, argc
                            )
                        } else {
                            format!(
                                "too many positional arguments in call to '{}': expected {}, got {}",
                                callee.name, callee.params, argc
                            )
                        });
                    }
                    let arg_start = stack.len().saturating_sub(argc);
                    let new_local_base = locals.len();
                    let new_iter_base = iters.len();
                    locals.resize(new_local_base + callee.num_locals, VmVal::Uninit);
                    for i in 0..callee.params {
                        let mut v = std::mem::replace(&mut stack[arg_start + i], VmVal::Unit);
                        if callee.param_is_byte.get(i).copied().unwrap_or(false) {
                            match v.as_u8() {
                                Ok(b) => v = VmVal::Byte(b),
                                Err(e) => bail_err!(e),
                            }
                        } else if callee.has_non_byte_param_coercion {
                            if let Some(ty) = callee.param_types.get(i).and_then(|t| t.as_ref()) {
                                flush_budget!();
                                let res = coerce_for_type_expr(v.into_value(), Some(ty), session);
                                reload_budget!();
                                match res {
                                    Ok(coerced) => v = VmVal::from_value(coerced),
                                    Err(e) => bail_err!(e),
                                }
                            }
                        }
                        locals[new_local_base + i] = v;
                    }
                    stack.truncate(arg_start);
                    iters.resize_with(new_iter_base + callee.num_iters, || IterState::Empty);

                    frames.push(Frame {
                        chunk_id: cur_id,
                        pc: next_pc,
                        local_base,
                        iter_base,
                        lut_fill: cur_lut_fill,
                        site_checked_mask,
                        site_fast_mask,
                    });
                    cur_id = fn_id_usize;
                    cur_chunk = callee;
                    local_base = new_local_base;
                    iter_base = new_iter_base;
                    cur_lut_fill = next_lut_fill;
                    site_checked_mask = 0;
                    site_fast_mask = 0;
                    pc = 0;
                } else {
                    let name = &cur_chunk.names[*name_idx as usize];
                    let arg_start = stack.len().saturating_sub(*argc as usize);
                    arg_buf.clear();
                    for v in stack.drain(arg_start..) {
                        arg_buf.push(v.into_value());
                    }
                    let classified = classify_global_callee(session, name);
                    flush_budget!();
                    let res = if let Some(c) = classified {
                        invoke_classified_callee(session, c, &mut arg_buf)
                    } else {
                        session.exec_user_fn(name, &arg_buf, &[])
                    };
                    arg_buf.clear();
                    reload_budget!();
                    match res {
                        Ok(v) => stack.push(VmVal::from_value(v)),
                        Err(e) => bail_err!(e),
                    }
                    pc = next_pc;
                }
            }
            Op::CallBuiltinDirect { site_idx, argc } => {
                let site = &cur_chunk.builtin_sites[*site_idx as usize];
                let argc_usize = *argc as usize;
                let stack_start = stack.len().saturating_sub(site.stack_argc);
                let fast_ok = if !session.using_stack.is_empty() {
                    false
                } else if *site_idx < 64 {
                    let bit = 1u64 << *site_idx;
                    if (site_checked_mask & bit) != 0 {
                        (site_fast_mask & bit) != 0
                    } else {
                        let ok = match session.scopes.first().and_then(|s| s.get(site.root.as_str()))
                        {
                            None => true,
                            Some(root_val) => site.matches_root_value(root_val),
                        };
                        site_checked_mask |= bit;
                        if ok {
                            site_fast_mask |= bit;
                        }
                        ok
                    }
                } else {
                    match session.scopes.first().and_then(|s| s.get(site.root.as_str())) {
                        None => true,
                        Some(root_val) => site.matches_root_value(root_val),
                    }
                };
                if fast_ok {
                    stdlib::warn_deprecated_alias(site.builtin, session);
                    match site.dispatch {
                        BuiltinDispatch::Byte1 if argc_usize == 1 => {
                            if let Some(slot) = site.arg_slots[0] {
                                match locals[local_base + slot as usize].as_u8() {
                                    Ok(b) => stack.push(VmVal::Byte(b)),
                                    Err(e) => bail_err!(e),
                                }
                            } else {
                                let Some(top) = stack.last_mut() else {
                                    bail_err!("VM stack underflow".to_string());
                                };
                                match top.as_u8() {
                                    Ok(b) => *top = VmVal::Byte(b),
                                    Err(e) => bail_err!(e),
                                }
                            }
                            pc = next_pc;
                            continue;
                        }
                        BuiltinDispatch::Len1 if argc_usize == 1 => {
                            if let Some(slot) = site.arg_slots[0] {
                                match with_value_ref(
                                    &locals[local_base + slot as usize],
                                    math::value_len,
                                ) {
                                    Ok(n) => stack.push(VmVal::from_i128(n as i128)),
                                    Err(e) => bail_err!(e),
                                }
                            } else {
                                let Some(top) = stack.last_mut() else {
                                    bail_err!("VM stack underflow".to_string());
                                };
                                match with_value_ref(top, math::value_len) {
                                    Ok(n) => *top = VmVal::from_i128(n as i128),
                                    Err(e) => bail_err!(e),
                                }
                            }
                            pc = next_pc;
                            continue;
                        }
                        BuiltinDispatch::XorBytes2 if argc_usize == 2 => {
                            let s0 = site.arg_slots[0];
                            let s1 = site.arg_slots[1];
                            let a_ref = match s0 {
                                Some(slot) => &locals[local_base + slot as usize],
                                None => &stack[stack_start],
                            };
                            let b_ref = match s1 {
                                Some(slot) => &locals[local_base + slot as usize],
                                None => &stack[stack_start + usize::from(s0.is_none())],
                            };
                            if let (VmVal::Shared(aa), VmVal::Shared(ba)) = (a_ref, b_ref) {
                                if let (Value::Bytes(ab), Value::Bytes(bb)) =
                                    (aa.as_ref(), ba.as_ref())
                                {
                                    let out = match stdlib::text_bytes::xor_bytes_slice(ab, bb) {
                                        Ok(out) => out,
                                        Err(e) => bail_err!(e),
                                    };
                                    stack.truncate(stack_start);
                                    stack.push(VmVal::Shared(Arc::new(Value::Bytes(out))));
                                    pc = next_pc;
                                    continue;
                                }
                            }
                        }
                        BuiltinDispatch::Push2 if argc_usize == 2 => {
                            let s0 = site.arg_slots[0];
                            let s1 = site.arg_slots[1];
                            let is_list = match s0 {
                                Some(slot) => matches!(
                                    &locals[local_base + slot as usize],
                                    VmVal::Shared(a) if matches!(a.as_ref(), Value::List(_))
                                ),
                                None => matches!(
                                    &stack[stack_start],
                                    VmVal::Shared(a) if matches!(a.as_ref(), Value::List(_))
                                ),
                            };
                            if is_list {
                                let elem = match s1 {
                                    Some(slot) => locals[local_base + slot as usize]
                                        .clone()
                                        .into_value(),
                                    None => std::mem::replace(
                                        &mut stack[stack_start + usize::from(s0.is_none())],
                                        VmVal::Unit,
                                    )
                                    .into_value(),
                                };
                                let result_val = match s0 {
                                    Some(slot) => {
                                        if let VmVal::Shared(arc) =
                                            &locals[local_base + slot as usize]
                                        {
                                            if let Value::List(xs) = arc.as_ref() {
                                                let mut out = Vec::with_capacity(xs.len() + 1);
                                                out.extend_from_slice(xs);
                                                out.push(elem);
                                                VmVal::Shared(Arc::new(Value::List(out)))
                                            } else {
                                                unreachable!()
                                            }
                                        } else {
                                            unreachable!()
                                        }
                                    }
                                    None => {
                                        let list_val = std::mem::replace(
                                            &mut stack[stack_start],
                                            VmVal::Unit,
                                        );
                                        if let VmVal::Shared(mut arc) = list_val {
                                            if let Value::List(xs) = Arc::make_mut(&mut arc) {
                                                xs.push(elem);
                                            }
                                            VmVal::Shared(arc)
                                        } else {
                                            unreachable!()
                                        }
                                    }
                                };
                                stack.truncate(stack_start);
                                stack.push(result_val);
                                pc = next_pc;
                                continue;
                            }
                        }
                        _ => {}
                    }

                    // Populate reusable `arg_buf`, move-borrowing heavy unique-Arc locals to avoid deep clones
                    arg_buf.clear();
                    restore_locals.clear();
                    let mut s_idx = 0usize;
                    for (i, &opt_slot) in site.arg_slots.iter().enumerate() {
                        if let Some(slot) = opt_slot {
                            let loc_idx = local_base + slot as usize;
                            let can_move = match &locals[loc_idx] {
                                VmVal::Shared(arc) => {
                                    Arc::strong_count(arc) == 1
                                        && is_heavy_to_clone(arc.as_ref())
                                        && !site.arg_slots[i + 1..].contains(&Some(slot))
                                }
                                _ => false,
                            };
                            if can_move {
                                let moved = std::mem::replace(&mut locals[loc_idx], VmVal::Uninit);
                                arg_buf.push(moved.into_value());
                                restore_locals.push((i, loc_idx));
                            } else {
                                let v = match &locals[loc_idx] {
                                    VmVal::Uninit | VmVal::Unit => Value::Unit,
                                    VmVal::Bool(b) => Value::Bool(*b),
                                    VmVal::Byte(b) => Value::Byte(*b),
                                    VmVal::Int(n) => Value::Int(*n as i128),
                                    VmVal::BigInt128(n) => Value::Int(**n),
                                    VmVal::Shared(arc) => arc.as_ref().clone(),
                                };
                                arg_buf.push(v);
                            }
                        } else {
                            let sv = std::mem::replace(
                                &mut stack[stack_start + s_idx],
                                VmVal::Unit,
                            );
                            s_idx += 1;
                            arg_buf.push(sv.into_value());
                        }
                    }
                    stack.truncate(stack_start);
                    flush_budget!();
                    let res =
                        dispatch_stdlib_builtin(site.dispatch, site.builtin, &arg_buf, session);
                    for &(arg_i, loc_idx) in &restore_locals {
                        let val = std::mem::replace(&mut arg_buf[arg_i], Value::Unit);
                        locals[loc_idx] = VmVal::Shared(Arc::new(val));
                    }
                    restore_locals.clear();
                    arg_buf.clear();
                    reload_budget!();
                    match res {
                        Ok(v) => stack.push(VmVal::from_value(v)),
                        Err(e) => bail_err!(e),
                    }
                } else {
                    // Cold fallback: `using_stack` is active or `scopes[0]` shadowed `site.root`
                    arg_buf.clear();
                    let mut s_idx = 0usize;
                    for &opt_slot in &site.arg_slots {
                        if let Some(slot) = opt_slot {
                            let v = match &locals[local_base + slot as usize] {
                                VmVal::Uninit | VmVal::Unit => Value::Unit,
                                VmVal::Bool(b) => Value::Bool(*b),
                                VmVal::Byte(b) => Value::Byte(*b),
                                VmVal::Int(n) => Value::Int(*n as i128),
                                VmVal::BigInt128(n) => Value::Int(**n),
                                VmVal::Shared(arc) => arc.as_ref().clone(),
                            };
                            arg_buf.push(v);
                        } else {
                            let sv = std::mem::replace(
                                &mut stack[stack_start + s_idx],
                                VmVal::Unit,
                            );
                            s_idx += 1;
                            arg_buf.push(sv.into_value());
                        }
                    }
                    stack.truncate(stack_start);
                    let Some(mut callee) = lookup_global_in_session(session, &site.root) else {
                        arg_buf.clear();
                        bail_err!(format!("undefined identifier: {}", site.root));
                    };
                    for field in &site.fields {
                        callee = match session.eval_field(callee, field) {
                            Ok(v) => v,
                            Err(cf) => {
                                arg_buf.clear();
                                bail_err!(cf.into_error_string());
                            }
                        };
                    }
                    flush_budget!();
                    let res = invoke_borrowed_value(session, &callee, &mut arg_buf);
                    arg_buf.clear();
                    reload_budget!();
                    match res {
                        Ok(v) => stack.push(VmVal::from_value(v)),
                        Err(e) => bail_err!(e),
                    }
                }
                pc = next_pc;
            }
            Op::CallGlobalField {
                mod_idx,
                field_idx,
                argc,
            } => {
                let mod_name = &cur_chunk.names[*mod_idx as usize];
                let field_name = &cur_chunk.names[*field_idx as usize];
                let arg_start = stack.len().saturating_sub(*argc as usize);
                arg_buf.clear();
                for v in stack.drain(arg_start..) {
                    arg_buf.push(v.into_value());
                }
                let direct_classified = match lookup_global_ref(session, mod_name) {
                    Some(Value::Map(m)) => m.get(field_name.as_str()).map(classify_callee_ref),
                    _ => None,
                };
                if let Some(classified) = direct_classified {
                    flush_budget!();
                    let res = invoke_classified_callee(session, classified, &mut arg_buf);
                    arg_buf.clear();
                    reload_budget!();
                    match res {
                        Ok(v) => stack.push(VmVal::from_value(v)),
                        Err(e) => bail_err!(e),
                    }
                } else {
                    let Some(base_val) = lookup_global_in_session(session, mod_name) else {
                        arg_buf.clear();
                        bail_err!(format!("undefined identifier: {mod_name}"));
                    };
                    let callee = match session.eval_field(base_val, field_name) {
                        Ok(v) => v,
                        Err(cf) => {
                            arg_buf.clear();
                            bail_err!(cf.into_error_string());
                        }
                    };
                    flush_budget!();
                    let res = invoke_borrowed_value(session, &callee, &mut arg_buf);
                    arg_buf.clear();
                    reload_budget!();
                    match res {
                        Ok(v) => stack.push(VmVal::from_value(v)),
                        Err(e) => bail_err!(e),
                    }
                }
                pc = next_pc;
            }
            Op::StoreLocalPush { slot, site_idx } => {
                let site = &cur_chunk.builtin_sites[*site_idx as usize];
                let elem = pop_stack!();
                let loc_idx = local_base + *slot as usize;
                let fast_ok = if !session.using_stack.is_empty() {
                    false
                } else if *site_idx < 64 {
                    let bit = 1u64 << *site_idx;
                    if (site_checked_mask & bit) != 0 {
                        (site_fast_mask & bit) != 0
                    } else {
                        let ok = match session.scopes.first().and_then(|s| s.get(site.root.as_str()))
                        {
                            None => true,
                            Some(root_val) => site.matches_root_value(root_val),
                        };
                        site_checked_mask |= bit;
                        if ok {
                            site_fast_mask |= bit;
                        }
                        ok
                    }
                } else {
                    match session.scopes.first().and_then(|s| s.get(site.root.as_str())) {
                        None => true,
                        Some(root_val) => site.matches_root_value(root_val),
                    }
                };
                if fast_ok {
                    if let VmVal::Shared(arc) = &mut locals[loc_idx] {
                        if matches!(arc.as_ref(), Value::List(_)) {
                            if let Value::List(xs) = Arc::make_mut(arc) {
                                xs.push(elem.into_value());
                                pc = next_pc;
                                continue;
                            }
                        }
                    }
                }
                // Fallback for shadowed `push`/`append` or non-List target
                arg_buf.clear();
                arg_buf.push(locals[loc_idx].clone().into_value());
                arg_buf.push(elem.into_value());
                let Some(classified) =
                    lookup_global_ref(session, &site.root).map(classify_callee_ref)
                else {
                    arg_buf.clear();
                    bail_err!(format!("undefined identifier: {}", site.root));
                };
                flush_budget!();
                let res = invoke_classified_callee(session, classified, &mut arg_buf);
                arg_buf.clear();
                reload_budget!();
                match res {
                    Ok(v) => locals[loc_idx] = VmVal::from_value(v),
                    Err(e) => bail_err!(e),
                }
                pc = next_pc;
            }
            Op::CallGlobal { name_idx, argc } => {
                let name = &cur_chunk.names[*name_idx as usize];
                // Fast path for table-based sbox calls (e.g., `aes_sbox(x)`)
                if *argc == 1 && session.using_stack.is_empty() {
                    if let Some(sbox) = session.sboxes.get(name.as_str()) {
                        if let Some(tbl) = &sbox.table {
                            if !type_needs_non_byte_coercion(
                                sbox.param.ty.as_ref(),
                                &session.type_aliases,
                            ) && !type_needs_non_byte_coercion(
                                sbox.ret.as_ref(),
                                &session.type_aliases,
                            ) {
                                let arg = pop_stack!();
                                let idx = if is_scalar_byte_type_with_aliases(
                                    sbox.param.ty.as_ref(),
                                    &session.type_aliases,
                                ) {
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
                                        if is_scalar_byte_type_with_aliases(
                                            sbox.ret.as_ref(),
                                            &session.type_aliases,
                                        ) {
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
                }
                let arg_start = stack.len().saturating_sub(*argc as usize);
                arg_buf.clear();
                for v in stack.drain(arg_start..) {
                    arg_buf.push(v.into_value());
                }
                let Some(classified) = classify_global_callee(session, name) else {
                    arg_buf.clear();
                    bail_err!(format!("undefined identifier: {name}"));
                };
                flush_budget!();
                let res = invoke_classified_callee(session, classified, &mut arg_buf);
                arg_buf.clear();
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
                    stdlib::call_builtin_ordered(method, &[recv, arg0], &[], session)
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
                arg_buf.clear();
                for v in stack.drain(arg_start..) {
                    arg_buf.push(v.into_value());
                }
                let callee = pop_stack!();
                flush_budget!();
                let res = with_value_ref(&callee, |c| {
                    invoke_borrowed_value(session, c, &mut arg_buf)
                });
                arg_buf.clear();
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
                    let coerced = if cur_chunk.ret_is_bits8 {
                        ret_val.as_u8_wrapping()
                    } else {
                        ret_val.as_u8()
                    };
                    match coerced {
                        Ok(b) => ret_val = VmVal::Byte(b),
                        Err(e) => bail_err!(e),
                    }
                } else if cur_chunk.has_non_byte_ret_coercion {
                    if let Some(ty) = cur_chunk.ret_type.as_ref() {
                        flush_budget!();
                        let res = coerce_for_type_expr(ret_val.into_value(), Some(ty), session);
                        reload_budget!();
                        match res {
                            Ok(coerced) => ret_val = VmVal::from_value(coerced),
                            Err(e) => bail_err!(e),
                        }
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
                    site_checked_mask = frame.site_checked_mask;
                    site_fast_mask = frame.site_fast_mask;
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
    use crate::{roast_file, roast_file_ast_only, EvalOptions};
    use proofoven_syntax::parse;

    fn assert_vm_ast_eq(label: &str, src: &str) -> Value {
        let ast = parse(src).unwrap_or_else(|e| panic!("[{label}] parse failed: {e:?}"));
        let vm = roast_file(&ast, EvalOptions::default())
            .unwrap_or_else(|e| panic!("[{label}] VM failed: {e}"));
        let ast_only = roast_file_ast_only(&ast, EvalOptions::default())
            .unwrap_or_else(|e| panic!("[{label}] AST failed: {e}"));
        assert_eq!(vm.last_value, ast_only.last_value, "[{label}] value mismatch");
        assert_eq!(vm.prints, ast_only.prints, "[{label}] prints mismatch");
        assert_eq!(vm.logs, ast_only.logs, "[{label}] logs mismatch");
        vm.last_value
    }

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

    #[test]
    fn fused_static_builtin_dispatch_opcodes_emitted() {
        let src = r#"
import std.crypto.{AES_GCM, SHA256}
import std.crypto.AES_GCM as G

fn run_ops(k: Bytes, n: Bytes, aad: Bytes, pt: Bytes) -> Bytes:
  (ct, tag) = AES_GCM.encrypt(k, n, aad, pt)
  (ct2, tag2) = G.encrypt(k, n, aad, pt)
  h = SHA256(ct || tag || ct2 || tag2)
  xs = []
  xs = push(xs, Byte(len(h)))
  x = xor_bytes(pt, pt)
  return SHA256(h || x)
"#;
        let ast = parse(src).unwrap();
        let mut sess = EvalSession::new(EvalOptions::default()).with_vm(true);
        sess.load_file(&ast).unwrap();
        sess.ensure_vm_compiled();
        let id = *sess.vm_fn_ids.get("run_ops").unwrap();
        let chunk = sess.vm_chunks[id].as_ref().unwrap();
        let has_direct_aes = chunk.code.iter().any(|op| {
            matches!(op, Op::CallBuiltinDirect { site_idx, .. }
                if chunk.builtin_sites[*site_idx as usize].builtin == "AES_GCM.encrypt")
        });
        let has_direct_sha = chunk.code.iter().any(|op| {
            matches!(op, Op::CallBuiltinDirect { site_idx, .. }
                if chunk.builtin_sites[*site_idx as usize].builtin == "SHA256")
        });
        let has_global_field = chunk
            .code
            .iter()
            .any(|op| matches!(op, Op::CallGlobalField { .. }));
        let has_local_push = chunk
            .code
            .iter()
            .any(|op| matches!(op, Op::StoreLocalPush { .. }));
        assert!(has_direct_aes, "expected CallBuiltinDirect for AES_GCM.encrypt");
        assert!(has_direct_sha, "expected CallBuiltinDirect for SHA256");
        assert!(has_global_field, "expected CallGlobalField for aliased G.encrypt");
        assert!(has_local_push, "expected StoreLocalPush for xs = push(xs, ...)");
    }

    #[test]
    fn builtin_dispatch_shadowing_using_and_cow_parity() {
        // 1. Local shadowing of stdlib function and module
        let local_shadow = r#"
fn fake_sha(x: Bytes) -> Int:
  return 777

fn test_local_shadow(SHA256: Fn, AES_GCM: Map) -> (Int, Int):
  return (SHA256(hex"01"), AES_GCM.encrypt(hex"02"))

test_local_shadow(fake_sha, { encrypt: fake_sha })
"#;
        let v = assert_vm_ast_eq("local_shadow", local_shadow);
        assert_eq!(v, Value::Tuple(vec![Value::Int(777), Value::Int(777)]));

        // 2. Root global shadowing & mutation after compile
        let global_shadow = r#"
fn call_sha(x: Bytes) -> Bytes:
  return SHA256(x)

fn alt_sha(x: Bytes) -> Bytes:
  return hex"deadbeef"

a = call_sha(hex"00")
SHA256 = alt_sha
b = call_sha(hex"00")
(len(a), b)
"#;
        let v = assert_vm_ast_eq("global_shadow", global_shadow);
        assert_eq!(
            v,
            Value::Tuple(vec![
                Value::Int(32),
                Value::Bytes(vec![0xde, 0xad, 0xbe, 0xef])
            ])
        );

        // 3. Alias import shadowing another stdlib name (`import std.crypto.SHA3_256 as SHA256`)
        let alias_shadow = r#"
import std.crypto.SHA3_256 as SHA256
fn h(x: Bytes) -> Bytes:
  return SHA256(x)
h(hex"010203")
"#;
        assert_vm_ast_eq("alias_shadow", alias_shadow);

        // 4. `using` override on stdlib builtin (`using SHA256 = fake_h`)
        let using_src = r#"
fn fake_h(x: Bytes) -> Bytes:
  return hex"cafebabe"
fn do_hash(x: Bytes) -> Bytes:
  return SHA256(x)
"#;
        let ast = parse(using_src).unwrap();
        let call_file = parse(r#"do_hash(hex"1234")"#).unwrap();
        let call_expr = match &call_file.items[0].node {
            proofoven_syntax::TopDecl::Stmt(Stmt::Expr(e)) => e.clone(),
            _ => unreachable!(),
        };
        let mut opts = EvalOptions::default();
        opts.using_overrides
            .insert("SHA256".to_string(), "fake_h".to_string());
        let mut vm_s = EvalSession::new(opts.clone()).with_vm(true);
        vm_s.load_file(&ast).unwrap();
        let vm_v = vm_s.eval_expr(&call_expr).unwrap();
        let mut ast_s = EvalSession::new(opts).with_vm(false);
        ast_s.load_file(&ast).unwrap();
        let ast_v = ast_s.eval_expr(&call_expr).unwrap();
        assert_eq!(vm_v, Value::Bytes(vec![0xca, 0xfe, 0xba, 0xbe]));
        assert_eq!(vm_v, ast_v);

        // 4b. `using` override on stdlib module (`using AES_GCM = fake_aead`)
        let using_mod_src = r#"
fn fake_enc(k: Bytes, n: Bytes, a: Bytes, pt: Bytes) -> (Bytes, Bytes):
  return (hex"aaaa", hex"bbbb")
fake_aead = { encrypt: fake_enc }
fn do_aead(k: Bytes, n: Bytes, a: Bytes, pt: Bytes) -> (Bytes, Bytes):
  return AES_GCM.encrypt(k, n, a, pt)
"#;
        let mast = parse(using_mod_src).unwrap();
        let mcall_file = parse(r#"do_aead(hex"00", hex"00", hex"00", hex"00")"#).unwrap();
        let mcall_expr = match &mcall_file.items[0].node {
            proofoven_syntax::TopDecl::Stmt(Stmt::Expr(e)) => e.clone(),
            _ => unreachable!(),
        };
        let mut mopts = EvalOptions::default();
        mopts
            .using_overrides
            .insert("AES_GCM".to_string(), "fake_aead".to_string());
        let mut mvm_s = EvalSession::new(mopts.clone()).with_vm(true);
        mvm_s.load_file(&mast).unwrap();
        let mvm_v = mvm_s.eval_expr(&mcall_expr).unwrap();
        let mut mast_s = EvalSession::new(mopts).with_vm(false);
        mast_s.load_file(&mast).unwrap();
        let mast_v = mast_s.eval_expr(&mcall_expr).unwrap();
        assert_eq!(
            mvm_v,
            Value::Tuple(vec![
                Value::Bytes(vec![0xaa, 0xaa]),
                Value::Bytes(vec![0xbb, 0xbb])
            ])
        );
        assert_eq!(mvm_v, mast_v);

        // 5. Same heavy local passed twice + StoreLocalPush CoW aliasing
        let dup_and_cow = r#"
fn test_dup_and_cow() -> (Bytes, Int[*], Int[*]):
  pt = hex"00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff"
  z = xor_bytes(pt, pt)
  a = [1, 2]
  b = a
  a = push(a, 3)
  a = push(a, 4)
  return (z, a, b)
test_dup_and_cow()
"#;
        let v = assert_vm_ast_eq("dup_and_cow", dup_and_cow);
        assert_eq!(
            v,
            Value::Tuple(vec![
                Value::Bytes(vec![0u8; 48]),
                Value::List(vec![Value::Int(1), Value::Int(2), Value::Int(3), Value::Int(4)]),
                Value::List(vec![Value::Int(1), Value::Int(2)]),
            ])
        );
    }

    #[test]
    fn b3_and_frontier_loops_inside_vm_fn_parity_and_speed() {
        let b3_fn = r#"
import std.crypto.{AES_GCM, ChaCha20_Poly1305, SHA256}

fn run_b3(n: Int) -> Bytes:
  k16 = hex"00010203 04050607 08090a0b 0c0d0e0f"
  k32 = hex"00010203 04050607 08090a0b 0c0d0e0f 10111213 14151617 18191a1b 1c1d1e1f"
  aad = hex"feedfacedeadbeef feedfacedeadbeef"
  pt = hex"0011223344556677 8899aabbccddeeff 0011223344556677 8899aabbccddeeff 0011223344556677 8899aabbccddeeff 0011223344556677 8899aabbccddeeff"
  n_prefix = hex"00010203 04050607 0000"
  last_h = hex"00"
  for i in 0..n:
    nonce = n_prefix || [Byte((i / 256) % 256), Byte(i % 256)]
    (ct1, tag1) = AES_GCM.encrypt(k16, nonce, aad, pt)
    assert(AES_GCM.decrypt(k16, nonce, aad, ct1, tag1) == pt)
    (ct2, tag2) = ChaCha20_Poly1305.encrypt(k32, nonce, aad, pt)
    assert(ChaCha20_Poly1305.decrypt(k32, nonce, aad, ct2, tag2) == pt)
    h = SHA256(ct1 || tag1 || ct2 || tag2)
    assert(|h| == 32)
    last_h = h
  return last_h

run_b3(50)
"#;
        assert_vm_ast_eq("b3_in_fn_50", b3_fn);

        let mixed_fn = r#"
import std.ec.{Ristretto255, BLS12_381}
import std.crypto.{MLKEM, Shamir}
import std.adv.PathORAM

fn run_mixed() -> (Bytes, Int, Int):
  G = Ristretto255.G
  p1 = 17 * G
  p2 = 25 * G
  p3 = p1 + p2
  assert(p3 == 42 * G)
  assert(std.ec.Ristretto255.is_on_curve(p3))
  G1 = BLS12_381.g1()
  b1 = BLS12_381.scalar_mul_g1(G1, 17)
  b2 = std.ec.BLS12_381.scalar_mul_g1(G1, 25)
  assert(BLS12_381.add_g1(b1, b2) == BLS12_381.scalar_mul_g1(G1, 42))
  (ek, dk) = MLKEM.keygen(768)
  (ct, ss1) = MLKEM.encaps(ek)
  ss2 = MLKEM.decaps(dk, ct)
  assert(ss1 == ss2)
  shares = Shamir.split(123456, 3, 5)
  rec = Shamir.reconstruct([shares[0], shares[2], shares[4]])
  st = PathORAM.init(16, 4)
  (st, wv, _p, _sz) = PathORAM.access(st, "write", 3, 999)
  (st, rv, _p2, _sz2) = PathORAM.access(st, "read", 3, 0)
  assert(wv == 999 and rv == 999)
  return (ss1, rec, rv)

run_mixed()
"#;
        assert_vm_ast_eq("mixed_crypto_frontier_in_fn", mixed_fn);
    }
}
