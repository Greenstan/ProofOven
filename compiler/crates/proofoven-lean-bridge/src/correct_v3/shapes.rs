//! Value-shape inference descriptors and `Lowerer` state for `CoreV3Correct`.

use proofoven_certcheck::core_v3_correct::CExpr;
use proofoven_ir::type_canon::{eval_const_u128, CanonType};
use proofoven_syntax::{Spanned, Stmt, TypeArg, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum LowerShape {
    Scalar,
    Bits(u32),
    Ring(u64),
    List(Box<LowerShape>, Option<u64>),
    Pair(Box<LowerShape>, Box<LowerShape>),
}

impl LowerShape {
    pub(super) fn is_list(&self) -> bool {
        matches!(self, LowerShape::List(_, _))
    }
    pub(super) fn ring_mod(&self) -> Option<u64> {
        match self {
            LowerShape::Ring(q) => Some(*q),
            _ => None,
        }
    }
    pub(super) fn elem_ring_mod(&self) -> Option<u64> {
        match self {
            LowerShape::Ring(q) => Some(*q),
            LowerShape::List(inner, _) => inner.elem_ring_mod(),
            _ => None,
        }
    }
    pub(super) fn bit_width(&self) -> Option<u32> {
        match self {
            LowerShape::Bits(w) => Some(*w),
            _ => None,
        }
    }
}

pub(super) fn shape_from_type_expr(ty: &TypeExpr) -> LowerShape {
    match ty {
        TypeExpr::Named { path, args } => {
            let last = path.last().map(String::as_str).unwrap_or("");
            match last {
                // AUD-COR-43: Byte arithmetic in `.oven` is unreduced `Int` with strict
                // 0..=255 range checks — NEVER silently map Byte/Bits(8) to Ring(256).
                // Track fixed bit width in `LowerShape::Bits(8)` for exact bit rotation.
                "Byte" => LowerShape::Bits(8),
                "Bytes" => LowerShape::List(Box::new(LowerShape::Bits(8)), None),
                "Nat" | "Int" => LowerShape::Scalar,
                _ => {
                    let num = last
                        .strip_prefix("Z_")
                        .or_else(|| last.strip_prefix("F_"))
                        .and_then(|n| n.parse::<u64>().ok());
                    if let Some(q) = num {
                        return LowerShape::Ring(q);
                    }
                    if (last == "Z" || last == "F") && args.len() == 1
                        && let TypeArg::Expr(e) = &args[0]
                        && let Some(q) = eval_const_u128(&e.node)
                        && q <= u64::MAX as u128
                    {
                        return LowerShape::Ring(q as u64);
                    }
                    LowerShape::Scalar
                }
            }
        }
        TypeExpr::Bits(Some(e)) | TypeExpr::Word(e) => {
            if let Some(w) = eval_const_u128(&e.node)
                && w > 0
                && w <= 64
            {
                LowerShape::Bits(w as u32)
            } else {
                LowerShape::Scalar
            }
        }
        TypeExpr::Bits(None) => LowerShape::Scalar,
        TypeExpr::Array { elem, len } => {
            let l = len
                .as_ref()
                .and_then(|e| eval_const_u128(&e.node))
                .map(|n| n as u64);
            LowerShape::List(Box::new(shape_from_type_expr(elem)), l)
        }
        TypeExpr::Tuple(xs) if xs.len() == 2 => LowerShape::Pair(
            Box::new(shape_from_type_expr(&xs[0])),
            Box::new(shape_from_type_expr(&xs[1])),
        ),
        _ => LowerShape::Scalar,
    }
}

pub(super) fn shape_from_canon(c: &CanonType) -> LowerShape {
    match c {
        // AUD-COR-43: Byte / Bits(w) are fixed-width bitvectors, NEVER Ring(256).
        CanonType::Byte => LowerShape::Bits(8),
        CanonType::Bits(Some(w)) | CanonType::Word(Some(w)) if *w > 0 && *w <= 64 => {
            LowerShape::Bits(*w as u32)
        }
        CanonType::Bits(_) | CanonType::Word(_) => LowerShape::Scalar,
        CanonType::Bytes => LowerShape::List(Box::new(LowerShape::Bits(8)), None),
        CanonType::ZMod(proofoven_ir::type_canon::ModSpec::Const(q))
        | CanonType::Field(proofoven_ir::type_canon::ModSpec::Const(q))
            if *q <= u64::MAX as u128 =>
        {
            LowerShape::Ring(*q as u64)
        }
        CanonType::Array(elem, Some(len)) => {
            LowerShape::List(Box::new(shape_from_canon(elem)), Some(*len))
        }
        CanonType::Array(elem, None) => LowerShape::List(Box::new(shape_from_canon(elem)), None),
        CanonType::Tuple(xs) if xs.len() == 2 => LowerShape::Pair(
            Box::new(shape_from_canon(&xs[0])),
            Box::new(shape_from_canon(&xs[1])),
        ),
        _ => LowerShape::Scalar,
    }
}

#[derive(Clone)]
pub(super) struct HelperFn {
    pub(super) params: Vec<String>,
    pub(super) param_shapes: BTreeMap<String, LowerShape>,
    pub(super) ret_shape: LowerShape,
    pub(super) body: Vec<Spanned<Stmt>>,
}

pub(super) struct CompState {
    pub(super) bound_var: String,
    pub(super) msg_src: String,
    pub(super) key_src: String,
    pub(super) msg_binder: String,
    pub(super) key_binder: String,
    pub(super) used_msg: bool,
    pub(super) used_key: bool,
}

pub(super) struct Lowerer {
    pub(super) helpers: BTreeMap<String, HelperFn>,
    pub(super) sbox_tables: BTreeMap<String, Vec<u64>>,
    pub(super) sbox_inv_tables: BTreeMap<String, Vec<u64>>,
    pub(super) depth: u32,
    pub(super) key_src: Option<String>,
    pub(super) helper_bind_x: bool,
    pub(super) bound_c_vars: BTreeSet<String>,
    pub(super) fresh_counter: u32,
    /// RT3-1-3: Expected ring modulus of the enclosing function return type (from declared
    /// `Z_q`/`F_q` return type, NEVER from `% q`). Unreduced `+`/`-`/`*` only lowers to
    /// `ModAdd`/`ModSub`/`ModMul` when both operands AND the enclosing context share `Ring(q)`.
    pub(super) expected_ret_ring: Option<u64>,
}

pub(super) fn collect_free_c_vars(e: &CExpr, out: &mut BTreeSet<String>) {
    match e {
        CExpr::Var(s) => {
            out.insert(s.clone());
        }
        CExpr::NatLit(_) | CExpr::BoolLit(_) | CExpr::ListNil | CExpr::NatList(_) | CExpr::Err => {}
        CExpr::Fst(a) | CExpr::Snd(a) | CExpr::Len(a) | CExpr::BNot(a) | CExpr::ReverseList(a) => {
            collect_free_c_vars(a, out);
        }
        CExpr::Pair(a, b)
        | CExpr::ListCons(a, b)
        | CExpr::Index(a, b)
        | CExpr::Add(a, b)
        | CExpr::Sub(a, b)
        | CExpr::Mul(a, b)
        | CExpr::Mod(a, b)
        | CExpr::Xor(a, b)
        | CExpr::BitAnd(a, b)
        | CExpr::BitOr(a, b)
        | CExpr::Shl(a, b)
        | CExpr::Shr(a, b)
        | CExpr::Eq(a, b)
        | CExpr::Lt(a, b)
        | CExpr::Le(a, b)
        | CExpr::BAnd(a, b)
        | CExpr::BOr(a, b)
        | CExpr::ModAdd(a, b, _)
        | CExpr::ModSub(a, b, _) => {
            collect_free_c_vars(a, out);
            collect_free_c_vars(b, out);
        }
        CExpr::Ite(c, t, f) => {
            collect_free_c_vars(c, out);
            collect_free_c_vars(t, out);
            collect_free_c_vars(f, out);
        }
        CExpr::RotList { list, amount, .. } => {
            collect_free_c_vars(list, out);
            collect_free_c_vars(amount, out);
        }
        CExpr::LetIn { name, value, body } => {
            collect_free_c_vars(value, out);
            let mut inner = BTreeSet::new();
            collect_free_c_vars(body, &mut inner);
            inner.remove(name);
            out.extend(inner);
        }
        CExpr::MapList { var, list, body } => {
            collect_free_c_vars(list, out);
            let mut inner = BTreeSet::new();
            collect_free_c_vars(body, &mut inner);
            inner.remove(var);
            out.extend(inner);
        }
        CExpr::MapRange { var, bound, body } => {
            collect_free_c_vars(bound, out);
            let mut inner = BTreeSet::new();
            collect_free_c_vars(body, &mut inner);
            inner.remove(var);
            out.extend(inner);
        }
        CExpr::ZipMap {
            var_a,
            var_b,
            list_a,
            list_b,
            body,
        } => {
            collect_free_c_vars(list_a, out);
            collect_free_c_vars(list_b, out);
            let mut inner = BTreeSet::new();
            collect_free_c_vars(body, &mut inner);
            inner.remove(var_a);
            inner.remove(var_b);
            out.extend(inner);
        }
    }
}
