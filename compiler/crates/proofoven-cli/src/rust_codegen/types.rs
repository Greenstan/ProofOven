use proofoven_syntax::{Param, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

pub(super) const MAX_STACK_ARRAY_LEN: usize = 256;
const MAX_STACK_ARRAY_BYTES: usize = 2048;
pub(super) const MAX_LUT_LOOP_ITERS: i64 = 4096;
pub(super) const MAX_LUT_WHILE_BOUND: i64 = 65536;

/// Minimal static type representation for generated Rust code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum RustType {
    U8,
    I64,
    Bool,
    Str,
    Vec(Box<RustType>),
    Array(Box<RustType>, usize),
    Slice(Box<RustType>),
    RefArray(Box<RustType>, usize),
    Tuple(Vec<RustType>),
    Unit,
}

impl RustType {
    pub(super) fn is_int(&self) -> bool {
        matches!(self, RustType::U8 | RustType::I64)
    }

    pub(super) fn is_copy(&self) -> bool {
        match self {
            RustType::U8
            | RustType::I64
            | RustType::Bool
            | RustType::Unit
            | RustType::Slice(_)
            | RustType::RefArray(_, _) => true,
            RustType::Str | RustType::Vec(_) => false,
            RustType::Array(elem, _) => elem.is_copy(),
            RustType::Tuple(elems) => elems.iter().all(RustType::is_copy),
        }
    }

    pub(super) fn seq_elem(&self) -> Option<&RustType> {
        match self {
            RustType::Vec(e)
            | RustType::Array(e, _)
            | RustType::Slice(e)
            | RustType::RefArray(e, _) => Some(e),
            _ => None,
        }
    }

    pub(super) fn fixed_len(&self) -> Option<usize> {
        match self {
            RustType::Array(_, n) | RustType::RefArray(_, n) => Some(*n),
            _ => None,
        }
    }

    pub(super) fn zero_literal(&self) -> Option<String> {
        match self {
            RustType::U8 => Some("0u8".to_string()),
            RustType::I64 => Some("0i64".to_string()),
            RustType::Bool => Some("false".to_string()),
            RustType::Unit => Some("()".to_string()),
            RustType::Array(elem, n) => elem.zero_literal().map(|z| format!("[{z}; {n}]")),
            RustType::Tuple(elems) => {
                let mut parts = Vec::with_capacity(elems.len());
                for e in elems {
                    parts.push(e.zero_literal()?);
                }
                Some(format!("({})", parts.join(", ")))
            }
            RustType::Str | RustType::Vec(_) | RustType::Slice(_) | RustType::RefArray(_, _) => {
                None
            }
        }
    }

    fn flat_bytes(&self) -> Option<usize> {
        match self {
            RustType::U8 | RustType::Bool => Some(1),
            RustType::I64 => Some(8),
            RustType::Unit => Some(0),
            RustType::Array(elem, n) => elem.flat_bytes().and_then(|b| b.checked_mul(*n)),
            RustType::Tuple(elems) => {
                let mut total = 0usize;
                for e in elems {
                    total = total.checked_add(e.flat_bytes()?)?;
                }
                Some(total)
            }
            RustType::Str | RustType::Vec(_) | RustType::Slice(_) | RustType::RefArray(_, _) => {
                None
            }
        }
    }

    fn impls_default(&self) -> bool {
        match self {
            RustType::U8 | RustType::I64 | RustType::Bool | RustType::Str | RustType::Vec(_) | RustType::Unit => {
                true
            }
            RustType::Array(elem, n) => *n <= 32 && elem.impls_default(),
            RustType::Tuple(elems) => elems.len() <= 12 && elems.iter().all(RustType::impls_default),
            RustType::Slice(_) | RustType::RefArray(_, _) => false,
        }
    }

    /// Convert a borrowed parameter type into an owned local value type.
    pub(super) fn to_owned_value_type(&self) -> RustType {
        match self {
            RustType::Slice(elem) => RustType::Vec(elem.clone()),
            RustType::RefArray(elem, n) => RustType::Array(elem.clone(), *n),
            other => other.clone(),
        }
    }

    pub(super) fn fits_stack_array(elem: &RustType, len: usize, inside_vec: bool) -> bool {
        if len == 0 || len > MAX_STACK_ARRAY_LEN {
            return false;
        }
        if inside_vec && (len > 32 || !elem.impls_default()) {
            return false;
        }
        if !elem.is_copy() || elem.zero_literal().is_none() {
            return false;
        }
        matches!(
            elem.flat_bytes().and_then(|b| b.checked_mul(len)),
            Some(total) if total <= MAX_STACK_ARRAY_BYTES
        )
    }

    pub(super) fn to_rust_str(&self) -> String {
        match self {
            RustType::U8 => "u8".to_string(),
            RustType::I64 => "i64".to_string(),
            RustType::Bool => "bool".to_string(),
            RustType::Str => "String".to_string(),
            RustType::Vec(elem) => format!("Vec<{}>", elem.to_rust_str()),
            RustType::Array(elem, n) => format!("[{}; {n}]", elem.to_rust_str()),
            RustType::Slice(elem) => format!("&[{}]", elem.to_rust_str()),
            RustType::RefArray(elem, n) => format!("&[{}; {n}]", elem.to_rust_str()),
            RustType::Tuple(elems) => {
                if elems.is_empty() {
                    "()".to_string()
                } else {
                    let parts: Vec<String> = elems.iter().map(RustType::to_rust_str).collect();
                    format!("({})", parts.join(", "))
                }
            }
            RustType::Unit => "()".to_string(),
        }
    }
}

#[derive(Debug, Clone)]
pub(super) struct FnSig {
    pub(super) params: Vec<RustType>,
    pub(super) ret: RustType,
}

pub(super) struct PreparedFn {
    pub(super) name: String,
    pub(super) params: Vec<Param>,
    pub(super) declared_params: Vec<RustType>,
    pub(super) declared_ret: RustType,
    pub(super) body: Vec<Spanned<Stmt>>,
    pub(super) is_constant_time: bool,
}

/// Static analysis results shared across codegen.
pub(super) struct ProgramAnalysis {
    pub(super) fn_sigs: BTreeMap<String, FnSig>,
    pub(super) local_types: BTreeMap<String, BTreeMap<String, RustType>>,
    pub(super) lut_fns: BTreeSet<String>,
    pub(super) recursive_fns: BTreeSet<String>,
    pub(super) const_ints: BTreeMap<String, i64>,
}
