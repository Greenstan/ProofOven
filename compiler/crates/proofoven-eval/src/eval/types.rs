use crate::value::Value;
use proofoven_syntax::{Expr, Param, ProtoStmt, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone)]
pub struct FnDef {
    pub attrs: Vec<proofoven_syntax::Attr>,
    pub params: Vec<Param>,
    pub ret: Option<proofoven_syntax::TypeExpr>,
    pub body: Vec<Spanned<Stmt>>,
    pub env: Option<BTreeMap<String, Value>>,
}

#[derive(Debug, Clone)]
pub struct SchemeInverseRedirect {
    pub target_key: String,
    pub remap: Vec<usize>,
    pub display: String,
}

#[derive(Debug, Clone)]
pub struct SBoxDef {
    pub param: Param,
    pub ret: Option<proofoven_syntax::TypeExpr>,
    pub where_binds: Vec<(String, Spanned<Expr>)>,
    pub table: Option<Vec<i128>>,
    pub body: Vec<Spanned<Stmt>>,
    pub env: Option<BTreeMap<String, Value>>,
}

#[derive(Debug, Clone)]
pub struct ProtocolDef {
    pub name: String,
    pub params: Vec<Param>,
    pub oracles: Vec<(String, Spanned<Expr>)>,
    pub body: Vec<Spanned<ProtoStmt>>,
    pub env: Option<BTreeMap<String, Value>>,
}

#[derive(Debug, Clone)]
pub struct FunctionalityDef {
    pub name: String,
    pub display_name: String,
    pub params: Vec<Param>,
    pub parties: Vec<String>,
    pub state: Vec<(String, Spanned<Expr>)>,
    pub leakage: Vec<(String, Option<proofoven_syntax::TypeExpr>)>,
    pub body: Vec<Spanned<ProtoStmt>>,
    pub env: Option<BTreeMap<String, Value>>,
}

#[derive(Debug, Clone)]
pub struct FunctionalityInstance {
    pub def_key: String,
    pub state: BTreeMap<String, Value>,
    pub leakage: Vec<Value>,
    pub delivered: BTreeMap<String, Vec<Value>>,
    pub params: BTreeMap<String, Value>,
}

#[derive(Debug, Clone)]
pub struct ZkTxDef {
    pub name: String,
    pub public_params: Vec<Param>,
    pub private_params: Vec<Param>,
    pub state: Vec<(String, Spanned<Expr>)>,
    pub requires: Vec<Spanned<Stmt>>,
    pub env: Option<BTreeMap<String, Value>>,
}

pub const MAX_TREE_CALL_DEPTH: usize = 512;

#[derive(Debug, Clone, Default)]
pub struct ImportedDefs {
    pub fns: BTreeMap<String, FnDef>,
    pub sboxes: BTreeMap<String, SBoxDef>,
    pub inverse_pairs: BTreeMap<String, String>,
    pub scheme_inverse_redirects: BTreeMap<String, SchemeInverseRedirect>,
    pub scheme_inverse_blocked: BTreeMap<String, String>,
    pub protocols: BTreeMap<String, ProtocolDef>,
    pub zk_txs: BTreeMap<String, ZkTxDef>,
    pub enums: BTreeMap<String, Vec<String>>,
    pub enum_nullary_variants: BTreeSet<String>,
    pub structs: BTreeMap<String, Vec<String>>,
    pub struct_field_types: BTreeMap<String, BTreeMap<String, proofoven_syntax::TypeExpr>>,
    pub type_aliases: BTreeMap<String, proofoven_syntax::TypeExpr>,
    pub stubs: BTreeMap<String, String>,
    pub stub_output_bytes: BTreeMap<String, usize>,
    pub stub_returns_byte: BTreeSet<String>,
}

#[derive(Debug, Clone)]
pub struct ScenarioDef {
    pub name: String,
    pub target: Spanned<Expr>,
    pub seed: Option<u64>,
    pub inputs: Vec<Spanned<proofoven_syntax::InputBind>>,
    pub parties: Vec<String>,
    pub steps: Vec<Spanned<Stmt>>,
    pub expects: Vec<Spanned<Expr>>,
    pub attacks: Vec<Spanned<proofoven_syntax::AttackBlock>>,
}

#[derive(Debug, Clone)]
pub struct AttackMessage {
    pub from: String,
    pub to: String,
    pub value: Value,
}

#[derive(Debug, Clone)]
pub struct TestDef {
    pub name: String,
    pub is_property: bool,
    pub trials: usize,
    pub body: Vec<Spanned<Stmt>>,
}

#[derive(Debug, Clone)]
pub struct BenchDef {
    pub name: String,
    pub body: Vec<Spanned<Stmt>>,
}

#[derive(Debug)]
pub enum ControlFlow {
    Return(Value),
    Break(Option<Value>),
    Continue,
    Abort(String),
    /// Statistical feedback from `Pr[...]`/`tvd(...)` assertions: reported as
    /// inconclusive feedback, never as a hard test failure or verdict.
    Inconclusive(String),
    Error(String),
}

impl ControlFlow {
    pub fn into_error_string(self) -> String {
        match self {
            ControlFlow::Abort(msg) => format!("abort: {msg}"),
            ControlFlow::Inconclusive(msg) => format!("statistical inconclusive: {msg}"),
            ControlFlow::Error(msg) => msg,
            ControlFlow::Return(v) => format!("unexpected return: {v}"),
            ControlFlow::Break(_) => "unexpected break outside loop".to_string(),
            ControlFlow::Continue => "unexpected continue outside loop".to_string(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum FiniteDomain {
    Byte,
    Bool,
    Bits(u32),
    Mod(i128),
}

pub(super) enum LazyIter {
    Items(std::vec::IntoIter<Value>),
    Range {
        cur: i128,
        start: i128,
        end: i128,
        inclusive: bool,
        step: i128,
        done: bool,
    },
}

impl LazyIter {
    pub(crate) fn range_step(start: i128, end: i128, inclusive: bool, step: i128) -> Self {
        if step == 0 {
            return Self::Range {
                cur: start,
                start,
                end,
                inclusive,
                step: 0,
                done: true,
            };
        }
        if step > 0 {
            let nonempty = if inclusive { start <= end } else { start < end };
            Self::Range {
                cur: start,
                start,
                end,
                inclusive,
                step,
                done: !nonempty,
            }
        } else {
            let nonempty = if inclusive { start <= end } else { start < end };
            let init = if !nonempty {
                start
            } else if inclusive {
                end
            } else {
                match end.checked_sub(1) {
                    Some(v) => v,
                    None => {
                        return Self::Range {
                            cur: start,
                            start,
                            end,
                            inclusive,
                            step,
                            done: true,
                        };
                    }
                }
            };
            Self::Range {
                cur: init,
                start,
                end,
                inclusive,
                step,
                done: !nonempty,
            }
        }
    }

    pub(crate) fn range(start: i128, end: i128, inclusive: bool, reversed: bool) -> Self {
        Self::range_step(start, end, inclusive, if reversed { -1 } else { 1 })
    }

    pub(crate) fn range_count(&self) -> Option<u128> {
        match self {
            LazyIter::Range {
                start,
                end,
                inclusive,
                step,
                ..
            } => Some(Value::range_len(*start, *end, *inclusive, *step)),
            LazyIter::Items(_) => None,
        }
    }

    pub(crate) fn next_value(&mut self) -> Option<Value> {
        match self {
            LazyIter::Items(it) => it.next(),
            LazyIter::Range {
                cur,
                start,
                end,
                inclusive,
                step,
                done,
            } => {
                if *done || *step == 0 {
                    return None;
                }
                if *step > 0 {
                    let ok = if *inclusive { *cur <= *end } else { *cur < *end };
                    if !ok {
                        *done = true;
                        return None;
                    }
                    let val = *cur;
                    match cur.checked_add(*step) {
                        Some(next) => *cur = next,
                        None => *done = true,
                    }
                    Some(Value::Int(val))
                } else {
                    if *cur < *start {
                        *done = true;
                        return None;
                    }
                    let val = *cur;
                    match cur.checked_add(*step) {
                        Some(next) => *cur = next,
                        None => *done = true,
                    }
                    Some(Value::Int(val))
                }
            }
        }
    }
}
