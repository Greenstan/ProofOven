//! Core public and internal types for Tier C inverse derivation.

use num_bigint::BigInt;
use num_traits::One;
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// A standalone function declaration (the subset of `TopDecl::Fn` needed by the deriver).
#[derive(Debug, Clone, PartialEq)]
pub struct FnDecl {
    pub name: String,
    pub attrs: Vec<Attr>,
    pub params: Vec<Param>,
    pub ret: Option<TypeExpr>,
    pub body: Vec<Spanned<Stmt>>,
    pub cost: Option<String>,
    pub decreases: Option<Spanned<Expr>>,
}

impl FnDecl {
    pub fn from_top_decl(
        name: &str,
        attrs: &[Attr],
        params: &[Param],
        ret: Option<&TypeExpr>,
        body: &[Spanned<Stmt>],
    ) -> Self {
        Self {
            name: name.to_string(),
            attrs: attrs.to_vec(),
            params: params.to_vec(),
            ret: ret.cloned(),
            body: body.to_vec(),
            cost: None,
            decreases: None,
        }
    }
}

/// Context required to derive an inverse: sibling function bodies, S-box
/// declarations, constant/field expressions and type aliases.
#[derive(Debug, Clone, Default)]
pub struct DeriveContext {
    pub functions: BTreeMap<String, FnDecl>,
    pub sboxes: BTreeSet<String>,
    pub consts: BTreeMap<String, Spanned<Expr>>,
    pub sbox_tables: BTreeMap<String, Vec<u64>>,
    pub type_aliases: BTreeMap<String, TypeExpr>,
    /// Field aliases (`field F = GF(2^8, ...)`) mapped to `(degree, low poly)`.
    pub gf_fields: BTreeMap<String, (u8, u64)>,
}

/// Per-step inverse derivation trace (Spec 13 §7.3 → Step 7 Tier D).
///
/// Rules are recorded in inverse-application order (outermost forward operation
/// first), exactly as the inverse statements are emitted. `derive_inverse` keeps
/// its existing signature; `derive_inverse_with_trace` returns this trace alongside
/// the derived declaration so Step 7 can discharge `<Scheme>_correct` from the
/// deriver's actual output only.
#[derive(Debug, Clone, PartialEq)]
pub enum TraceRule {
    XorScalar { other: Spanned<Expr> },
    XorList { other: Spanned<Expr> },
    AddMod { q: u64, other: Spanned<Expr>, lhs_data: bool },
    SubMod { q: u64, other: Spanned<Expr>, lhs_data: bool },
    MapList { inner: Vec<TraceRule> },
    MapIndex { var: String, inner: Vec<TraceRule> },
    RotList { left: bool, amount: Spanned<Expr> },
    RotBits { width: u32, left: bool, amount: Spanned<Expr> },
    ReverseList,
    Permute { perm: Vec<u64>, inv: Vec<u64> },
    Sbox { table: Vec<u64> },
    Feistel { f: Spanned<Expr>, right_var: String },
    SwapPair,
    Loop { values: Vec<u64>, var: String, body: Vec<TraceRule> },
    Unsupported(String),
}

/// Result of `derive_inverse_with_trace`.
#[derive(Debug, Clone)]
pub struct DerivedInverse {
    pub decl: FnDecl,
    pub steps: Vec<TraceRule>,
    pub context_stmts: Vec<Spanned<Stmt>>,
}

/// Error returned when a function/statement cannot be inverted by Tier C.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NotInvertible {
    pub code: &'static str,
    pub reason: String,
    pub span: Span,
    pub hint: Option<String>,
}

impl NotInvertible {
    pub fn new(reason: impl Into<String>, span: Span) -> Self {
        Self {
            code: "E_NOT_INVERTIBLE",
            reason: reason.into(),
            span,
            hint: None,
        }
    }

    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }

    pub fn message(&self) -> String {
        let loc = if self.span.line > 0 {
            format!(
                " (offending statement at line {}, col {})",
                self.span.line, self.span.col
            )
        } else {
            String::new()
        };
        let hint = self
            .hint
            .as_ref()
            .map(|h| format!(" — hint: {h}"))
            .unwrap_or_default();
        format!("{}: {}{}{}", self.code, self.reason, loc, hint)
    }
}

impl fmt::Display for NotInvertible {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message())
    }
}

impl std::error::Error for NotInvertible {}


#[derive(Clone, Debug)]
pub(super) enum Shape {
    Scalar,
    Bytes(Option<usize>),
    List(Box<Shape>, Option<usize>),
    Tuple(Vec<Shape>),
    Unknown,
}

impl Shape {
    pub(super) fn inner(&self) -> Option<&Shape> {
        match self {
            Shape::List(inner, _) => Some(inner),
            _ => None,
        }
    }
    pub(super) fn inner_len(&self) -> Option<usize> {
        match self {
            Shape::List(_, len) | Shape::Bytes(len) => *len,
            _ => None,
        }
    }
}

#[allow(dead_code)]
#[derive(Clone, Debug)]
pub(super) enum TyKind {
    Int,
    Byte,
    Bits(u32),
    Word(u32),
    Ring(BigInt),
    GF { deg: u32, poly: u64 },
    Array(Box<TyKind>, Option<usize>),
    Tuple(Vec<TyKind>),
    Matrix,
    Unknown,
}

impl TyKind {
    pub(super) fn ring_modulus(&self) -> Option<BigInt> {
        match self {
            TyKind::Ring(n) => Some(n.clone()),
            TyKind::Word(w) => Some(BigInt::one() << (*w as usize)),
            TyKind::Byte => Some(BigInt::from(256u32)),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub(super) enum Target {
    Var(String),
    Index { base: String, index: String },
}

impl Target {
    pub(super) fn var(&self) -> &str {
        match self {
            Target::Var(v) => v,
            Target::Index { base, .. } => base,
        }
    }
}

pub(super) struct Deriver<'a> {
    pub(super) ctx: &'a DeriveContext,
    pub(super) stack: &'a mut BTreeSet<String>,
    pub(super) local_consts: BTreeMap<String, Spanned<Expr>>,
    pub(super) var_types: BTreeMap<String, TyKind>,
    pub(super) var_shapes: BTreeMap<String, Shape>,
    pub(super) trace: Vec<TraceRule>,
    pub(super) context_stmts: Vec<Spanned<Stmt>>,
}
