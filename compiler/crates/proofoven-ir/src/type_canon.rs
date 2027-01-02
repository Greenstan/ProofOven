//! Canonical TypeExpr representation, signature table, and type-alias expansion
//! (Spec 14 J.7-3, CHK-01, CHK-03, DCL-25, G12).
//!
//! Pure, `#![forbid(unsafe_code)]`, and `wasm32`-clean.

use proofoven_syntax::{BinOp, Expr, Param, Spanned, TopDecl, TypeArg, TypeExpr, UnaryOp};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt;

/// Canonical modulus specification for modular rings (`Z_n` / `Z(n)`) and finite fields (`F_p` / `F(p)`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ModSpec {
    Const(u128),
    Symbolic(String),
}

impl fmt::Display for ModSpec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ModSpec::Const(n) => write!(f, "{n}"),
            ModSpec::Symbolic(s) => f.write_str(s),
        }
    }
}

/// Canonical normalized type representation used by static typechecking and scheme contracts.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CanonType {
    Int,
    Nat,
    Bool,
    Str,
    Float,
    Byte,
    Bytes,
    Unit,
    Bits(Option<u64>),
    Word(Option<u64>),
    ZMod(ModSpec),
    Field(ModSpec),
    Array(Box<CanonType>, Option<u64>),
    Set(Box<CanonType>),
    Map(Box<CanonType>, Box<CanonType>),
    Tuple(Vec<CanonType>),
    Fn(Vec<CanonType>, Box<CanonType>),
    Qubit,
    QReg,
    Lattice,
    Matrix,
    Point(Option<String>),
    Secret(Box<CanonType>),
    Public(Box<CanonType>),
    Named(String),
    Any,
}

impl CanonType {
    /// Unwrap `Secret(_)` / `Public(_)` qualifiers to inspect the underlying carrier type.
    pub fn strip_label(&self) -> &CanonType {
        match self {
            CanonType::Secret(inner) | CanonType::Public(inner) => inner.strip_label(),
            other => other,
        }
    }

    /// Returns `true` if this type represents a numeric scalar (or unknown `Any`) valid in arithmetic.
    pub fn is_numeric(&self) -> bool {
        matches!(
            self.strip_label(),
            CanonType::Int
                | CanonType::Nat
                | CanonType::Float
                | CanonType::Byte
                | CanonType::Bits(_)
                | CanonType::Word(_)
                | CanonType::ZMod(_)
                | CanonType::Field(_)
                | CanonType::Any
        )
    }

    /// Returns `true` if this type is a concrete (non-`Any`) numeric scalar.
    pub fn is_concrete_numeric(&self) -> bool {
        !matches!(self.strip_label(), CanonType::Any) && self.is_numeric()
    }

    /// Returns `true` if this type is a single byte or 8-bit bitvector.
    pub fn is_byte_like(&self) -> bool {
        matches!(self.strip_label(), CanonType::Byte | CanonType::Bits(Some(8)))
    }

    /// Returns `true` if this type is a byte sequence (`Bytes`, `Bits(_)`, `Byte[*]`, or `Byte[N]`).
    pub fn is_bytes_like(&self) -> bool {
        match self.strip_label() {
            CanonType::Bytes | CanonType::Bits(_) => true,
            CanonType::Array(elem, _) => {
                elem.is_byte_like() || matches!(elem.strip_label(), CanonType::Bits(_) | CanonType::Any)
            }
            _ => false,
        }
    }

    /// Returns `true` if this type is concretely non-boolean (cannot be used as an `if`/`while`/logical condition).
    pub fn is_concrete_non_bool(&self) -> bool {
        matches!(
            self.strip_label(),
            CanonType::Int
                | CanonType::Nat
                | CanonType::Float
                | CanonType::Str
                | CanonType::Byte
                | CanonType::Bytes
                | CanonType::Unit
                | CanonType::Bits(_)
                | CanonType::Word(_)
                | CanonType::ZMod(_)
                | CanonType::Field(_)
                | CanonType::Array(_, _)
                | CanonType::Set(_)
                | CanonType::Map(_, _)
                | CanonType::Tuple(_)
                | CanonType::Fn(_, _)
                | CanonType::Qubit
                | CanonType::QReg
                | CanonType::Lattice
                | CanonType::Matrix
                | CanonType::Point(_)
        )
    }
}

impl fmt::Display for CanonType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CanonType::Int => f.write_str("Int"),
            CanonType::Nat => f.write_str("Nat"),
            CanonType::Bool => f.write_str("Bool"),
            CanonType::Str => f.write_str("Str"),
            CanonType::Float => f.write_str("Float"),
            CanonType::Byte => f.write_str("Byte"),
            CanonType::Bytes => f.write_str("Bytes"),
            CanonType::Unit => f.write_str("Unit"),
            CanonType::Bits(Some(w)) => write!(f, "Bits({w})"),
            CanonType::Bits(None) => f.write_str("Bits"),
            CanonType::Word(Some(w)) => write!(f, "Word({w})"),
            CanonType::Word(None) => f.write_str("Word"),
            CanonType::ZMod(m) => write!(f, "Z_{m}"),
            CanonType::Field(m) => write!(f, "F_{m}"),
            CanonType::Array(elem, len) => {
                let mut dims = vec![*len];
                let mut cur: &CanonType = elem.as_ref();
                while let CanonType::Array(inner, inner_len) = cur {
                    dims.push(*inner_len);
                    cur = inner.as_ref();
                }
                write!(f, "{cur}")?;
                for d in dims {
                    match d {
                        Some(n) => write!(f, "[{n}]")?,
                        None => f.write_str("[*]")?,
                    }
                }
                Ok(())
            }
            CanonType::Set(elem) => write!(f, "Set<{elem}>"),
            CanonType::Map(k, v) => write!(f, "Map<{k}, {v}>"),
            CanonType::Tuple(xs) => {
                f.write_str("(")?;
                for (i, x) in xs.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{x}")?;
                }
                f.write_str(")")
            }
            CanonType::Fn(params, ret) => {
                f.write_str("fn(")?;
                for (i, p) in params.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{p}")?;
                }
                write!(f, ") -> {ret}")
            }
            CanonType::Qubit => f.write_str("Qubit"),
            CanonType::QReg => f.write_str("QReg"),
            CanonType::Lattice => f.write_str("Lattice"),
            CanonType::Matrix => f.write_str("Matrix"),
            CanonType::Point(Some(g)) => write!(f, "Point({g})"),
            CanonType::Point(None) => f.write_str("Point"),
            CanonType::Secret(inner) => write!(f, "Secret({inner})"),
            CanonType::Public(inner) => write!(f, "Public({inner})"),
            CanonType::Named(n) => f.write_str(n),
            CanonType::Any => f.write_str("Any"),
        }
    }
}

/// Table of `type Name = Target` aliases in scope (`DCL-25`), with cycle-safe recursive expansion.
#[derive(Debug, Clone, Default)]
pub struct TypeAliasTable {
    aliases: BTreeMap<String, TypeExpr>,
}

impl TypeAliasTable {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert(&mut self, name: impl Into<String>, target: TypeExpr) {
        self.aliases.insert(name.into(), target);
    }

    pub fn get(&self, name: &str) -> Option<&TypeExpr> {
        self.aliases.get(name)
    }

    pub fn contains(&self, name: &str) -> bool {
        self.aliases.contains_key(name)
    }

    pub fn len(&self) -> usize {
        self.aliases.len()
    }

    pub fn is_empty(&self) -> bool {
        self.aliases.is_empty()
    }

    /// Collect all `TopDecl::TypeAlias` declarations from a slice of declarations.
    pub fn from_decls(decls: &[&Spanned<TopDecl>]) -> Self {
        let mut table = Self::new();
        for decl in decls {
            if let TopDecl::TypeAlias {
                name,
                target: Some(target),
                ..
            } = &decl.node
            {
                table.insert(name.clone(), target.clone());
            }
        }
        table
    }

    /// Collect all `TopDecl::TypeAlias` declarations directly inside `items` (non-recursive,
    /// so nested `module`/`scheme`/`algebra` aliases never overwrite outer scopes).
    pub fn from_items(items: &[Spanned<TopDecl>]) -> Self {
        let mut table = Self::new();
        table.extend_from_items(items);
        table
    }

    /// Insert direct `TopDecl::TypeAlias` declarations from `items` into this table.
    pub fn extend_from_items(&mut self, items: &[Spanned<TopDecl>]) {
        for item in items {
            if let TopDecl::TypeAlias {
                name,
                target: Some(target),
                ..
            } = &item.node
            {
                self.insert(name.clone(), target.clone());
            }
        }
    }

    /// Build a child table extending `self` with direct `TopDecl::TypeAlias` declarations from `items`.
    pub fn clone_with_items(&self, items: &[Spanned<TopDecl>]) -> Self {
        let mut child = self.clone();
        child.extend_from_items(items);
        child
    }

    /// Canonicalize `ty` using this alias table.
    pub fn canonicalize(&self, ty: &TypeExpr) -> CanonType {
        canonicalize_type(ty, self)
    }
}

/// Canonical function signature for arity and return-type checking.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnSig {
    pub params: Vec<(String, CanonType, bool /* has_default */)>,
    pub ret: CanonType,
}

impl FnSig {
    /// Build a `FnSig` from AST parameter list and optional return type annotation.
    pub fn from_ast(params: &[Param], ret: Option<&TypeExpr>, aliases: &TypeAliasTable) -> Self {
        let canon_params = params
            .iter()
            .map(|p| {
                let cty = p
                    .ty
                    .as_ref()
                    .map(|t| canonicalize_type(t, aliases))
                    .unwrap_or(CanonType::Any);
                (p.name.clone(), cty, p.default.is_some())
            })
            .collect();
        let canon_ret = ret
            .map(|r| canonicalize_type(r, aliases))
            .unwrap_or(CanonType::Any);
        Self {
            params: canon_params,
            ret: canon_ret,
        }
    }

    /// Minimum number of required positional/named arguments.
    pub fn min_arity(&self) -> usize {
        self.params.iter().filter(|(_, _, has_def)| !*has_def).count()
    }

    /// Maximum number of positional arguments.
    pub fn max_arity(&self) -> usize {
        self.params.len()
    }
}

/// Collect canonical signatures for all `TopDecl::Fn` declarations in a single scope slice.
pub fn collect_scope_fn_sigs(
    items: &[Spanned<TopDecl>],
    aliases: &TypeAliasTable,
) -> BTreeMap<String, FnSig> {
    let mut sigs = BTreeMap::new();
    for item in items {
        if let TopDecl::Fn {
            name, params, ret, ..
        } = &item.node
        {
            sigs.insert(
                name.clone(),
                FnSig::from_ast(params, ret.as_ref(), aliases),
            );
        }
    }
    sigs
}

/// Canonicalize a `TypeExpr` with cycle-safe recursive alias expansion (`J.7-3`, `DCL-25`, `G12`).
pub fn canonicalize_type(ty: &TypeExpr, aliases: &TypeAliasTable) -> CanonType {
    let mut visiting = Vec::new();
    canonicalize_type_inner(ty, aliases, &mut visiting)
}

fn canonicalize_type_inner(
    ty: &TypeExpr,
    aliases: &TypeAliasTable,
    visiting: &mut Vec<String>,
) -> CanonType {
    match ty {
        TypeExpr::Bits(opt_len) => {
            let width = opt_len.as_deref().and_then(|e| eval_const_u64(&e.node));
            CanonType::Bits(width)
        }
        TypeExpr::Word(len_expr) => {
            let width = eval_const_u64(&len_expr.node);
            CanonType::Word(width)
        }
        TypeExpr::Array { elem, len } => {
            let canon_elem = canonicalize_type_inner(elem, aliases, visiting);
            let canon_len = len.as_deref().and_then(|e| eval_const_u64(&e.node));
            CanonType::Array(Box::new(canon_elem), canon_len)
        }
        TypeExpr::Tuple(elems) => {
            if elems.is_empty() {
                CanonType::Unit
            } else {
                CanonType::Tuple(
                    elems
                        .iter()
                        .map(|e| canonicalize_type_inner(e, aliases, visiting))
                        .collect(),
                )
            }
        }
        TypeExpr::Fn { params, ret } => CanonType::Fn(
            params
                .iter()
                .map(|p| canonicalize_type_inner(p, aliases, visiting))
                .collect(),
            Box::new(canonicalize_type_inner(ret, aliases, visiting)),
        ),
        TypeExpr::Circuit { input, output } => CanonType::Fn(
            vec![canonicalize_type_inner(input, aliases, visiting)],
            Box::new(canonicalize_type_inner(output, aliases, visiting)),
        ),
        TypeExpr::Share { .. } => CanonType::Any,
        TypeExpr::Named { path, args } => {
            if path.is_empty() {
                return CanonType::Any;
            }
            let full = path.join(".");
            let last = path.last().map(String::as_str).unwrap_or("");

            // Cycle-safe recursive alias expansion when invoked with no type args.
            if args.is_empty() {
                let alias_key = if aliases.contains(&full) {
                    Some(full.as_str())
                } else if path.len() == 1 && aliases.contains(last) {
                    Some(last)
                } else {
                    None
                };
                if let Some(key) = alias_key {
                    if visiting.iter().any(|v| v == key) {
                        // Break recursive alias cycle safely.
                        return CanonType::Named(key.to_string());
                    }
                    if let Some(target) = aliases.get(key) {
                        visiting.push(key.to_string());
                        let resolved = canonicalize_type_inner(target, aliases, visiting);
                        visiting.pop();
                        return resolved;
                    }
                }
            }

            match last {
                "Int" | "int" => CanonType::Int,
                "Nat" | "nat" | "UInt" | "usize" => CanonType::Nat,
                "Bool" | "bool" => CanonType::Bool,
                "Str" | "String" | "str" => CanonType::Str,
                "Float" | "Real" | "f64" | "Prob" => CanonType::Float,
                "Byte" | "u8" => CanonType::Byte,
                "Bytes" | "bytes" => CanonType::Bytes,
                "Unit" | "Void" | "None" => CanonType::Unit,
                "Any" | "Unknown" => CanonType::Any,
                "Elem" | "Msg" if path.len() == 1 => CanonType::Any,
                "Secret" => {
                    let inner = first_type_arg(args)
                        .map(|t| canonicalize_type_inner(t, aliases, visiting))
                        .unwrap_or(CanonType::Any);
                    CanonType::Secret(Box::new(inner))
                }
                "Public" => {
                    let inner = first_type_arg(args)
                        .map(|t| canonicalize_type_inner(t, aliases, visiting))
                        .unwrap_or(CanonType::Any);
                    CanonType::Public(Box::new(inner))
                }
                "Bits" | "BitVec" => CanonType::Bits(first_u64_arg(args)),
                "Word" => CanonType::Word(first_u64_arg(args)),
                "u16" => CanonType::Word(Some(16)),
                "u32" => CanonType::Word(Some(32)),
                "u64" => CanonType::Word(Some(64)),
                "u128" => CanonType::Word(Some(128)),
                "Z" => {
                    if let Some(first) = args.first() {
                        CanonType::ZMod(parse_mod_arg(first))
                    } else {
                        CanonType::Int
                    }
                }
                "F" | "GF" => {
                    if let Some(first) = args.first() {
                        CanonType::Field(parse_mod_arg(first))
                    } else {
                        CanonType::Field(ModSpec::Symbolic("p".to_string()))
                    }
                }
                "List" | "Vec" | "Array" | "Seq" => {
                    let elem = first_type_arg(args)
                        .map(|t| canonicalize_type_inner(t, aliases, visiting))
                        .unwrap_or(CanonType::Any);
                    let len = args.get(1).and_then(type_arg_to_u64);
                    CanonType::Array(Box::new(elem), len)
                }
                "Set" => {
                    let elem = first_type_arg(args)
                        .map(|t| canonicalize_type_inner(t, aliases, visiting))
                        .unwrap_or(CanonType::Any);
                    CanonType::Set(Box::new(elem))
                }
                "Map" | "Dict" | "Table" => {
                    let k = first_type_arg(args)
                        .map(|t| canonicalize_type_inner(t, aliases, visiting))
                        .unwrap_or(CanonType::Any);
                    let v = nth_type_arg(args, 1)
                        .map(|t| canonicalize_type_inner(t, aliases, visiting))
                        .unwrap_or(CanonType::Any);
                    CanonType::Map(Box::new(k), Box::new(v))
                }
                "Qubit" => CanonType::Qubit,
                "QReg" => CanonType::QReg,
                "Lattice" => CanonType::Lattice,
                "Matrix" => CanonType::Matrix,
                "Point" | "GroupElem" => CanonType::Point(first_ident_arg(args)),
                other => {
                    // Normalize `Z_26` -> `ZMod(Const(26))`, `Z_q` -> `ZMod(Symbolic("q"))`
                    if let Some(rest) = other.strip_prefix("Z_") {
                        if !rest.is_empty() {
                            return CanonType::ZMod(parse_mod_str(rest));
                        }
                    }
                    // Normalize `F_p` -> `Field(Symbolic("p"))`, `F_2` -> `Field(Const(2))`
                    if let Some(rest) = other.strip_prefix("F_") {
                        if !rest.is_empty() {
                            return CanonType::Field(parse_mod_str(rest));
                        }
                    }
                    CanonType::Named(full)
                }
            }
        }
    }
}

/// Reflexive, symmetric compatibility relation between two canonical types (`J.7-3`, `G12`).
///
/// Key invariants:
/// - `Any` is compatible with every type.
/// - `Z_26 == Z(26)`, `Z_q == Z(q)`, `F_p == F(p)`.
/// - `Byte` is compatible with `Bits(Some(8))`, `Bits(None)`, and numeric scalar types (`Int`, `Nat`, `Word`, `ZMod`, `Field`).
/// - `Byte[*]` / `Byte[N]` are compatible with `Bytes` and `Bits(_)`.
/// - `Bytes` and `Bits(_)` are compatible with each other.
/// - `Bits(_)` is STRICTLY incompatible with `Int`/`Nat`/`ZMod`/`Field` (CHK-07: literal-only
///   comparisons are handled by [`comparison_rule`]; returns/assignments require explicit
///   `int(x)` / `bits(x, n)` conversions).
/// - `Str` and `Bool` are STRICTLY incompatible with `Int`, `Nat`, `Float`, `Byte`, `Bytes`, `Bits(_)`, `Word(_)`, `ZMod(_)`, `Field(_)`, and with each other.
/// - `Int` / `Nat` / `Float` are STRICTLY incompatible with `Bytes` (so returning `Int` from `-> Bytes` is caught!).
pub fn types_compatible(a: &CanonType, b: &CanonType) -> bool {
    if matches!(a, CanonType::Any) || matches!(b, CanonType::Any) {
        return true;
    }
    if a == b {
        return true;
    }

    match (a, b) {
        // Secrecy labels: preserve Secret/Public distinctions (no silent Secret -> Public erasure).
        (CanonType::Secret(x), CanonType::Secret(y))
        | (CanonType::Public(x), CanonType::Public(y)) => types_compatible(x, y),
        (CanonType::Secret(_), _) | (_, CanonType::Secret(_)) => false,
        (CanonType::Public(x), other) | (other, CanonType::Public(x)) => {
            types_compatible(x, other)
        }

        // Exact modulus/field matching (DEEP-SYN-02): distinct Z(p)/F(q) are incompatible.
        (CanonType::ZMod(m1), CanonType::ZMod(m2)) => m1 == m2,
        (CanonType::Field(m1), CanonType::Field(m2)) => m1 == m2,
        (CanonType::ZMod(_), CanonType::Field(_))
        | (CanonType::Field(_), CanonType::ZMod(_)) => false,
        (CanonType::Float, CanonType::ZMod(_) | CanonType::Field(_))
        | (CanonType::ZMod(_) | CanonType::Field(_), CanonType::Float) => false,

        // Curve scalar fields (`Scalar`, `P256.Scalar`, `Ristretto255.Scalar`, etc.) accept
        // integer / ZMod scalars while still rejecting Str, Bool, Bytes, and EC Points.
        (CanonType::Int | CanonType::Nat | CanonType::ZMod(_), CanonType::Named(n))
        | (CanonType::Named(n), CanonType::Int | CanonType::Nat | CanonType::ZMod(_))
            if n == "Scalar" || n.ends_with(".Scalar") =>
        {
            true
        }

        // Scalar integer/byte/float compatibility (preserving Byte <-> Int per existing rules).
        (
            CanonType::Int | CanonType::Nat | CanonType::Float | CanonType::Byte,
            CanonType::Int | CanonType::Nat | CanonType::Float | CanonType::Byte,
        ) => true,
        (CanonType::ZMod(_) | CanonType::Field(_), CanonType::Int | CanonType::Nat | CanonType::Byte)
        | (CanonType::Int | CanonType::Nat | CanonType::Byte, CanonType::ZMod(_) | CanonType::Field(_)) => true,

        // Word <-> numeric scalars & Word <-> Word
        (CanonType::Word(w1), CanonType::Word(w2)) => {
            w1.is_none() || w2.is_none() || w1 == w2
        }
        (
            CanonType::Word(_),
            CanonType::Int
            | CanonType::Nat
            | CanonType::Byte
            | CanonType::ZMod(_)
            | CanonType::Field(_),
        )
        | (
            CanonType::Int
            | CanonType::Nat
            | CanonType::Byte
            | CanonType::ZMod(_)
            | CanonType::Field(_),
            CanonType::Word(_),
        ) => true,

        // Bits <-> Bits / Word / Byte / Bytes
        (CanonType::Bits(w1), CanonType::Bits(w2)) => {
            w1.is_none() || w2.is_none() || w1 == w2
        }
        (CanonType::Bits(w1), CanonType::Word(w2)) | (CanonType::Word(w2), CanonType::Bits(w1)) => {
            w1.is_none() || w2.is_none() || w1 == w2
        }
        (CanonType::Bits(w), CanonType::Byte) | (CanonType::Byte, CanonType::Bits(w)) => {
            matches!(w, None | Some(8))
        }
        (CanonType::Bits(_), CanonType::Bytes) | (CanonType::Bytes, CanonType::Bits(_)) => true,

        // G12: Byte[*] / Byte[N] compatible with Bytes and matching-width Bits(8*N)
        (CanonType::Array(elem, _), CanonType::Bytes)
        | (CanonType::Bytes, CanonType::Array(elem, _)) => {
            matches!(
                elem.as_ref(),
                CanonType::Byte
                    | CanonType::Bits(Some(8))
                    | CanonType::Bits(None)
                    | CanonType::Int
                    | CanonType::Nat
                    | CanonType::Any
            )
        }
        (CanonType::Array(elem, len), CanonType::Bits(w))
        | (CanonType::Bits(w), CanonType::Array(elem, len)) => {
            let elem_ok = matches!(
                elem.as_ref(),
                CanonType::Byte
                    | CanonType::Bits(_)
                    | CanonType::Int
                    | CanonType::Nat
                    | CanonType::Any
            );
            let width_ok = match (len, w) {
                (Some(n), Some(bw)) if !matches!(elem.as_ref(), CanonType::Bits(Some(eb)) if *eb != 8) => {
                    n.checked_mul(8) == Some(*bw)
                }
                _ => true,
            };
            elem_ok && width_ok
        }

        // Array <-> Array
        (CanonType::Array(e1, l1), CanonType::Array(e2, l2)) => {
            types_compatible(e1, e2) && (l1.is_none() || l2.is_none() || l1 == l2)
        }

        // Matrix <-> nested Array (list-of-rows representation)
        (CanonType::Matrix, CanonType::Array(elem, _))
        | (CanonType::Array(elem, _), CanonType::Matrix) => {
            matches!(elem.as_ref(), CanonType::Array(_, _) | CanonType::Any)
        }

        // Set <-> Set
        (CanonType::Set(e1), CanonType::Set(e2)) => types_compatible(e1, e2),

        // Map <-> Map
        (CanonType::Map(k1, v1), CanonType::Map(k2, v2)) => {
            types_compatible(k1, k2) && types_compatible(v1, v2)
        }

        // Tuple <-> Tuple, and bare unparameterized `Tuple` <-> any Tuple(...)
        (CanonType::Tuple(t1), CanonType::Tuple(t2)) => {
            t1.len() == t2.len()
                && t1.iter().zip(t2.iter()).all(|(x, y)| types_compatible(x, y))
        }
        (CanonType::Tuple(_), CanonType::Named(n))
        | (CanonType::Named(n), CanonType::Tuple(_))
            if n == "Tuple" =>
        {
            true
        }

        // Fn <-> Fn
        (CanonType::Fn(p1, r1), CanonType::Fn(p2, r2)) => {
            p1.len() == p2.len()
                && p1.iter().zip(p2.iter()).all(|(x, y)| types_compatible(x, y))
                && types_compatible(r1, r2)
        }

        // Point <-> Point / matching Named (avoid collapsing distinct groups G1 vs G2)
        (CanonType::Point(g1), CanonType::Point(g2)) => {
            g1.is_none() || g2.is_none() || g1 == g2
        }
        (CanonType::Point(g), CanonType::Named(n))
        | (CanonType::Named(n), CanonType::Point(g)) => match g {
            None => true,
            Some(group) => {
                n == group
                    || n.strip_prefix(group.as_str())
                        .is_some_and(|rest| rest == ".Point" || rest == ".Elem")
            }
        },

        // Named user/algebraic types: allow interop with opaque non-Str/non-Bool types if algebra/struct,
        // while keeping Str and Bool strictly distinct from Named types.
        (CanonType::Named(a), CanonType::Named(b)) => a == b,

        _ => false,
    }
}

fn expr_literal_text(expr: &Expr) -> String {
    match expr {
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        _ => "<literal>".to_string(),
    }
}

/// CHK-07 static comparison rule for `==`, `!=`, and ordering.
///
/// `Bits(n)` and `Int` are distinct types. A `Bits(n)` value may be compared with an integer
/// literal that fits in `n` bits; every other cross-family comparison requires an explicit
/// `int(x)` / `bits(x, n)` conversion. Incompatible families are also rejected here (with
/// opaque user `Named` types treated as wildcard-compatible so algebraic placeholders such as
/// bare `Field` keep working). Returns `(message, repair)` when the comparison is ill-typed.
pub fn comparison_rule(
    op: BinOp,
    lhs_ty: &CanonType,
    rhs_ty: &CanonType,
    lhs_expr: &Expr,
    rhs_expr: &Expr,
) -> Option<(String, String)> {
    fn is_bits(t: &CanonType) -> bool {
        matches!(t, CanonType::Bits(_))
    }
    fn is_int_like(t: &CanonType) -> bool {
        matches!(
            t,
            CanonType::Int | CanonType::Nat | CanonType::ZMod(_) | CanonType::Field(_)
        )
    }
    /// `Some(Some(bit_length))` for a non-negative integer literal, `Some(None)` for a
    /// negative one, `None` when the expression is not an integer literal.
    fn int_literal_bits(expr: &Expr) -> Option<Option<u64>> {
        match expr {
            Expr::Int(n) => Some(if *n >= 0 {
                Some(128 - (*n as u128).leading_zeros() as u64)
            } else {
                None
            }),
            Expr::Unary { op: UnaryOp::Neg, expr: inner }
                if matches!(inner.node, Expr::Int(_) | Expr::BigInt(_)) =>
            {
                Some(None)
            }
            Expr::BigInt(s) => {
                let t = s.trim().replace('_', "");
                if t.starts_with('-') {
                    return Some(None);
                }
                let parsed = match t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
                    Some(hex) => num_bigint::BigUint::parse_bytes(hex.as_bytes(), 16),
                    None => num_bigint::BigUint::parse_bytes(t.as_bytes(), 10),
                };
                parsed.map(|v| Some(v.bits()))
            }
            _ => None,
        }
    }
    fn is_wildcard(t: &CanonType) -> bool {
        matches!(t, CanonType::Any | CanonType::Named(_))
    }
    let comparison_repair = "Convert explicitly with `int()`/`bits()` (e.g. `int(x)` or `bits(x, n)`) or compare values of the same type.".to_string();
    let sym = match op {
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        _ => return None,
    };

    // CHK-07: Bits(n) vs Int/Nat/ZMod/Field — literal-only comparison.
    if (is_bits(lhs_ty) && is_int_like(rhs_ty)) || (is_int_like(lhs_ty) && is_bits(rhs_ty)) {
        let (bits_ty, int_expr) = if is_bits(lhs_ty) {
            (lhs_ty, rhs_expr)
        } else {
            (rhs_ty, lhs_expr)
        };
        let width = match bits_ty {
            CanonType::Bits(w) => *w,
            _ => None,
        };
        if let Some(literal) = int_literal_bits(int_expr) {
            match (width, literal) {
                (Some(w), Some(len)) if len <= w as u64 => return None,
                (Some(w), Some(_)) => {
                    let shown = expr_literal_text(int_expr);
                    return Some((
                        format!(
                            "comparison `{sym}`: integer literal `{shown}` does not fit in `Bits({w})` (valid range 0..2^{w})"
                        ),
                        format!("Use a literal within `Bits({w})` or narrow the bitvector first with `bits(...)`."),
                    ));
                }
                (Some(_), None) => {
                    return Some((
                        format!(
                            "comparison `{sym}`: negative integer literal cannot be compared with `{bits_ty}` (bitvectors are unsigned)"
                        ),
                        comparison_repair,
                    ));
                }
                (None, _) => {
                    return Some((
                        format!(
                            "comparison `{sym}`: cannot compare dynamic-width `{bits_ty}` with an `Int` literal (width is not statically known)"
                        ),
                        comparison_repair,
                    ));
                }
            }
        }
        return Some((
            format!(
                "comparison `{sym}` cannot compare `{lhs_ty}` with `{rhs_ty}`: `Bits(n)` and `Int` are distinct types; only an integer literal that fits in `n` bits is allowed (convert explicitly with int()/bits(), e.g. int(x) or bits(x, n))"
            ),
            comparison_repair,
        ));
    }

    let ordering = matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
    if ordering && (matches!(lhs_ty, CanonType::Bool) || matches!(rhs_ty, CanonType::Bool)) {
        return Some((
            format!("ordered comparison `{sym}` cannot compare `{lhs_ty}` with `{rhs_ty}`"),
            "Compare values of compatible ordered types (both numeric or both `Str`).".to_string(),
        ));
    }
    if is_wildcard(lhs_ty) || is_wildcard(rhs_ty) || types_compatible(lhs_ty, rhs_ty) {
        return None;
    }
    Some((
        format!("comparison `{sym}` cannot compare `{lhs_ty}` with `{rhs_ty}` (incompatible types)"),
        comparison_repair,
    ))
}

/// Evaluate a constant non-negative `u64` expression (e.g., `8`, `128`, `2^8`, `4 * 4`).
pub fn eval_const_u64(expr: &Expr) -> Option<u64> {
    eval_const_u128(expr).and_then(|v| u64::try_from(v).ok())
}

/// Evaluate a constant signed `i128` expression (including unary `-`).
pub fn eval_const_i128(expr: &Expr) -> Option<i128> {
    match expr {
        Expr::Int(n) => Some(*n),
        Expr::BigInt(raw) => parse_u128_literal(raw).and_then(|v| i128::try_from(v).ok()),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => eval_const_i128(&inner.node).and_then(|v| v.checked_neg()),
        Expr::Binary { op, lhs, rhs } => {
            let a = eval_const_i128(&lhs.node)?;
            let b = eval_const_i128(&rhs.node)?;
            match op {
                BinOp::Add => a.checked_add(b),
                BinOp::Sub => a.checked_sub(b),
                BinOp::Mul => a.checked_mul(b),
                BinOp::Div if b != 0 => a.checked_div(b),
                BinOp::Mod if b != 0 => a.checked_rem(b),
                BinOp::Pow => u32::try_from(b).ok().and_then(|e| a.checked_pow(e)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Evaluate a constant non-negative `u128` expression.
pub fn eval_const_u128(expr: &Expr) -> Option<u128> {
    match expr {
        Expr::Int(n) if *n >= 0 => Some(*n as u128),
        Expr::BigInt(raw) => parse_u128_literal(raw),
        Expr::Unary {
            op: UnaryOp::Neg, ..
        } => None,
        Expr::Binary { op, lhs, rhs } => {
            let a = eval_const_u128(&lhs.node)?;
            let b = eval_const_u128(&rhs.node)?;
            match op {
                BinOp::Add => a.checked_add(b),
                BinOp::Sub => a.checked_sub(b),
                BinOp::Mul => a.checked_mul(b),
                BinOp::Div => {
                    if b == 0 {
                        None
                    } else {
                        Some(a / b)
                    }
                }
                BinOp::Pow => {
                    let exp = u32::try_from(b).ok()?;
                    a.checked_pow(exp)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn parse_u128_literal(raw: &str) -> Option<u128> {
    let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
    if let Some(hex) = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
    {
        u128::from_str_radix(hex, 16).ok()
    } else if let Some(bin) = cleaned
        .strip_prefix("0b")
        .or_else(|| cleaned.strip_prefix("0B"))
    {
        u128::from_str_radix(bin, 2).ok()
    } else if let Some(oct) = cleaned
        .strip_prefix("0o")
        .or_else(|| cleaned.strip_prefix("0O"))
    {
        u128::from_str_radix(oct, 8).ok()
    } else {
        cleaned.parse::<u128>().ok()
    }
}

fn parse_mod_str(s: &str) -> ModSpec {
    if let Ok(n) = s.parse::<u128>() {
        ModSpec::Const(n)
    } else {
        ModSpec::Symbolic(s.to_string())
    }
}

fn parse_mod_arg(arg: &TypeArg) -> ModSpec {
    match arg {
        TypeArg::Expr(e) => {
            if let Some(n) = eval_const_u128(&e.node) {
                ModSpec::Const(n)
            } else if let Expr::Ident(id) = &e.node {
                parse_mod_str(id)
            } else {
                ModSpec::Symbolic(crate::lower::format_expr(&e.node))
            }
        }
        TypeArg::Type(TypeExpr::Named { path, args }) if args.is_empty() && path.len() == 1 => {
            parse_mod_str(&path[0])
        }
        TypeArg::Named { value, .. } => parse_mod_arg(value),
        _ => ModSpec::Symbolic("*".to_string()),
    }
}

fn first_type_arg(args: &[TypeArg]) -> Option<&TypeExpr> {
    nth_type_arg(args, 0)
}

fn nth_type_arg(args: &[TypeArg], n: usize) -> Option<&TypeExpr> {
    let mut seen = 0usize;
    for a in args {
        let inner = match a {
            TypeArg::Named { value, .. } => value.as_ref(),
            other => other,
        };
        if let TypeArg::Type(ty) = inner {
            if seen == n {
                return Some(ty);
            }
            seen += 1;
        }
    }
    None
}

fn type_arg_to_u64(arg: &TypeArg) -> Option<u64> {
    match arg {
        TypeArg::Expr(e) => eval_const_u64(&e.node),
        TypeArg::Named { value, .. } => type_arg_to_u64(value),
        TypeArg::Type(TypeExpr::Named { path, args }) if args.is_empty() && path.len() == 1 => {
            path[0].parse::<u64>().ok()
        }
        _ => None,
    }
}

fn first_u64_arg(args: &[TypeArg]) -> Option<u64> {
    args.first().and_then(type_arg_to_u64)
}

fn first_ident_arg(args: &[TypeArg]) -> Option<String> {
    match args.first()? {
        TypeArg::Expr(e) => match &e.node {
            Expr::Ident(id) => Some(id.clone()),
            _ => None,
        },
        TypeArg::Type(TypeExpr::Named { path, .. }) if !path.is_empty() => Some(path.join(".")),
        TypeArg::Named { value, .. } => first_ident_arg(&[(*value.clone())]),
        _ => None,
    }
}
