//! Tier C static inverse derivation (Spec 13 §7.3).
//!
//! Transforms a pure `.oven` function AST into a real `.oven` function computing
//! the inverse with respect to one parameter (`wrt`). The resulting AST can be
//! executed, typechecked, formatted, lowered to Lean, and shown via
//! `oven compile --show-derived` / LSP hover.

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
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

/// Derive the Tier C inverse of `f` with respect to parameter `wrt`.
pub fn derive_inverse(
    f: &FnDecl,
    wrt: &str,
    ctx: &DeriveContext,
) -> Result<FnDecl, NotInvertible> {
    derive_inverse_with_trace(f, wrt, ctx).map(|d| d.decl)
}

/// Additive Step 7 entry point: derive the inverse and return the per-rule
/// trace recorded by the deriver (never synthesized independently).
pub fn derive_inverse_with_trace(
    f: &FnDecl,
    wrt: &str,
    ctx: &DeriveContext,
) -> Result<DerivedInverse, NotInvertible> {
    let mut stack = BTreeSet::new();
    derive_inverse_traced_inner(f, wrt, ctx, &mut stack)
}

fn derive_inverse_inner(
    f: &FnDecl,
    wrt: &str,
    ctx: &DeriveContext,
    stack: &mut BTreeSet<String>,
) -> Result<FnDecl, NotInvertible> {
    derive_inverse_traced_inner(f, wrt, ctx, stack).map(|d| d.decl)
}

fn derive_inverse_traced_inner(
    f: &FnDecl,
    wrt: &str,
    ctx: &DeriveContext,
    stack: &mut BTreeSet<String>,
) -> Result<DerivedInverse, NotInvertible> {
    if !stack.insert(f.name.clone()) {
        return Err(NotInvertible::new(
            format!("recursive inversion cycle involving `{}`", f.name),
            span_of_fn(f),
        ));
    }
    let res = Deriver::new(ctx, stack).and_then(|mut d| {
        let decl = d.derive(f, wrt)?;
        Ok(DerivedInverse {
            decl,
            steps: d.trace.clone(),
            context_stmts: d.context_stmts.clone(),
        })
    });
    stack.remove(&f.name);
    res
}

fn span_of_fn(f: &FnDecl) -> Span {
    f.body.first().map(|s| s.span).unwrap_or_default()
}

#[derive(Clone, Debug)]
enum Shape {
    Scalar,
    Bytes(Option<usize>),
    List(Box<Shape>, Option<usize>),
    Tuple(Vec<Shape>),
    Unknown,
}

impl Shape {
    fn inner(&self) -> Option<&Shape> {
        match self {
            Shape::List(inner, _) => Some(inner),
            _ => None,
        }
    }
    fn inner_len(&self) -> Option<usize> {
        match self {
            Shape::List(_, len) | Shape::Bytes(len) => *len,
            _ => None,
        }
    }
}

#[allow(dead_code)]
#[derive(Clone, Debug)]
enum TyKind {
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
    fn ring_modulus(&self) -> Option<BigInt> {
        match self {
            TyKind::Ring(n) => Some(n.clone()),
            TyKind::Word(w) => Some(BigInt::one() << (*w as usize)),
            TyKind::Byte => Some(BigInt::from(256u32)),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
enum Target {
    Var(String),
    Index { base: String, index: String },
}

impl Target {
    fn var(&self) -> &str {
        match self {
            Target::Var(v) => v,
            Target::Index { base, .. } => base,
        }
    }
}

struct Deriver<'a> {
    ctx: &'a DeriveContext,
    stack: &'a mut BTreeSet<String>,
    var_types: BTreeMap<String, TyKind>,
    var_shapes: BTreeMap<String, Shape>,
    trace: Vec<TraceRule>,
    context_stmts: Vec<Spanned<Stmt>>,
}

impl<'a> Deriver<'a> {
    fn new(ctx: &'a DeriveContext, stack: &'a mut BTreeSet<String>) -> Result<Self, NotInvertible> {
        Ok(Self {
            ctx,
            stack,
            var_types: BTreeMap::new(),
            var_shapes: BTreeMap::new(),
            trace: Vec::new(),
            context_stmts: Vec::new(),
        })
    }

    fn derive(&mut self, f: &FnDecl, wrt: &str) -> Result<FnDecl, NotInvertible> {
        let wrt_idx = f.params.iter().position(|p| p.name == wrt).ok_or_else(|| {
            NotInvertible::new(
                format!(
                    "function `{}` has no parameter named `{wrt}` (parameters: [{}])",
                    f.name,
                    f.params
                        .iter()
                        .map(|p| p.name.as_str())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                span_of_fn(f),
            )
        })?;
        let old_ret = f.ret.clone();
        let old_wrt_ty = f.params[wrt_idx].ty.clone();

        for p in &f.params {
            let ty = self.resolve_ty(p.ty.as_ref(), 0);
            let shape = self.shape_from_type(p.ty.as_ref(), 0);
            self.var_types.insert(p.name.clone(), ty);
            self.var_shapes.insert(p.name.clone(), shape);
        }

        let (stmts, output_expr, output_span) = extract_output(&f.body).ok_or_else(|| {
            NotInvertible::new("function body has no return/output expression", span_of_fn(f))
        })?;

        for st in &f.body {
            self.scan_forbidden(&st.node, st.span)?;
        }

        let mut data_vars: BTreeSet<String> = BTreeSet::new();
        data_vars.insert(wrt.to_string());
        let mut is_data: Vec<bool> = Vec::with_capacity(stmts.len());
        for st in &stmts {
            let data = self.stmt_affects_data(&st.node, &data_vars);
            if data {
                let prev = data_vars.clone();
                self.add_data_assigned_vars(&st.node, &prev, &mut data_vars);
            }
            self.infer_stmt_shape(&st.node);
            is_data.push(data);
        }
        let output_depends = self.expr_uses_vars(&output_expr.node, &data_vars);
        if !output_depends {
            return Err(NotInvertible::new(
                format!("invertible function output does not depend on `{wrt}` (not injective)"),
                output_span,
            ));
        }

        let mut context_stmts: Vec<Spanned<Stmt>> = Vec::new();
        let mut data_indices: Vec<usize> = Vec::new();
        for (i, st) in stmts.iter().enumerate() {
            if is_data[i] {
                data_indices.push(i);
            } else {
                context_stmts.push(st.clone());
            }
        }

        let mut out_stmts: Vec<Spanned<Stmt>> = Vec::new();
        let mut active: Vec<String>;
        let mut destructured_from_wrt: Option<Vec<String>> = None;

        match &output_expr.node {
            Expr::Ident(v) if data_vars.contains(v) => {
                if v != wrt {
                    out_stmts.push(sp_stmt(Stmt::Assign {
                        pattern: Pattern::Ident(v.clone()),
                        ty: None,
                        value: sp(Expr::Ident(wrt.to_string())),
                    }));
                }
                active = vec![v.clone()];
            }
            Expr::Tuple(elems)
                if !elems.is_empty()
                    && elems.iter().all(|e| match &e.node {
                        Expr::Ident(v) => data_vars.contains(v),
                        _ => false,
                    }) =>
            {
                let names: Vec<String> = elems
                    .iter()
                    .map(|e| match &e.node {
                        Expr::Ident(v) => v.clone(),
                        _ => unreachable!(),
                    })
                    .collect();
                out_stmts.push(sp_stmt(Stmt::Assign {
                    pattern: Pattern::Tuple(
                        names.iter().map(|n| Pattern::Ident(n.clone())).collect(),
                    ),
                    ty: None,
                    value: sp(Expr::Ident(wrt.to_string())),
                }));
                active = names;
            }
            _ => {
                let refs = self.expr_data_refs(&output_expr.node, &data_vars);
                let mut refs_iter = refs.into_iter();
                let (Some(state_var), None) = (refs_iter.next(), refs_iter.next()) else {
                    return Err(NotInvertible::new(
                        "output expression must depend on exactly one data-path variable (or be a tuple of data variables)",
                        output_span,
                    ));
                };
                let inv_expr = self.invert_transform(
                    &output_expr,
                    &Target::Var(state_var.clone()),
                    sp(Expr::Ident(wrt.to_string())),
                    output_span,
                )?;
                out_stmts.push(sp_stmt(Stmt::Assign {
                    pattern: Pattern::Ident(state_var.clone()),
                    ty: None,
                    value: inv_expr,
                }));
                active = vec![state_var];
            }
        }

        let mut skip_indices: BTreeSet<usize> = BTreeSet::new();
        for &idx in data_indices.iter().rev() {
            if skip_indices.contains(&idx) {
                continue;
            }
            let st = &stmts[idx];
            self.invert_stmt_reverse(
                &st.node,
                st.span,
                &mut active,
                &data_vars,
                &mut context_stmts,
                &mut out_stmts,
                &mut destructured_from_wrt,
                &stmts,
                &data_indices,
                idx,
                &mut skip_indices,
            )?;
        }

        self.context_stmts = context_stmts.clone();
        let mut body: Vec<Spanned<Stmt>> = Vec::new();
        for st in context_stmts {
            body.push(st);
        }
        body.extend(out_stmts);
        let ret_expr = if active.len() == 1 {
            sp(Expr::Ident(active[0].clone()))
        } else {
            sp(Expr::Tuple(
                active.iter().map(|v| sp(Expr::Ident(v.clone()))).collect(),
            ))
        };
        let _ = &destructured_from_wrt;
        body.push(sp_stmt(Stmt::Return(Some(ret_expr))));

        let mut params = f.params.clone();
        params[wrt_idx].ty = old_ret;
        params[wrt_idx].default = None;
        let mut attrs = Vec::new();
        for a in &f.attrs {
            if a.name != "inverse" && a.name != "one_way" {
                attrs.push(a.clone());
            }
        }

        Ok(FnDecl {
            name: format!("{}_inv", f.name),
            attrs,
            params,
            ret: old_wrt_ty,
            body,
            cost: None,
            decreases: None,
        })
    }

    // ------------------------------------------------------------------
    // Rejected constructs
    // ------------------------------------------------------------------
    fn scan_forbidden(&self, stmt: &Stmt, span: Span) -> Result<(), NotInvertible> {
        match stmt {
            Stmt::Sample { .. } => Err(NotInvertible::new(
                "randomness (`<-$`) cannot be inverted",
                span,
            )),
            Stmt::While { .. } => Err(NotInvertible::new(
                "`while` loops are outside the Tier C reversible subset",
                span,
            )),
            Stmt::Loop { .. } => Err(NotInvertible::new(
                "`loop` statements are outside the Tier C reversible subset",
                span,
            )),
            Stmt::Assign { value, .. } => self.scan_expr_forbidden(&value.node, span),
            Stmt::Return(Some(e)) | Stmt::Expr(e) => self.scan_expr_forbidden(&e.node, span),
            Stmt::For { body, .. } => {
                for s in body {
                    self.scan_forbidden(&s.node, s.span)?;
                }
                Ok(())
            }
            Stmt::If { then_branch, else_branch, .. } => {
                for s in then_branch {
                    self.scan_forbidden(&s.node, s.span)?;
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        self.scan_forbidden(&s.node, s.span)?;
                    }
                }
                Ok(())
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    for s in body {
                        self.scan_forbidden(&s.node, s.span)?;
                    }
                }
                Ok(())
            }
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
                self.scan_expr_forbidden(&cond.node, span)
            }
            _ => Ok(()),
        }
    }

    fn scan_expr_forbidden(&self, expr: &Expr, span: Span) -> Result<(), NotInvertible> {
        match expr {
            Expr::InlineSample(_) => Err(NotInvertible::new(
                "randomness (`<-$`/sample) cannot be inverted",
                span,
            )),
            Expr::Call { callee, args, .. } => {
                if let Some(name) = callee_ident(callee) {
                    if is_probabilistic_builtin(&name) {
                        return Err(NotInvertible::new(
                            format!("call to randomized builtin `{name}` cannot be inverted"),
                            span,
                        ));
                    }
                }
                self.scan_expr_forbidden(&callee.node, span)?;
                for a in args {
                    self.scan_expr_forbidden(&a.value.node, span)?;
                }
                Ok(())
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.scan_expr_forbidden(&lhs.node, span)?;
                self.scan_expr_forbidden(&rhs.node, span)
            }
            Expr::Unary { expr, .. } => self.scan_expr_forbidden(&expr.node, span),
            Expr::Field { base, .. } => self.scan_expr_forbidden(&base.node, span),
            Expr::Index { base, index } => {
                self.scan_expr_forbidden(&base.node, span)?;
                self.scan_expr_forbidden(&index.node, span)
            }
            Expr::Slice { base, start, end } => {
                self.scan_expr_forbidden(&base.node, span)?;
                if let Some(s) = start {
                    self.scan_expr_forbidden(&s.node, span)?;
                }
                if let Some(e) = end {
                    self.scan_expr_forbidden(&e.node, span)?;
                }
                Ok(())
            }
            Expr::Range { start, end, .. } => {
                self.scan_expr_forbidden(&start.node, span)?;
                self.scan_expr_forbidden(&end.node, span)
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.scan_expr_forbidden(&x.node, span)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    // ------------------------------------------------------------------
    // Type & shape helpers
    // ------------------------------------------------------------------
    fn resolve_ty(&self, ty: Option<&TypeExpr>, depth: usize) -> TyKind {
        if depth > 16 {
            return TyKind::Unknown;
        }
        let Some(ty) = ty else {
            return TyKind::Unknown;
        };
        match ty {
            TypeExpr::Bits(Some(e)) => {
                let w = self.eval_const_i128(e).unwrap_or(0);
                if w == 8 {
                    TyKind::Byte
                } else if w > 0 {
                    TyKind::Bits(w as u32)
                } else {
                    TyKind::Unknown
                }
            }
            TypeExpr::Bits(None) => TyKind::Unknown,
            TypeExpr::Word(e) => {
                let w = self.eval_const_i128(e).unwrap_or(0);
                if w > 0 {
                    TyKind::Word(w as u32)
                } else {
                    TyKind::Unknown
                }
            }
            TypeExpr::Array { elem, len } => {
                let inner = self.resolve_ty(Some(elem), depth + 1);
                let l = len
                    .as_ref()
                    .and_then(|e| self.eval_const_i128(e))
                    .and_then(|n| if n >= 0 { Some(n as usize) } else { None });
                TyKind::Array(Box::new(inner), l)
            }
            TypeExpr::Tuple(xs) => TyKind::Tuple(
                xs.iter()
                    .map(|t| self.resolve_ty(Some(t), depth + 1))
                    .collect(),
            ),
            TypeExpr::Named { path, args } => {
                let last = path.last().map(String::as_str).unwrap_or("");
                match last {
                    "Int" | "Nat" => return TyKind::Int,
                    "Byte" => return TyKind::Byte,
                    "Matrix" => return TyKind::Matrix,
                    "Bytes" => return TyKind::Array(Box::new(TyKind::Byte), None),
                    _ => {}
                }
                if let Some(rest) = last.strip_prefix("Z_").or_else(|| last.strip_prefix("F_")) {
                    if let Ok(n) = rest.parse::<i128>() {
                        if n > 0 {
                            return TyKind::Ring(BigInt::from(n));
                        }
                    }
                }
                if (last == "Z" || last == "F") && args.len() == 1 {
                    if let TypeArg::Expr(e) = &args[0] {
                        if let Expr::Int(n) = &e.node {
                            if *n > 0 {
                                return TyKind::Ring(BigInt::from(*n));
                            }
                        }
                    }
                }
                if last == "GF" && !args.is_empty() {
                    if let TypeArg::Expr(e) = &args[0] {
                        if let Some(order) = self.eval_const_i128(e) {
                            if order >= 2 && (order & (order - 1)) == 0 {
                                let deg = (127 - order.leading_zeros()) as u32;
                                let mask = if deg >= 64 { u64::MAX } else { (1u64 << deg) - 1 };
                                let poly = if let Some(TypeArg::Expr(pe)) = args.get(1) {
                                    self.eval_const_i128(pe).unwrap_or(0x11b) as u64 & mask
                                } else if deg == 8 {
                                    0x11b
                                } else {
                                    0
                                };
                                return TyKind::GF { deg, poly };
                            }
                        }
                    }
                }
                if let Some((deg, poly)) = self.ctx.gf_fields.get(last) {
                    return TyKind::GF {
                        deg: *deg as u32,
                        poly: *poly,
                    };
                }
                if let Some(alias) = self.ctx.type_aliases.get(last) {
                    return self.resolve_ty(Some(alias), depth + 1);
                }
                if let Some(expr) = self.ctx.consts.get(last) {
                    if let Some(t) = self.ty_from_gf_call(expr) {
                        return t;
                    }
                }
                TyKind::Unknown
            }
            _ => TyKind::Unknown,
        }
    }

    fn ty_from_gf_call(&self, expr: &Spanned<Expr>) -> Option<TyKind> {
        if let Expr::Call { callee, args, .. } = &expr.node {
            if callee_ident(callee).as_deref() == Some("GF") && !args.is_empty() {
                if let Some(order) = self.eval_const_i128(&args[0].value) {
                    if order >= 2 && (order & (order - 1)) == 0 {
                        let deg = (127 - order.leading_zeros()) as u32;
                        let mask = if deg >= 64 { u64::MAX } else { (1u64 << deg) - 1 };
                        let poly = if let Some(a1) = args.get(1) {
                            self.eval_const_i128(&a1.value).unwrap_or(0x11b) as u64 & mask
                        } else if deg == 8 {
                            0x11b
                        } else {
                            0
                        };
                        return Some(TyKind::GF { deg, poly });
                    }
                }
            }
        }
        None
    }

    fn shape_from_type(&self, ty: Option<&TypeExpr>, depth: usize) -> Shape {
        if depth > 16 {
            return Shape::Unknown;
        }
        let Some(ty) = ty else {
            return Shape::Unknown;
        };
        match ty {
            TypeExpr::Bits(Some(e)) => {
                let w = self.eval_const_i128(e).unwrap_or(0);
                if w == 8 {
                    Shape::Scalar
                } else if w > 0 {
                    Shape::Bytes(Some(((w as usize) + 7) / 8))
                } else {
                    Shape::Unknown
                }
            }
            TypeExpr::Bits(None) => Shape::Bytes(None),
            TypeExpr::Word(_) => Shape::Scalar,
            TypeExpr::Array { elem, len } => {
                let inner = self.shape_from_type(Some(elem), depth + 1);
                let l = len
                    .as_ref()
                    .and_then(|e| self.eval_const_i128(e))
                    .and_then(|n| if n >= 0 { Some(n as usize) } else { None });
                Shape::List(Box::new(inner), l)
            }
            TypeExpr::Tuple(xs) => Shape::Tuple(
                xs.iter()
                    .map(|t| self.shape_from_type(Some(t), depth + 1))
                    .collect(),
            ),
            TypeExpr::Named { path, .. } => {
                let last = path.last().map(String::as_str).unwrap_or("");
                match last {
                    "Byte" => Shape::Scalar,
                    "Bytes" => Shape::Bytes(None),
                    "Int" | "Nat" => Shape::Scalar,
                    "Matrix" => Shape::Unknown,
                    _ => {
                        if let Some(alias) = self.ctx.type_aliases.get(last) {
                            self.shape_from_type(Some(alias), depth + 1)
                        } else {
                            Shape::Unknown
                        }
                    }
                }
            }
            _ => Shape::Unknown,
        }
    }

    fn infer_shape_expr(&self, expr: &Expr) -> Shape {
        match expr {
            Expr::Ident(n) => self.var_shapes.get(n).cloned().unwrap_or(Shape::Unknown),
            Expr::Int(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Bits { .. } | Expr::Card(_) => {
                Shape::Scalar
            }
            Expr::HexBytes(bs) => Shape::Bytes(Some(bs.len())),
            Expr::Str(_) => Shape::Unknown,
            Expr::List(xs) => {
                let inner = xs
                    .first()
                    .map(|e| self.infer_shape_expr(&e.node))
                    .unwrap_or(Shape::Unknown);
                Shape::List(Box::new(inner), Some(xs.len()))
            }
            Expr::Tuple(xs) => {
                Shape::Tuple(xs.iter().map(|e| self.infer_shape_expr(&e.node)).collect())
            }
            Expr::Range { .. } => Shape::List(Box::new(Shape::Scalar), None),
            Expr::Index { base, .. } => match self.infer_shape_expr(&base.node) {
                Shape::List(inner, _) => *inner,
                _ => Shape::Unknown,
            },
            Expr::Slice { base, .. } => match self.infer_shape_expr(&base.node) {
                Shape::List(inner, _) => Shape::List(inner, None),
                Shape::Bytes(_) => Shape::Bytes(None),
                _ => Shape::Unknown,
            },
            Expr::Binary { lhs, rhs, .. } => {
                let ls = self.infer_shape_expr(&lhs.node);
                if matches!(ls, Shape::Unknown) {
                    self.infer_shape_expr(&rhs.node)
                } else {
                    ls
                }
            }
            Expr::Unary { expr: e, .. } => self.infer_shape_expr(&e.node),
            Expr::Field { base, field } => {
                if field == "len" {
                    Shape::Scalar
                } else {
                    self.infer_shape_expr(&base.node)
                }
            }
            Expr::Call { callee, args, .. } => {
                if let Expr::Field { base, field } = &callee.node {
                    if matches!(field.as_str(), "map" | "map2d" | "map_deep") {
                        return self.infer_shape_expr(&base.node);
                    }
                }
                if let Some(name) = callee_ident(callee) {
                    match name.as_str() {
                        "map" | "map2d" | "map_deep" => {
                            if let Some(seq) = args.first() {
                                return self.infer_shape_expr(&seq.value.node);
                            }
                        }
                        "chunks" => {
                            if args.len() == 2 {
                                let n = self
                                    .eval_const_i128(&args[1].value)
                                    .unwrap_or(0)
                                    .max(1) as usize;
                                let s = self.infer_shape_expr(&args[0].value.node);
                                let elem = match &s {
                                    Shape::List(inner, _) => (**inner).clone(),
                                    Shape::Bytes(_) => Shape::Scalar,
                                    _ => Shape::Unknown,
                                };
                                let outer = s.inner_len().map(|len| (len + n - 1) / n);
                                return Shape::List(
                                    Box::new(Shape::List(Box::new(elem), Some(n))),
                                    outer,
                                );
                            }
                        }
                        "flatten" => {
                            if let Some(arg) = args.first() {
                                let s = self.infer_shape_expr(&arg.value.node);
                                let outer_len = s.inner_len();
                                if let Shape::List(inner, _) = s {
                                    return match *inner {
                                        Shape::List(e, len) => {
                                            let n = len.or(outer_len);
                                            Shape::List(e, n)
                                        }
                                        other => Shape::List(Box::new(other), None),
                                    };
                                }
                            }
                        }
                        "reshape" => {
                            if args.len() >= 2 {
                                let mut dims = Vec::new();
                                let mut ok = true;
                                if args.len() == 2 {
                                    if let Expr::List(ds) | Expr::Tuple(ds) = &args[1].value.node {
                                        for d in ds {
                                            if let Some(n) = self.eval_const_i128(d) {
                                                dims.push(n as usize);
                                            } else {
                                                ok = false;
                                            }
                                        }
                                    } else {
                                        ok = false;
                                    }
                                } else {
                                    for a in &args[1..] {
                                        if let Some(n) = self.eval_const_i128(&a.value) {
                                            dims.push(n as usize);
                                        } else {
                                            ok = false;
                                        }
                                    }
                                }
                                if ok && !dims.is_empty() {
                                    let elem = self
                                        .infer_shape_expr(&args[0].value.node)
                                        .inner()
                                        .cloned()
                                        .unwrap_or(Shape::Scalar);
                                    let mut sh = Shape::List(Box::new(elem), dims.pop());
                                    while let Some(d) = dims.pop() {
                                        sh = Shape::List(Box::new(sh), Some(d));
                                    }
                                    return sh;
                                }
                            }
                        }
                        "rotl" | "rotr" | "reverse" | "reversed" => {
                            if let Some(arg) = args.first() {
                                return self.infer_shape_expr(&arg.value.node);
                            }
                        }
                        "Byte" | "int" | "float" | "abs" => return Shape::Scalar,
                        "to_bytes_be" | "to_bytes_le" | "from_bits" | "to_bits"
                        | "pad_10star" | "xor_bytes" => return Shape::Bytes(None),
                        "list" | "set" | "keys" | "values" | "sort" | "filter" | "range" => {
                            return Shape::List(Box::new(Shape::Scalar), None)
                        }
                        "GF" | "Z" => return Shape::Unknown,
                        _ => {
                            if let Some(fd) = self.ctx.functions.get(&name) {
                                return self.shape_from_type(fd.ret.as_ref(), 0);
                            }
                        }
                    }
                }
                Shape::Unknown
            }
            Expr::ListComp { elem, .. } => {
                Shape::List(Box::new(self.infer_shape_expr(&elem.node)), None)
            }
            Expr::SetComp { elem, .. } => {
                Shape::List(Box::new(self.infer_shape_expr(&elem.node)), None)
            }
            Expr::IfExpr { then_expr, else_expr, .. } => {
                let a = self.infer_shape_expr(&then_expr.node);
                if matches!(a, Shape::Unknown) {
                    self.infer_shape_expr(&else_expr.node)
                } else {
                    a
                }
            }
            _ => Shape::Unknown,
        }
    }

    fn infer_stmt_shape(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Assign { pattern, value, .. } => {
                let shape = self.infer_shape_expr(&value.node);
                match pattern {
                    Pattern::Ident(v) => {
                        let ty = self.expr_ty(value);
                        if !matches!(ty, TyKind::Unknown) {
                            self.var_types.insert(v.clone(), ty);
                        }
                        if !matches!(shape, Shape::Unknown) {
                            self.var_shapes.insert(v.clone(), shape);
                        }
                    }
                    Pattern::Tuple(ps) => {
                        if let Expr::Tuple(xs) = &value.node {
                            for (p, x) in ps.iter().zip(xs.iter()) {
                                if let Pattern::Ident(v) = p {
                                    let t = self.expr_ty(x);
                                    if !matches!(t, TyKind::Unknown) {
                                        self.var_types.insert(v.clone(), t);
                                    }
                                    let s = self.infer_shape_expr(&x.node);
                                    if !matches!(s, Shape::Unknown) {
                                        self.var_shapes.insert(v.clone(), s);
                                    }
                                }
                            }
                        } else if let Shape::Tuple(ss) = &shape {
                            for (p, s) in ps.iter().zip(ss.iter()) {
                                if let Pattern::Ident(v) = p {
                                    if !matches!(s, Shape::Unknown) {
                                        self.var_shapes.insert(v.clone(), s.clone());
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            Stmt::For { var, iter, body } => {
                if let Pattern::Ident(v) = var {
                    self.var_types.entry(v.clone()).or_insert(TyKind::Int);
                    let _ = iter;
                }
                for s in body {
                    self.infer_stmt_shape(&s.node);
                }
            }
            Stmt::If { then_branch, else_branch, .. } => {
                for s in then_branch {
                    self.infer_stmt_shape(&s.node);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        self.infer_stmt_shape(&s.node);
                    }
                }
            }
            _ => {}
        }
    }

    fn expr_ty(&self, expr: &Spanned<Expr>) -> TyKind {
        match &expr.node {
            Expr::Ident(n) => self.var_types.get(n).cloned().unwrap_or(TyKind::Unknown),
            Expr::Int(_) => TyKind::Int,
            Expr::Bits { width: Some(w), .. } => {
                if *w == 8 {
                    TyKind::Byte
                } else {
                    TyKind::Bits(*w as u32)
                }
            }
            Expr::HexBytes(_) => TyKind::Array(Box::new(TyKind::Byte), None),
            Expr::Unary { expr: e, .. } => self.expr_ty(e),
            Expr::Binary { op, lhs, rhs } => {
                let lt = self.expr_ty(lhs);
                let rt = self.expr_ty(rhs);
                match op {
                    BinOp::Mod => {
                        if matches!(lt, TyKind::Int) && matches!(rt, TyKind::Int) {
                            TyKind::Int
                        } else if matches!(lt, TyKind::Unknown) {
                            rt
                        } else {
                            lt
                        }
                    }
                    BinOp::Add | BinOp::Sub | BinOp::Mul => {
                        if matches!(lt, TyKind::GF { .. }) {
                            lt
                        } else if matches!(rt, TyKind::GF { .. }) {
                            rt
                        } else if matches!(lt, TyKind::Ring(_)) {
                            lt
                        } else if matches!(rt, TyKind::Ring(_)) {
                            rt
                        } else if matches!(lt, TyKind::Word(_)) {
                            lt
                        } else if matches!(rt, TyKind::Word(_)) {
                            rt
                        } else if matches!(lt, TyKind::Array(_, _)) {
                            lt
                        } else if matches!(rt, TyKind::Array(_, _)) {
                            rt
                        } else if matches!(lt, TyKind::Byte) {
                            lt
                        } else {
                            rt
                        }
                    }
                    BinOp::Xor | BinOp::BitAnd | BinOp::BitOr | BinOp::RotL | BinOp::RotR
                    | BinOp::Shl | BinOp::Shr => {
                        if matches!(lt, TyKind::Unknown) {
                            rt
                        } else {
                            lt
                        }
                    }
                    _ => TyKind::Unknown,
                }
            }
            Expr::Index { base, .. } => match self.expr_ty(base) {
                TyKind::Array(inner, _) => *inner,
                TyKind::Bits(_) => TyKind::Int,
                _ => TyKind::Unknown,
            },
            Expr::Slice { base, .. } => self.expr_ty(base),
            Expr::Card(_) => TyKind::Int,
            Expr::Tuple(xs) => TyKind::Tuple(xs.iter().map(|x| self.expr_ty(x)).collect()),
            Expr::List(xs) => {
                let inner = xs.first().map(|x| self.expr_ty(x)).unwrap_or(TyKind::Unknown);
                TyKind::Array(Box::new(inner), Some(xs.len()))
            }
            Expr::ListComp { elem, .. } => TyKind::Array(Box::new(self.expr_ty(elem)), None),
            Expr::Call { callee, args, .. } => {
                if let Expr::Field { base, field } = &callee.node {
                    if matches!(field.as_str(), "map" | "map2d" | "map_deep") {
                        return self.expr_ty(base);
                    }
                    if field == "len" {
                        return TyKind::Int;
                    }
                }
                if let Some(name) = callee_ident(callee) {
                    if let Some((deg, poly)) = self.ctx.gf_fields.get(&name) {
                        if !self.ctx.functions.contains_key(&name) {
                            return TyKind::GF {
                                deg: *deg as u32,
                                poly: *poly,
                            };
                        }
                    }
                    if let Some(e) = self.ctx.consts.get(&name) {
                        if let Some(t) = self.ty_from_gf_call(e) {
                            return t;
                        }
                    }
                    match name.as_str() {
                        "Byte" => return TyKind::Byte,
                        "GF" if !args.is_empty() => {
                            if let Some(order) = self.eval_const_i128(&args[0].value) {
                                if order >= 2 && (order & (order - 1)) == 0 {
                                    let deg = (127 - order.leading_zeros()) as u32;
                                    let mask =
                                        if deg >= 64 { u64::MAX } else { (1u64 << deg) - 1 };
                                    let poly = args
                                        .get(1)
                                        .and_then(|a| self.eval_const_i128(&a.value))
                                        .unwrap_or(0x11b) as u64
                                        & mask;
                                    return TyKind::GF { deg, poly };
                                }
                            }
                        }
                        "Z" if !args.is_empty() => {
                            if let Some(n) = self.eval_const_i128(&args[0].value) {
                                if n > 0 {
                                    return TyKind::Ring(BigInt::from(n));
                                }
                            }
                        }
                        "chunks" => {
                            let s = args.first().map(|a| self.infer_shape_expr(&a.value.node));
                            if matches!(s, Some(Shape::List(_, _))) {
                                return TyKind::Array(Box::new(TyKind::Unknown), None);
                            }
                        }
                        "flatten" => {
                            if let Some(arg) = args.first() {
                                let s = self.infer_shape_expr(&arg.value.node);
                                if let Shape::List(inner, _) = s {
                                    if matches!(*inner, Shape::List(_, _)) {
                                        return TyKind::Array(Box::new(TyKind::Unknown), None);
                                    }
                                }
                            }
                        }
                        "rotl" | "rotr" | "reverse" | "reversed" | "map" | "map2d"
                        | "map_deep" => {
                            if let Some(a) = args.first() {
                                return self.expr_ty(&a.value);
                            }
                        }
                        "len" => return TyKind::Int,
                        "int" | "float" => return TyKind::Int,
                        "to_bytes_be" | "to_bytes_le" | "from_bits" | "pad_10star" => {
                            return TyKind::Array(Box::new(TyKind::Byte), None)
                        }
                        _ => {
                            if let Some(fd) = self.ctx.functions.get(&name) {
                                return self.resolve_ty(fd.ret.as_ref(), 0);
                            }
                        }
                    }
                }
                TyKind::Unknown
            }
            Expr::Field { base, field } => {
                if field == "len" {
                    TyKind::Int
                } else {
                    self.expr_ty(base)
                }
            }
            Expr::IfExpr { then_expr, else_expr, .. } => {
                let t = self.expr_ty(then_expr);
                if matches!(t, TyKind::Unknown) {
                    self.expr_ty(else_expr)
                } else {
                    t
                }
            }
            _ => TyKind::Unknown,
        }
    }

    fn target_type(&self, target: &Target) -> TyKind {
        match target {
            Target::Var(v) => self.var_types.get(v).cloned().unwrap_or(TyKind::Unknown),
            Target::Index { base, .. } => match self.var_types.get(base) {
                Some(TyKind::Array(inner, _)) => (**inner).clone(),
                _ => TyKind::Unknown,
            },
        }
    }

    fn eval_const_i128(&self, expr: &Spanned<Expr>) -> Option<i128> {
        self.eval_const_i128_depth(expr, 0)
    }

    fn eval_const_i128_depth(&self, expr: &Spanned<Expr>, depth: usize) -> Option<i128> {
        if depth > 16 {
            return None;
        }
        match &expr.node {
            Expr::Int(n) => Some(*n),
            Expr::Bits { raw, .. } => {
                let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
                if let Some(hex) = cleaned
                    .strip_prefix("0x")
                    .or_else(|| cleaned.strip_prefix("0X"))
                {
                    i128::from_str_radix(hex, 16).ok()
                } else if let Some(bin) = cleaned
                    .strip_prefix("0b")
                    .or_else(|| cleaned.strip_prefix("0B"))
                {
                    i128::from_str_radix(bin, 2).ok()
                } else {
                    cleaned.parse::<i128>().ok()
                }
            }
            Expr::Unary { op: UnaryOp::Neg, expr: e } => {
                self.eval_const_i128_depth(e, depth + 1).map(|v| -v)
            }
            Expr::Binary { op, lhs, rhs } => {
                let a = self.eval_const_i128_depth(lhs, depth + 1)?;
                let b = self.eval_const_i128_depth(rhs, depth + 1)?;
                match op {
                    BinOp::Add => a.checked_add(b),
                    BinOp::Sub => a.checked_sub(b),
                    BinOp::Mul => a.checked_mul(b),
                    BinOp::Div if b != 0 => Some(a.div_euclid(b)),
                    BinOp::Mod if b != 0 => Some(a.rem_euclid(b)),
                    BinOp::Pow if (0..=63).contains(&b) => a.checked_pow(b as u32),
                    BinOp::Xor => Some(a ^ b),
                    _ => None,
                }
            }
            Expr::Ident(n) => self
                .ctx
                .consts
                .get(n)
                .and_then(|e| self.eval_const_i128_depth(e, depth + 1)),
            _ => None,
        }
    }

    fn eval_const_bigint(&self, expr: &Spanned<Expr>) -> Option<BigInt> {
        self.eval_const_i128(expr).map(BigInt::from)
    }

    // ------------------------------------------------------------------
    // Dependency analysis
    // ------------------------------------------------------------------
    fn expr_uses_vars(&self, expr: &Expr, vars: &BTreeSet<String>) -> bool {
        match expr {
            Expr::Ident(n) => vars.contains(n),
            Expr::Unary { expr: e, .. } => self.expr_uses_vars(&e.node, vars),
            Expr::Binary { lhs, rhs, .. } => {
                self.expr_uses_vars(&lhs.node, vars) || self.expr_uses_vars(&rhs.node, vars)
            }
            Expr::Call { callee, args, .. } => {
                self.expr_uses_vars(&callee.node, vars)
                    || args.iter().any(|a| self.expr_uses_vars(&a.value.node, vars))
            }
            Expr::Field { base, .. } => self.expr_uses_vars(&base.node, vars),
            Expr::Index { base, index } => {
                self.expr_uses_vars(&base.node, vars) || self.expr_uses_vars(&index.node, vars)
            }
            Expr::Slice { base, start, end } => {
                self.expr_uses_vars(&base.node, vars)
                    || start
                        .as_ref()
                        .is_some_and(|s| self.expr_uses_vars(&s.node, vars))
                    || end
                        .as_ref()
                        .is_some_and(|e| self.expr_uses_vars(&e.node, vars))
            }
            Expr::Range { start, end, .. } => {
                self.expr_uses_vars(&start.node, vars) || self.expr_uses_vars(&end.node, vars)
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                xs.iter().any(|x| self.expr_uses_vars(&x.node, vars))
            }
            Expr::Map(pairs) => pairs.iter().any(|(k, v)| {
                self.expr_uses_vars(&k.node, vars) || self.expr_uses_vars(&v.node, vars)
            }),
            Expr::ListComp { elem, iter, filter, var, .. } => {
                let mut vs = vars.clone();
                collect_pattern_names(var, &mut vs);
                self.expr_uses_vars(&elem.node, &vs)
                    || self.expr_uses_vars(&iter.node, vars)
                    || filter
                        .as_ref()
                        .is_some_and(|f| self.expr_uses_vars(&f.node, &vs))
            }
            Expr::SetComp { elem, iter, filter, var, .. } => {
                let mut vs = vars.clone();
                collect_pattern_names(var, &mut vs);
                self.expr_uses_vars(&elem.node, &vs)
                    || self.expr_uses_vars(&iter.node, vars)
                    || filter
                        .as_ref()
                        .is_some_and(|f| self.expr_uses_vars(&f.node, &vs))
            }
            Expr::Lambda { .. } => false,
            Expr::Card(e) => self.expr_uses_vars(&e.node, vars),
            Expr::IfExpr { cond, then_expr, else_expr } => {
                self.expr_uses_vars(&cond.node, vars)
                    || self.expr_uses_vars(&then_expr.node, vars)
                    || self.expr_uses_vars(&else_expr.node, vars)
            }
            _ => false,
        }
    }

    fn stmt_affects_data(&self, stmt: &Stmt, data_vars: &BTreeSet<String>) -> bool {
        match stmt {
            Stmt::Assign { pattern, value, .. } => {
                let mut targets = BTreeSet::new();
                collect_pattern_names(pattern, &mut targets);
                targets.iter().any(|t| data_vars.contains(t))
                    || self.expr_uses_vars(&value.node, data_vars)
            }
            Stmt::For { iter, body, .. } => {
                if self.expr_uses_vars(&iter.node, data_vars) {
                    return true;
                }
                body.iter()
                    .any(|s| self.stmt_affects_data(&s.node, data_vars))
            }
            Stmt::If { cond, then_branch, else_branch } => {
                if self.expr_uses_vars(&cond.node, data_vars) {
                    return true;
                }
                then_branch
                    .iter()
                    .any(|s| self.stmt_affects_data(&s.node, data_vars))
                    || else_branch.as_ref().is_some_and(|eb| {
                        eb.iter()
                            .any(|s| self.stmt_affects_data(&s.node, data_vars))
                    })
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) => self.expr_uses_vars(&e.node, data_vars),
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
                self.expr_uses_vars(&cond.node, data_vars)
            }
            _ => false,
        }
    }

    fn add_data_assigned_vars(
        &self,
        stmt: &Stmt,
        data_vars: &BTreeSet<String>,
        out: &mut BTreeSet<String>,
    ) {
        match stmt {
            Stmt::Assign { pattern, value, .. } => {
                if self.expr_uses_vars(&value.node, data_vars) {
                    collect_pattern_names(pattern, out);
                }
            }
            Stmt::For { body, .. } => {
                for s in body {
                    if self.stmt_affects_data(&s.node, data_vars) {
                        self.add_data_assigned_vars(&s.node, data_vars, out);
                    }
                }
            }
            _ => {}
        }
    }

    fn expr_data_refs(&self, expr: &Expr, data_vars: &BTreeSet<String>) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        collect_ident_refs(expr, &mut out);
        out.retain(|v| data_vars.contains(v));
        out
    }

    fn is_target_leaf(&self, expr: &Spanned<Expr>, target: &Target) -> bool {
        match target {
            Target::Var(v) => matches!(&expr.node, Expr::Ident(n) if n == v),
            Target::Index { base, index } => match &expr.node {
                Expr::Index { base: b, index: i } => {
                    matches!(&b.node, Expr::Ident(n) if n == base)
                        && matches!(&i.node, Expr::Ident(n) if n == index)
                }
                _ => false,
            },
        }
    }

    fn target_depends(&self, expr: &Spanned<Expr>, target: &Target) -> bool {
        if self.is_target_leaf(expr, target) {
            return true;
        }
        match &expr.node {
            Expr::Ident(n) => n == target.var(),
            Expr::Unary { expr: e, .. } => self.target_depends(e, target),
            Expr::Binary { lhs, rhs, .. } => {
                self.target_depends(lhs, target) || self.target_depends(rhs, target)
            }
            Expr::Call { callee, args, .. } => {
                self.target_depends(callee, target)
                    || args.iter().any(|a| self.target_depends(&a.value, target))
            }
            Expr::Field { base, .. } => self.target_depends(base, target),
            Expr::Index { base, index } => {
                self.target_depends(base, target) || self.target_depends(index, target)
            }
            Expr::Slice { base, start, end } => {
                self.target_depends(base, target)
                    || start
                        .as_ref()
                        .is_some_and(|s| self.target_depends(s, target))
                    || end.as_ref().is_some_and(|e| self.target_depends(e, target))
            }
            Expr::Card(e) => self.target_depends(e, target),
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                xs.iter().any(|x| self.target_depends(x, target))
            }
            Expr::IfExpr { cond, then_expr, else_expr } => {
                self.target_depends(cond, target)
                    || self.target_depends(then_expr, target)
                    || self.target_depends(else_expr, target)
            }
            Expr::ListComp { elem, iter, filter, .. } => {
                self.target_depends(elem, target)
                    || self.target_depends(iter, target)
                    || filter.as_ref().is_some_and(|f| self.target_depends(f, target))
            }
            Expr::SetComp { elem, iter, filter, .. } => {
                self.target_depends(elem, target)
                    || self.target_depends(iter, target)
                    || filter.as_ref().is_some_and(|f| self.target_depends(f, target))
            }
            _ => false,
        }
    }

    fn target_is_list(&self, target: &Target) -> bool {
        match target {
            Target::Var(v) => matches!(
                self.var_shapes.get(v),
                Some(Shape::List(_, _) | Shape::Bytes(_))
            ),
            Target::Index { base, .. } => match self.var_shapes.get(base) {
                Some(Shape::List(inner, _)) => matches!(
                    inner.as_ref(),
                    Shape::List(_, _) | Shape::Bytes(_)
                ),
                _ => false,
            },
        }
    }

    fn target_modulus(&self, target: &Target) -> Option<u64> {
        match self.target_type(target) {
            TyKind::Ring(n) => n.to_u64(),
            TyKind::Word(w) if w < 64 => Some(1u64 << w),
            TyKind::Byte => Some(256),
            TyKind::Bits(w) if w == 8 => Some(256),
            TyKind::Bits(w) if w < 64 => Some(1u64 << w),
            _ => None,
        }
    }

    fn target_bit_width(&self, target: &Target) -> Option<u32> {
        match self.target_type(target) {
            TyKind::Byte => Some(8),
            TyKind::Bits(w) | TyKind::Word(w) if w > 0 => Some(w),
            _ => None,
        }
    }

    fn trace_unsupported(&mut self, reason: impl Into<String>) {
        self.trace.push(TraceRule::Unsupported(reason.into()));
    }

    // ------------------------------------------------------------------
    // Expression inversion
    // ------------------------------------------------------------------
    fn invert_transform(
        &mut self,
        expr: &Spanned<Expr>,
        target: &Target,
        value_expr: Spanned<Expr>,
        span: Span,
    ) -> Result<Spanned<Expr>, NotInvertible> {
        if self.is_target_leaf(expr, target) {
            return Ok(value_expr);
        }
        if !self.target_depends(expr, target) {
            return Err(NotInvertible::new(
                format!(
                    "expression does not depend on data variable `{}`",
                    target.var()
                ),
                span,
            ));
        }
        match &expr.node {
            Expr::Binary { op, lhs, rhs } => {
                let ld = self.target_depends(lhs, target);
                let rd = self.target_depends(rhs, target);
                if ld && rd {
                    return Err(NotInvertible::new(
                        "non-linear data dependency (both operands depend on the data path)",
                        span,
                    ));
                }
                if !ld && !rd {
                    return Err(NotInvertible::new("no data dependency", span));
                }
                let (inner, other) = if ld {
                    (lhs.as_ref(), rhs.as_ref())
                } else {
                    (rhs.as_ref(), lhs.as_ref())
                };
                let mut rule: Option<TraceRule> = None;
                let next_val = match op {
                    BinOp::Xor => {
                        if self.target_is_list(target) {
                            rule = Some(TraceRule::XorList { other: other.clone() });
                        } else {
                            rule = Some(TraceRule::XorScalar { other: other.clone() });
                        }
                        sp(Expr::Binary {
                            op: BinOp::Xor,
                            lhs: Box::new(value_expr.clone()),
                            rhs: Box::new(other.clone()),
                        })
                    }
                    BinOp::Add => {
                        self.require_ring_arith(target, "+", span)?;
                        if let Some(q) = self.target_modulus(target) {
                            rule = Some(TraceRule::AddMod {
                                q,
                                other: other.clone(),
                                lhs_data: ld,
                            });
                        } else {
                            self.trace_unsupported("add without typed modular ring");
                        }
                        sp(Expr::Binary {
                            op: BinOp::Sub,
                            lhs: Box::new(value_expr.clone()),
                            rhs: Box::new(other.clone()),
                        })
                    }
                    BinOp::Sub => {
                        self.require_ring_arith(target, "-", span)?;
                        if let Some(q) = self.target_modulus(target) {
                            rule = Some(TraceRule::SubMod {
                                q,
                                other: other.clone(),
                                lhs_data: ld,
                            });
                        } else {
                            self.trace_unsupported("sub without typed modular ring");
                        }
                        if ld {
                            sp(Expr::Binary {
                                op: BinOp::Add,
                                lhs: Box::new(value_expr.clone()),
                                rhs: Box::new(other.clone()),
                            })
                        } else {
                            sp(Expr::Binary {
                                op: BinOp::Sub,
                                lhs: Box::new(other.clone()),
                                rhs: Box::new(value_expr.clone()),
                            })
                        }
                    }
                    BinOp::Mul => {
                        self.trace_unsupported("multiplication inverse rule not in derived kernel lemma set");
                        if self.is_matrix_expr(other) {
                            sp(Expr::Binary {
                                op: BinOp::Mul,
                                lhs: Box::new(sp(Expr::Unary {
                                    op: UnaryOp::Inv,
                                    expr: Box::new(other.clone()),
                                })),
                                rhs: Box::new(value_expr.clone()),
                            })
                        } else {
                            let inv_mult = self.invert_multiplier(other, target, span)?;
                            sp(Expr::Binary {
                                op: BinOp::Mul,
                                lhs: Box::new(value_expr.clone()),
                                rhs: Box::new(inv_mult),
                            })
                        }
                    }
                    BinOp::Mod => {
                        if !ld {
                            return Err(NotInvertible::new(
                                "modulus depends on the data path; cannot invert",
                                span,
                            ));
                        }
                        let ty = self.expr_ty(lhs);
                        match ty {
                            TyKind::Int | TyKind::Unknown => {
                                return Err(NotInvertible::new(
                                    "`%` on plain Int is not invertible (it is only a bijection on a typed ring)",
                                    span,
                                )
                                .with_hint("annotate the parameter as Z(n) (e.g. `Z_26`) instead of plain `Int`"));
                            }
                            TyKind::Ring(_)
                            | TyKind::Word(_)
                            | TyKind::Byte
                            | TyKind::GF { .. } => value_expr.clone(),
                            _ => {
                                return Err(NotInvertible::new(
                                    "modulo on an untyped/unsupported value is not invertible",
                                    span,
                                ));
                            }
                        }
                    }
                    BinOp::RotL | BinOp::RotR => {
                        if self.target_is_list(target) {
                            rule = Some(TraceRule::RotList {
                                left: matches!(op, BinOp::RotL),
                                amount: other.clone(),
                            });
                        } else if let Some(width) = self.target_bit_width(target) {
                            rule = Some(TraceRule::RotBits {
                                width,
                                left: matches!(op, BinOp::RotL),
                                amount: other.clone(),
                            });
                        } else {
                            self.trace_unsupported("rotate without known width/list shape");
                        }
                        sp(Expr::Binary {
                            op: if matches!(op, BinOp::RotL) { BinOp::RotR } else { BinOp::RotL },
                            lhs: Box::new(value_expr.clone()),
                            rhs: Box::new(other.clone()),
                        })
                    }
                    BinOp::Pow => {
                        if !ld {
                            return Err(NotInvertible::new(
                                "exponentiation base does not depend on data path",
                                span,
                            ));
                        }
                        self.trace_unsupported("power-map inverse rule not in derived kernel lemma set");
                        let inv_exp = self.invert_power_exponent(other, target, span)?;
                        sp(Expr::Binary {
                            op: BinOp::Pow,
                            lhs: Box::new(value_expr.clone()),
                            rhs: Box::new(sp(Expr::Int(inv_exp))),
                        })
                    }
                    BinOp::Concat => {
                        self.trace_unsupported("concatenation inverse rule not in derived kernel lemma set");
                        self.invert_concat_slice(other, ld, target, &value_expr, span)?
                    }
                    BinOp::Shl | BinOp::Shr => {
                        return Err(NotInvertible::new(
                            "bit shifts are truncating and not bijective (use a rotation `<<<`/`>>>`)",
                            span,
                        ));
                    }
                    _ => {
                        return Err(NotInvertible::new(
                            format!("operator `{op:?}` is outside the Tier C reversible subset"),
                            span,
                        ));
                    }
                };
                if let Some(r) = rule {
                    self.trace.push(r);
                }
                self.invert_transform(inner, target, next_val, span)
            }
            Expr::Unary { op, expr: inner } => match op {
                UnaryOp::Neg => {
                    self.trace_unsupported("unary negate inverse rule not in derived kernel lemma set");
                    let next = sp(Expr::Unary {
                        op: UnaryOp::Neg,
                        expr: Box::new(value_expr.clone()),
                    });
                    self.invert_transform(inner, target, next, span)
                }
                UnaryOp::BitNot => {
                    self.trace_unsupported("bitnot inverse rule not in derived kernel lemma set");
                    let next = sp(Expr::Unary {
                        op: UnaryOp::BitNot,
                        expr: Box::new(value_expr.clone()),
                    });
                    self.invert_transform(inner, target, next, span)
                }
                _ => Err(NotInvertible::new(
                    "unsupported unary operation in data path",
                    span,
                )),
            },
            Expr::Call { callee, args, .. } => {
                self.invert_call(callee, args, target, value_expr, span)
            }
            Expr::ListComp { elem, var, iter, filter } => self.invert_comprehension(
                elem,
                var,
                iter,
                filter.as_deref(),
                target,
                value_expr,
                span,
            ),
            Expr::SetComp { .. } => {
                self.trace_unsupported("set comprehension");
                Err(NotInvertible::new(
                    "set comprehensions are not invertible (set semantics deduplicate/drop order)",
                    span,
                ))
            }
            Expr::IfExpr { .. } => {
                self.trace_unsupported("data-dependent conditional");
                Err(NotInvertible::new(
                    "data-dependent conditional expressions are not invertible",
                    span,
                ))
            }
            Expr::Field { .. } => {
                self.trace_unsupported("field projection");
                Err(NotInvertible::new(
                    "field projection in data path is not invertible",
                    span,
                ))
            }
            Expr::Index { .. } => {
                self.trace_unsupported("bare index in data path");
                Err(NotInvertible::new(
                    "indexing in data path is not invertible without a known index-permutation comprehension",
                    span,
                ))
            }
            Expr::Slice { .. } => {
                self.trace_unsupported("slice in data path");
                Err(NotInvertible::new(
                    "truncating slice in data path is not invertible",
                    span,
                ))
            }
            Expr::Ident(_) => Ok(value_expr),
            _ => {
                self.trace_unsupported("unknown expression construct");
                Err(NotInvertible::new(
                    "expression construct is outside the Tier C reversible subset",
                    span,
                ))
            }
        }
    }

    fn require_ring_arith(
        &self,
        target: &Target,
        op: &str,
        span: Span,
    ) -> Result<(), NotInvertible> {
        let ty = self.target_type(target);
        match ty {
            // Plain Int addition/subtraction is bijective over arbitrary-precision
            // integers; typed rings/words/fields are required only when modulo
            // reduction is involved (rejected with a hint in the `%` rule).
            TyKind::Ring(_)
            | TyKind::GF { .. }
            | TyKind::Word(_)
            | TyKind::Byte
            | TyKind::Int
            | TyKind::Unknown => Ok(()),
            _ => Err(NotInvertible::new(
                format!("`{op}` inverse requires a ring/word/field/integer operand"),
                span,
            )),
        }
    }

    fn is_matrix_expr(&self, expr: &Spanned<Expr>) -> bool {
        match &expr.node {
            Expr::Ident(n) => {
                if matches!(self.var_types.get(n), Some(TyKind::Matrix)) {
                    return true;
                }
                self.expr_is_matrix_const(n, 0)
            }
            Expr::Call { callee, .. } => callee_ident(callee).as_deref() == Some("Matrix"),
            _ => false,
        }
    }

    fn expr_is_matrix_const(&self, name: &str, depth: usize) -> bool {
        if depth > 8 {
            return false;
        }
        let Some(e) = self.ctx.consts.get(name) else {
            return false;
        };
        match &e.node {
            Expr::Call { callee, .. } => callee_ident(callee).as_deref() == Some("Matrix"),
            Expr::Ident(n) => self.expr_is_matrix_const(n, depth + 1),
            _ => false,
        }
    }

    fn invert_multiplier(
        &mut self,
        other: &Spanned<Expr>,
        target: &Target,
        span: Span,
    ) -> Result<Spanned<Expr>, NotInvertible> {
        let tty = self.target_type(target);
        let oty = self.expr_ty(other);
        let modulus = tty.ring_modulus().or_else(|| oty.ring_modulus());
        if let Some(c) = self.eval_const_bigint(other) {
            let gf_info = match &tty {
                TyKind::GF { deg, poly } => Some((*deg, *poly)),
                _ => match &oty {
                    TyKind::GF { deg, poly } => Some((*deg, *poly)),
                    _ => None,
                },
            };
            if let Some((deg, poly)) = gf_info {
                let mask: u128 = if deg >= 64 {
                    u64::MAX as u128
                } else {
                    (1u128 << deg) - 1
                };
                let a = c.mod_floor(&BigInt::from(mask + 1)).to_u64().unwrap_or(0) as u128;
                if a == 0 {
                    return Err(NotInvertible::new(
                        "field multiplier is not a unit (zero is not invertible)",
                        span,
                    ));
                }
                let inv = gf_inv_const(a, deg, poly);
                if inv == 0 {
                    return Err(NotInvertible::new(
                        "field multiplier has no inverse",
                        span,
                    ));
                }
                return Ok(sp(Expr::Int(inv as i128)));
            }
            if let Some(m) = modulus {
                if m <= BigInt::zero() {
                    return Err(NotInvertible::new(
                        "invalid ring modulus for multiplication",
                        span,
                    ));
                }
                let cm = c.mod_floor(&m);
                let g = cm.gcd(&m);
                if !g.is_one() {
                    return Err(NotInvertible::new(
                        format!(
                            "multiplier {c} is not a unit modulo {m} (gcd = {g}); multiplication is not a bijection"
                        ),
                        span,
                    ));
                }
                let inv = mod_inv_big(&cm, &m);
                return Ok(sp(Expr::Int(inv.to_i128().unwrap_or(0))));
            }
            return Err(NotInvertible::new(
                "multiplication on plain Int/unknown type is not guaranteed invertible; use a typed Z(n)/Word(w)/field",
                span,
            ));
        }
        match tty {
            TyKind::Ring(_) | TyKind::GF { .. } | TyKind::Word(_) | TyKind::Byte => {
                Ok(sp(Expr::Unary {
                    op: UnaryOp::Inv,
                    expr: Box::new(other.clone()),
                }))
            }
            _ => Err(NotInvertible::new(
                "multiplication by a context value requires a typed ring/word/field operand",
                span,
            )),
        }
    }

    fn invert_power_exponent(
        &mut self,
        other: &Spanned<Expr>,
        target: &Target,
        span: Span,
    ) -> Result<i128, NotInvertible> {
        let e = self.eval_const_i128(other).ok_or_else(|| {
            NotInvertible::new(
                "power-map inversion requires a constant exponent `e` (e.g. `x^7`)",
                span,
            )
        })?;
        if e <= 0 {
            return Err(NotInvertible::new(
                "power-map inversion requires a positive exponent",
                span,
            ));
        }
        let tty = self.target_type(target);
        let order: BigInt = match tty {
            TyKind::GF { deg, .. } => (BigInt::one() << deg as usize) - BigInt::one(),
            TyKind::Ring(n) => euler_phi(&n).ok_or_else(|| {
                NotInvertible::new(
                    format!("cannot determine multiplicative group order for modulus {n}"),
                    span,
                )
            })?,
            TyKind::Word(w) => {
                let n = BigInt::one() << (w as usize);
                euler_phi(&n).unwrap_or_else(|| BigInt::one() << (w.saturating_sub(1) as usize))
            }
            TyKind::Byte => euler_phi(&BigInt::from(256u32)).unwrap_or_else(|| BigInt::from(128u32)),
            _ => {
                return Err(NotInvertible::new(
                    "power-map inversion requires a field or ring with a known group order",
                    span,
                ));
            }
        };
        let eb = BigInt::from(e).mod_floor(&order);
        let g = eb.gcd(&order);
        if !g.is_one() {
            return Err(NotInvertible::new(
                format!(
                    "exponent {e} is not coprime to group order {order}; power map is not bijective"
                ),
                span,
            ));
        }
        let d = mod_inv_big(&eb, &order);
        d.to_i128()
            .ok_or_else(|| NotInvertible::new("inverse exponent out of range", span))
    }

    fn invert_concat_slice(
        &mut self,
        other: &Spanned<Expr>,
        target_is_lhs: bool,
        target: &Target,
        value_expr: &Spanned<Expr>,
        span: Span,
    ) -> Result<Spanned<Expr>, NotInvertible> {
        let ty = self.target_type(target);
        let other_ty = self.expr_ty(other);
        let bits = |t: &TyKind| -> Option<u32> {
            match t {
                TyKind::Bits(w) | TyKind::Word(w) => Some(*w),
                TyKind::Byte => Some(8),
                _ => None,
            }
        };
        if let (Some(w), Some(wo)) = (bits(&ty), bits(&other_ty)) {
            let start = if target_is_lhs { 0 } else { wo };
            return Ok(sp(Expr::Call {
                callee: Box::new(sp(Expr::Ident("__bit_slice".to_string()))),
                using: Vec::new(),
                args: vec![
                    CallArg {
                        name: None,
                        value: value_expr.clone(),
                    },
                    CallArg {
                        name: None,
                        value: sp(Expr::Int(start as i128)),
                    },
                    CallArg {
                        name: None,
                        value: sp(Expr::Int(w as i128)),
                    },
                ],
            }));
        }
        let bytes_len = |t: &TyKind| -> Option<usize> {
            match t {
                TyKind::Array(inner, Some(len)) if matches!(**inner, TyKind::Byte) => Some(*len),
                _ => None,
            }
        };
        if let (Some(w), Some(wo)) = (bytes_len(&ty), bytes_len(&other_ty)) {
            let start = if target_is_lhs { 0 } else { wo };
            return Ok(sp(Expr::Slice {
                base: Box::new(value_expr.clone()),
                start: Some(Box::new(sp(Expr::Int(start as i128)))),
                end: Some(Box::new(sp(Expr::Int((start + w) as i128)))),
            }));
        }
        Err(NotInvertible::new(
            "concatenation inverse requires statically known bit/byte widths of both operands",
            span,
        ))
    }

    fn trace_callable_rule(&self, expr: &Spanned<Expr>) -> TraceRule {
        match &expr.node {
            Expr::Ident(name) if self.ctx.sboxes.contains(name) => {
                if let Some(tbl) = self.ctx.sbox_tables.get(name) {
                    TraceRule::Sbox { table: tbl.clone() }
                } else {
                    TraceRule::Unsupported(format!("sbox `{name}` has no table for kernel inverse"))
                }
            }
            _ => TraceRule::Unsupported("callable map inverse not supported by derived kernel".to_string()),
        }
    }

    fn invert_call(
        &mut self,
        callee: &Spanned<Expr>,
        args: &[CallArg],
        target: &Target,
        value_expr: Spanned<Expr>,
        span: Span,
    ) -> Result<Spanned<Expr>, NotInvertible> {
        if let Expr::Field { base, field } = &callee.node {
            if matches!(field.as_str(), "map" | "map2d" | "map_deep") {
                if args.len() != 1 || args[0].name.is_some() {
                    return Err(NotInvertible::new(
                        format!("malformed `.{field}` call in data path"),
                        span,
                    ));
                }
                if !self.target_depends(base, target) {
                    return Err(NotInvertible::new(
                        format!("`.{field}` receiver does not depend on the data path"),
                        span,
                    ));
                }
                let f_inv = self.invert_callable_expr(&args[0].value, span)?;
                let inner_rule = self.trace_callable_rule(&args[0].value);
                self.trace.push(TraceRule::MapList { inner: vec![inner_rule] });
                let new_map = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Field {
                        base: Box::new(value_expr.clone()),
                        field: field.clone(),
                    })),
                    using: Vec::new(),
                    args: vec![CallArg {
                        name: None,
                        value: f_inv,
                    }],
                });
                return self.invert_transform(base, target, new_map, span);
            }
            return Err(NotInvertible::new(
                format!("method call `.{field}` has no known Tier C inverse"),
                span,
            ));
        }

        let Some(name) = callee_ident(callee) else {
            return Err(NotInvertible::new(
                "indirect function call in data path has no known inverse",
                span,
            ));
        };

        match name.as_str() {
            "xor" => {
                if args.len() != 2 {
                    return Err(NotInvertible::new("xor(a, b) expects 2 arguments", span));
                }
                let ad = self.target_depends(&args[0].value, target);
                let bd = self.target_depends(&args[1].value, target);
                if ad == bd {
                    return Err(NotInvertible::new(
                        "xor requires exactly one data-dependent operand",
                        span,
                    ));
                }
                let (dep_idx, other_idx) = if ad { (0, 1) } else { (1, 0) };
                if self.target_is_list(target) {
                    self.trace.push(TraceRule::XorList {
                        other: args[other_idx].value.clone(),
                    });
                } else {
                    self.trace.push(TraceRule::XorScalar {
                        other: args[other_idx].value.clone(),
                    });
                }
                let next_val = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Ident("xor".to_string()))),
                    using: Vec::new(),
                    args: vec![
                        CallArg {
                            name: None,
                            value: value_expr.clone(),
                        },
                        CallArg {
                            name: None,
                            value: args[other_idx].value.clone(),
                        },
                    ],
                });
                return self.invert_transform(&args[dep_idx].value, target, next_val, span);
            }
            "rotl" | "rotr" => {
                if args.len() != 2 {
                    return Err(NotInvertible::new(
                        format!("{name}(xs, k) expects 2 arguments"),
                        span,
                    ));
                }
                if !self.target_depends(&args[0].value, target) {
                    return Err(NotInvertible::new(
                        "rotation argument does not depend on data path",
                        span,
                    ));
                }
                if self.target_depends(&args[1].value, target) {
                    return Err(NotInvertible::new(
                        "rotation amount depends on the data path; not invertible",
                        span,
                    ));
                }
                let opposite = if name == "rotl" { "rotr" } else { "rotl" };
                if self.target_is_list(target) {
                    self.trace.push(TraceRule::RotList {
                        left: name == "rotl",
                        amount: args[1].value.clone(),
                    });
                } else if let Some(width) = self.target_bit_width(target) {
                    self.trace.push(TraceRule::RotBits {
                        width,
                        left: name == "rotl",
                        amount: args[1].value.clone(),
                    });
                } else {
                    self.trace_unsupported("rotate call without known list shape/width");
                }
                let next_val = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Ident(opposite.to_string()))),
                    using: Vec::new(),
                    args: vec![
                        CallArg {
                            name: None,
                            value: value_expr.clone(),
                        },
                        CallArg {
                            name: None,
                            value: args[1].value.clone(),
                        },
                    ],
                });
                return self.invert_transform(&args[0].value, target, next_val, span);
            }
            "chunks" => {
                if args.len() != 2 || args[0].name.is_some() || args[1].name.is_some() {
                    return Err(NotInvertible::new(
                        "chunks(xs, n) expects 2 arguments",
                        span,
                    ));
                }
                if !self.target_depends(&args[0].value, target) {
                    return Err(NotInvertible::new(
                        "chunks input does not depend on data path",
                        span,
                    ));
                }
                if self.target_depends(&args[1].value, target) {
                    return Err(NotInvertible::new(
                        "chunks width depends on data path; not invertible",
                        span,
                    ));
                }
                self.trace_unsupported("chunks inverse rule not in derived kernel lemma set");
                let next_val = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Ident("flatten".to_string()))),
                    using: Vec::new(),
                    args: vec![CallArg {
                        name: None,
                        value: value_expr.clone(),
                    }],
                });
                return self.invert_transform(&args[0].value, target, next_val, span);
            }
            "flatten" => {
                if args.len() != 1 || args[0].name.is_some() {
                    return Err(NotInvertible::new(
                        "flatten(xs) expects 1 argument",
                        span,
                    ));
                }
                if !self.target_depends(&args[0].value, target) {
                    return Err(NotInvertible::new(
                        "flatten input does not depend on data path",
                        span,
                    ));
                }
                let shape = self.infer_shape_expr(&args[0].value.node);
                let inner_len = match &shape {
                    Shape::List(inner, _) => inner.inner_len(),
                    Shape::Bytes(Some(_)) => shape.inner_len(),
                    _ => None,
                };
                let Some(w) = inner_len else {
                    return Err(NotInvertible::new(
                        "flatten inverse requires statically known inner chunk width (e.g. a previous `chunks(xs, n)` or declared 2D array type)",
                        span,
                    ));
                };
                self.trace_unsupported("flatten inverse rule not in derived kernel lemma set");
                let next_val = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Ident("chunks".to_string()))),
                    using: Vec::new(),
                    args: vec![
                        CallArg {
                            name: None,
                            value: value_expr.clone(),
                        },
                        CallArg {
                            name: None,
                            value: sp(Expr::Int(w as i128)),
                        },
                    ],
                });
                return self.invert_transform(&args[0].value, target, next_val, span);
            }
            "map" | "map2d" | "map_deep" => {
                if args.len() != 2 {
                    return Err(NotInvertible::new(
                        format!("{name}(xs, f) expects 2 arguments"),
                        span,
                    ));
                }
                let ad = self.target_depends(&args[0].value, target);
                let bd = self.target_depends(&args[1].value, target);
                if ad == bd || !ad {
                    return Err(NotInvertible::new(
                        format!("`{name}` requires exactly one data-dependent sequence argument"),
                        span,
                    ));
                }
                let f_inv = self.invert_callable_expr(&args[1].value, span)?;
                self.trace_unsupported("functional map inverse rule not in derived kernel lemma set");
                let next_val = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Ident(name.clone()))),
                    using: Vec::new(),
                    args: vec![
                        CallArg {
                            name: None,
                            value: value_expr.clone(),
                        },
                        CallArg {
                            name: None,
                            value: f_inv,
                        },
                    ],
                });
                return self.invert_transform(&args[0].value, target, next_val, span);
            }
            "reshape" => {
                if args.len() < 2 {
                    return Err(NotInvertible::new(
                        "reshape expects at least 2 arguments",
                        span,
                    ));
                }
                let orig_shape = self.infer_shape_expr(&args[0].value.node);
                let Some(dims) = shape_dims(&orig_shape) else {
                    return Err(NotInvertible::new(
                        "reshape inverse requires a statically known input shape",
                        span,
                    ));
                };
                let mut new_args = vec![CallArg {
                    name: None,
                    value: value_expr.clone(),
                }];
                for d in dims {
                    new_args.push(CallArg {
                        name: None,
                        value: sp(Expr::Int(d as i128)),
                    });
                }
                self.trace_unsupported("reshape inverse rule not in derived kernel lemma set");
                let next_val = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Ident("reshape".to_string()))),
                    using: Vec::new(),
                    args: new_args,
                });
                return self.invert_transform(&args[0].value, target, next_val, span);
            }
            "reverse" | "reversed" => {
                if args.len() != 1 {
                    return Err(NotInvertible::new(
                        format!("{name} expects 1 argument"),
                        span,
                    ));
                }
                if !self.target_depends(&args[0].value, target) {
                    return Err(NotInvertible::new(
                        "reversal argument does not depend on data path",
                        span,
                    ));
                }
                self.trace.push(TraceRule::ReverseList);
                let next_val = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Ident(name.clone()))),
                    using: Vec::new(),
                    args: vec![CallArg {
                        name: None,
                        value: value_expr.clone(),
                    }],
                });
                return self.invert_transform(&args[0].value, target, next_val, span);
            }
            "SHA256" | "SHA3_256" | "HMAC_SHA256" | "BLAKE3" | "SHA256_trace"
            | "Poseidon2" | "RandomOracle" | "merkle_root" => {
                return Err(NotInvertible::new(
                    format!("hash/non-injective builtin `{name}` is not invertible"),
                    span,
                ));
            }
            "filter" | "sort" | "from_bits" | "to_bits" | "to_bytes_be" | "to_bytes_le"
            | "from_bytes_be" | "from_bytes_le" | "pad_pkcs7" | "pad_10star" => {
                return Err(NotInvertible::new(
                    format!("builtin `{name}` is not invertible in the Tier C subset"),
                    span,
                ));
            }
            _ => {}
        }

        if self.ctx.sboxes.contains(&name) {
            if args.len() != 1 || args[0].name.is_some() {
                return Err(NotInvertible::new(
                    format!("sbox `{name}` expects exactly one argument"),
                    span,
                ));
            }
            if !self.target_depends(&args[0].value, target) {
                return Err(NotInvertible::new(
                    "sbox argument does not depend on data path",
                    span,
                ));
            }
            if let Some(tbl) = self.ctx.sbox_tables.get(&name) {
                self.trace.push(TraceRule::Sbox { table: tbl.clone() });
            } else {
                self.trace_unsupported(format!("sbox `{name}` table unavailable"));
            }
            let inv_callee = sp(Expr::Unary {
                op: UnaryOp::Inv,
                expr: Box::new(callee.clone()),
            });
            let next_val = sp(Expr::Call {
                callee: Box::new(inv_callee),
                using: Vec::new(),
                args: vec![CallArg {
                    name: None,
                    value: value_expr.clone(),
                }],
            });
            return self.invert_transform(&args[0].value, target, next_val, span);
        }

        let fn_decl = self
            .ctx
            .functions
            .get(&name)
            .cloned()
            .or_else(|| {
                self.ctx.functions.iter().find_map(|(k, v)| {
                    if k == &name || display_from_internal(k) == name {
                        Some(v.clone())
                    } else {
                        None
                    }
                })
            })
            .ok_or_else(|| {
                NotInvertible::new(
                    format!("call to `{name}` has no known or derivable inverse"),
                    span,
                )
            })?;
        let mut dep_indices = Vec::new();
        for (i, a) in args.iter().enumerate() {
            if self.target_depends(&a.value, target) {
                dep_indices.push(i);
            }
        }
        if dep_indices.len() != 1 {
            return Err(NotInvertible::new(
                format!("call to `{name}` must have exactly one data-dependent argument"),
                span,
            ));
        }
        let dep_idx = dep_indices[0];
        let Some(param) = fn_decl.params.get(dep_idx) else {
            return Err(NotInvertible::new(
                format!("call to `{name}` has too many arguments for inverse derivation"),
                span,
            ));
        };
        if !self.param_has_small_tab_domain(param) {
            self.ensure_fn_invertible(&fn_decl, &param.name, span)?;
        }
        self.trace_unsupported(format!("helper call `{name}` inverse rule not in derived kernel lemma set"));
        let inv_callee = sp(Expr::Unary {
            op: UnaryOp::Inv,
            expr: Box::new(callee.clone()),
        });
        let mut new_args = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            let v = if i == dep_idx {
                value_expr.clone()
            } else {
                a.value.clone()
            };
            new_args.push(CallArg {
                name: a.name.clone(),
                value: v,
            });
        }
        let next_val = sp(Expr::Call {
            callee: Box::new(inv_callee),
            using: Vec::new(),
            args: new_args,
        });
        self.invert_transform(&args[dep_idx].value, target, next_val, span)
    }

    fn invert_callable_expr(
        &mut self,
        expr: &Spanned<Expr>,
        span: Span,
    ) -> Result<Spanned<Expr>, NotInvertible> {
        match &expr.node {
            Expr::Unary {
                op: UnaryOp::Inv,
                expr: inner,
            } => Ok((**inner).clone()),
            Expr::Ident(name) => {
                if self.ctx.sboxes.contains(name) {
                    return Ok(sp(Expr::Unary {
                        op: UnaryOp::Inv,
                        expr: Box::new(expr.clone()),
                    }));
                }
                if let Some(fd) = self.ctx.functions.get(name).cloned() {
                    if fd.params.is_empty() {
                        return Err(NotInvertible::new(
                            format!("function `{name}` has no parameter to invert"),
                            span,
                        ));
                    }
                    let wrt = fd.params[0].name.clone();
                    if !self.param_has_small_tab_domain(&fd.params[0]) {
                        self.ensure_fn_invertible(&fd, &wrt, span)?;
                    }
                    return Ok(sp(Expr::Unary {
                        op: UnaryOp::Inv,
                        expr: Box::new(expr.clone()),
                    }));
                }
                Err(NotInvertible::new(
                    format!("callable `{name}` used in map/comprehension has no known inverse"),
                    span,
                ))
            }
            _ => Err(NotInvertible::new(
                "callable expression in map/comprehension has no known Tier C inverse",
                span,
            )),
        }
    }

    fn param_has_small_tab_domain(&self, p: &Param) -> bool {
        match self.resolve_ty(p.ty.as_ref(), 0) {
            TyKind::Byte => true,
            TyKind::Bits(w) => (1..=16).contains(&w),
            TyKind::Ring(n) => n > BigInt::zero() && n <= BigInt::from(65_536u32),
            _ => false,
        }
    }

    fn ensure_fn_invertible(
        &mut self,
        fd: &FnDecl,
        wrt: &str,
        span: Span,
    ) -> Result<(), NotInvertible> {
        if self.stack.contains(&fd.name) {
            return Err(NotInvertible::new(
                format!("recursive inversion dependency on `{}`", fd.name),
                span,
            ));
        }
        derive_inverse_inner(fd, wrt, self.ctx, self.stack)?;
        Ok(())
    }

    fn invert_comprehension(
        &mut self,
        elem: &Spanned<Expr>,
        var: &Pattern,
        iter: &Spanned<Expr>,
        filter: Option<&Spanned<Expr>>,
        target: &Target,
        value_expr: Spanned<Expr>,
        span: Span,
    ) -> Result<Spanned<Expr>, NotInvertible> {
        if filter.is_some() {
            return Err(NotInvertible::new(
                "filtered comprehensions are not invertible",
                span,
            ));
        }
        if let Target::Var(base_var) = target {
            if let Some((inv, perm_info)) = self.try_invert_index_permutation(
                elem,
                var,
                iter,
                base_var,
                &value_expr,
                span,
            )? {
                if let Some((perm, inv_arr)) = perm_info {
                    self.trace.push(TraceRule::Permute {
                        perm,
                        inv: inv_arr,
                    });
                } else {
                    self.trace_unsupported("nested index permutation rule not in derived kernel lemma set");
                }
                return Ok(inv);
            }
        }

        let Pattern::Ident(loop_var) = var else {
            return Err(NotInvertible::new(
                "comprehension loop pattern must be a simple identifier",
                span,
            ));
        };

        // Bind the loop variable's static type from the iterable element type.
        let elem_ty = self.expr_ty(iter);
        let loop_ty = match &elem_ty {
            TyKind::Array(inner, _) => (**inner).clone(),
            _ => TyKind::Int,
        };
        self.var_types.insert(loop_var.clone(), loop_ty.clone());
        let target_var = target.var();
        if iter_is_range(iter)
            && expr_has_index_leaf(elem, target_var, loop_var)
            && !expr_has_bare_var(elem, target_var)
        {
            let idx_target = Target::Index {
                base: target_var.to_string(),
                index: loop_var.clone(),
            };
            let mark = self.trace.len();
            let leaf_value = sp(Expr::Index {
                base: Box::new(value_expr.clone()),
                index: Box::new(sp(Expr::Ident(loop_var.clone()))),
            });
            let pre_elem = self.invert_transform(elem, &idx_target, leaf_value, span)?;
            let inner = self.trace.split_off(mark);
            self.trace.push(TraceRule::MapIndex {
                var: loop_var.clone(),
                inner,
            });
            return Ok(sp(Expr::ListComp {
                elem: Box::new(pre_elem),
                var: var.clone(),
                iter: Box::new(iter.clone()),
                filter: None,
            }));
        }

        if !self.expr_uses_vars(&elem.node, &set_of(target_var)) {
            let mark = self.trace.len();
            let pre_elem = self.invert_transform(
                elem,
                &Target::Var(loop_var.clone()),
                sp(Expr::Ident(loop_var.clone())),
                span,
            )?;
            let inner = self.trace.split_off(mark);
            self.trace.push(TraceRule::MapList { inner });
            let new_comp = sp(Expr::ListComp {
                elem: Box::new(pre_elem),
                var: var.clone(),
                iter: Box::new(value_expr.clone()),
                filter: None,
            });
            return self.invert_transform(iter, target, new_comp, span);
        }

        Err(NotInvertible::new(
            "comprehension is not a recognized elementwise map or index permutation",
            span,
        ))
    }

    fn try_invert_index_permutation(
        &mut self,
        elem: &Spanned<Expr>,
        var: &Pattern,
        iter: &Spanned<Expr>,
        base_var: &str,
        value_expr: &Spanned<Expr>,
        span: Span,
    ) -> Result<Option<(Spanned<Expr>, Option<(Vec<u64>, Vec<u64>)>)>, NotInvertible> {
        if let Pattern::Ident(i_var) = var {
            if let Some((start, end, inclusive)) = const_range(iter, self) {
                if start == 0 && !inclusive && end > 0 && end <= 4096 {
                    if let Expr::Index { base, index } = &elem.node {
                        if matches!(&base.node, Expr::Ident(b) if b == base_var) {
                            let n = end as usize;
                            let mut mapping: Vec<Option<usize>> = vec![None; n];
                            let mut perm_vec: Vec<u64> = vec![0; n];
                            let mut ok = true;
                            for i in 0..n {
                                let mut env = BTreeMap::new();
                                env.insert(i_var.clone(), i as i128);
                                let Some(j) = eval_coord_expr(index, &env) else {
                                    ok = false;
                                    break;
                                };
                                if j < 0 || j >= n as i128 || mapping[j as usize].is_some() {
                                    ok = false;
                                    break;
                                }
                                perm_vec[i] = j as u64;
                                mapping[j as usize] = Some(i);
                            }
                            if ok {
                                if let Some(inv_usize) =
                                    mapping.into_iter().collect::<Option<Vec<usize>>>()
                                {
                                    let inv_arr: Vec<u64> =
                                        inv_usize.iter().map(|&inv_i| inv_i as u64).collect();
                                    let mut out = Vec::with_capacity(n);
                                    for inv_i in inv_usize {
                                        out.push(sp(Expr::Index {
                                            base: Box::new(value_expr.clone()),
                                            index: Box::new(sp(Expr::Int(inv_i as i128))),
                                        }));
                                    }
                                    return Ok(Some((
                                        sp(Expr::List(out)),
                                        Some((perm_vec, inv_arr)),
                                    )));
                                }
                            }
                        }
                    }
                }
            }
        }
        let Expr::ListComp {
            elem: inner_elem,
            var: inner_var,
            iter: inner_iter,
            filter: None,
        } = &elem.node
        else {
            return Ok(None);
        };
        let Pattern::Ident(outer_var) = var else {
            return Ok(None);
        };
        let Pattern::Ident(inner_loop_var) = inner_var else {
            return Ok(None);
        };
        let Some((ostart, oend, oinc)) = const_range(iter, self) else {
            return Ok(None);
        };
        let Some((istart, iend, iinc)) = const_range(inner_iter, self) else {
            return Ok(None);
        };
        if ostart != 0 || istart != 0 || oinc || iinc || oend <= 0 || iend <= 0 {
            return Ok(None);
        }
        let n0 = oend as usize;
        let n1 = iend as usize;
        if n0 * n1 > 16_384 {
            return Ok(None);
        }
        let Expr::Index { base: outer_idx, index: expr2 } = &inner_elem.node else {
            return Ok(None);
        };
        let Expr::Index { base: base0, index: expr1 } = &outer_idx.node else {
            return Ok(None);
        };
        if !matches!(&base0.node, Expr::Ident(b) if b == base_var) {
            return Ok(None);
        }
        let mut inv_map: BTreeMap<(i128, i128), (i128, i128)> = BTreeMap::new();
        let mut seen_in: BTreeSet<(i128, i128)> = BTreeSet::new();
        for c in 0..n0 {
            for r in 0..n1 {
                let mut env = BTreeMap::new();
                env.insert(outer_var.clone(), c as i128);
                env.insert(inner_loop_var.clone(), r as i128);
                let Some(i1) = eval_coord_expr(expr1, &env) else {
                    return Ok(None);
                };
                let Some(i2) = eval_coord_expr(expr2, &env) else {
                    return Ok(None);
                };
                if i1 < 0 || i1 >= n0 as i128 || i2 < 0 || i2 >= n1 as i128 {
                    return Ok(None);
                }
                if !seen_in.insert((i1, i2)) {
                    return Ok(None);
                }
                inv_map.insert((i1, i2), (c as i128, r as i128));
            }
        }
        if seen_in.len() != n0 * n1 {
            return Ok(None);
        }
        let mut rows = Vec::with_capacity(n0);
        for x in 0..n0 {
            let mut row = Vec::with_capacity(n1);
            for y in 0..n1 {
                let (oc, or) = inv_map
                    .get(&(x as i128, y as i128))
                    .copied()
                    .ok_or_else(|| {
                        NotInvertible::new("index permutation is not a bijection", span)
                    })?;
                row.push(sp(Expr::Index {
                    base: Box::new(sp(Expr::Index {
                        base: Box::new(value_expr.clone()),
                        index: Box::new(sp(Expr::Int(oc))),
                    })),
                    index: Box::new(sp(Expr::Int(or))),
                }));
            }
            rows.push(sp(Expr::List(row)));
        }
        Ok(Some((sp(Expr::List(rows)), None)))
    }

    #[allow(clippy::too_many_arguments)]
    fn invert_stmt_reverse(
        &mut self,
        stmt: &Stmt,
        span: Span,
        active: &mut Vec<String>,
        data_vars: &BTreeSet<String>,
        context_stmts: &mut Vec<Spanned<Stmt>>,
        out: &mut Vec<Spanned<Stmt>>,
        destructured_from_wrt: &mut Option<Vec<String>>,
        all_stmts: &[Spanned<Stmt>],
        data_indices: &[usize],
        idx: usize,
        skip_indices: &mut BTreeSet<usize>,
    ) -> Result<(), NotInvertible> {
        let _ = context_stmts;
        match stmt {
            Stmt::Assign { pattern, value, .. } => match pattern {
                Pattern::Ident(v) => {
                    let refs = self.expr_data_refs(&value.node, data_vars);
                    if active.len() == 2 && active.contains(v) {
                        return Err(NotInvertible::new(
                            "partial tuple updates are outside the Tier C reversible subset; update both tuple components together",
                            span,
                        ));
                    }
                    if active.contains(v) && !self.expr_uses_vars(&value.node, data_vars) {
                        return Err(NotInvertible::new(
                            format!("assignment overwrites data variable `{v}` with a context-only value"),
                            span,
                        ));
                    }
                    let target_var = if refs.contains(v) {
                        v.clone()
                    } else {
                        let mut refs_iter = refs.iter();
                        match (refs_iter.next(), refs_iter.next()) {
                            (Some(only), None) => only.clone(),
                            _ => {
                                return Err(NotInvertible::new(
                                    format!("assignment to `{v}` is not a single-variable reversible transformation"),
                                    span,
                                ));
                            }
                        }
                    };
                    let Some(cur) = active.first().cloned() else {
                        return Err(NotInvertible::new("no active data state to invert", span));
                    };
                    let inv_expr = self.invert_transform(
                        value,
                        &Target::Var(target_var.clone()),
                        sp(Expr::Ident(cur.clone())),
                        span,
                    )?;
                    out.push(sp_stmt(Stmt::Assign {
                        pattern: Pattern::Ident(target_var.clone()),
                        ty: None,
                        value: inv_expr,
                    }));
                    *active = vec![target_var];
                    Ok(())
                }
                Pattern::Tuple(pat_elems) => {
                    let names: Vec<String> = pat_elems
                        .iter()
                        .map(|p| match p {
                            Pattern::Ident(n) => n.clone(),
                            _ => String::new(),
                        })
                        .collect();
                    if names.iter().any(|n| n.is_empty()) {
                        return Err(NotInvertible::new(
                            "nested tuple patterns are outside the Tier C reversible subset",
                            span,
                        ));
                    }
                    if let Expr::Ident(src) = &value.node {
                        if data_vars.contains(src) && !active.contains(src) {
                            if names.iter().all(|n| data_vars.contains(n)) {
                                *active = names.clone();
                                *destructured_from_wrt = Some(names);
                                return Ok(());
                            }
                        }
                        if active.contains(src) && names.len() == active.len() {
                            return Ok(());
                        }
                        return Err(NotInvertible::new(
                            "unsupported tuple destructuring in data path",
                            span,
                        ));
                    }
                    if let Expr::Tuple(rhs_elems) = &value.node {
                        if names.len() == 2 && rhs_elems.len() == 2 {
                            if let Some((p_expr, q_expr, skipped)) = self.try_fold_feistel_temps(
                                all_stmts,
                                data_indices,
                                idx,
                                &rhs_elems[0],
                                &rhs_elems[1],
                            ) {
                                let (inv_expr, rule) = self.feistel_inverse_tuple(
                                    &names, &p_expr, &q_expr, span,
                                )?;
                                self.trace.push(rule);
                                out.push(sp_stmt(Stmt::Assign {
                                    pattern: Pattern::Tuple(
                                        names
                                            .iter()
                                            .map(|n| Pattern::Ident(n.clone()))
                                            .collect(),
                                    ),
                                    ty: None,
                                    value: inv_expr,
                                }));
                                for s in skipped {
                                    skip_indices.insert(s);
                                }
                                *active = names;
                                return Ok(());
                            }
                            let (inv_expr, rule) = self.feistel_inverse_tuple(
                                &names,
                                &rhs_elems[0],
                                &rhs_elems[1],
                                span,
                            )?;
                            self.trace.push(rule);
                            out.push(sp_stmt(Stmt::Assign {
                                pattern: Pattern::Tuple(
                                    names.iter().map(|n| Pattern::Ident(n.clone())).collect(),
                                ),
                                ty: None,
                                value: inv_expr,
                            }));
                            *active = names;
                            return Ok(());
                        }
                    }
                    Err(NotInvertible::new(
                        "unsupported tuple assignment in data path",
                        span,
                    ))
                }
                _ => Err(NotInvertible::new(
                    "unsupported assignment pattern in data path",
                    span,
                )),
            },
            Stmt::For { var, iter, body } => {
                let mut bounds_refs = BTreeSet::new();
                collect_ident_refs(&iter.node, &mut bounds_refs);
                if bounds_refs.iter().any(|v| data_vars.contains(v)) {
                    return Err(NotInvertible::new(
                        "loop bounds depend on the data path (data-dependent loop count is not invertible)",
                        span,
                    ));
                }
                let loop_var = match var {
                    Pattern::Ident(n) => n.clone(),
                    _ => {
                        return Err(NotInvertible::new(
                            "only identifier loop variables are supported",
                            span,
                        ))
                    }
                };
                let values = const_range(iter, self).and_then(|(start, end, inclusive)| {
                    if start < 0 || end < 0 {
                        return None;
                    }
                    let stop = if inclusive { end + 1 } else { end };
                    if stop < start || stop - start > 4096 {
                        return None;
                    }
                    Some((start as u64..stop as u64).collect::<Vec<u64>>())
                });
                let mark = self.trace.len();
                let mut body_vars = data_vars.clone();
                for a in active.iter() {
                    body_vars.insert(a.clone());
                }
                let (ctx_body, inv_body) =
                    self.invert_loop_body(body, active, &body_vars, &loop_var)?;
                let body_rules = self.trace.split_off(mark);
                if let Some(values) = values {
                    if ctx_body.is_empty() {
                        self.trace.push(TraceRule::Loop {
                            values,
                            var: loop_var.clone(),
                            body: body_rules,
                        });
                    } else {
                        self.trace_unsupported("loop-body context statements not in derived kernel lemma set");
                    }
                } else {
                    self.trace_unsupported("non-constant or oversized loop range");
                }
                if inv_body.is_empty() && ctx_body.is_empty() {
                    return Ok(());
                }
                let rev_iter = sp(Expr::Call {
                    callee: Box::new(sp(Expr::Ident("reversed".to_string()))),
                    using: Vec::new(),
                    args: vec![CallArg {
                        name: None,
                        value: iter.clone(),
                    }],
                });
                let mut new_body = Vec::new();
                new_body.extend(ctx_body);
                new_body.extend(inv_body);
                out.push(sp_stmt(Stmt::For {
                    var: Pattern::Ident(loop_var),
                    iter: rev_iter,
                    body: new_body,
                }));
                Ok(())
            }
            Stmt::If { cond, .. } => {
                if self.expr_uses_vars(&cond.node, data_vars) {
                    Err(NotInvertible::new(
                        "branch condition depends on the data path (data-dependent branches are not invertible)",
                        span,
                    ))
                } else {
                    Ok(())
                }
            }
            Stmt::Assert { .. } | Stmt::Verify { .. } => Ok(()),
            _ => Err(NotInvertible::new(
                "statement type is outside the Tier C reversible subset",
                span,
            )),
        }
    }

    fn invert_loop_body(
        &mut self,
        body: &[Spanned<Stmt>],
        active: &mut Vec<String>,
        data_vars: &BTreeSet<String>,
        _loop_var: &str,
    ) -> Result<(Vec<Spanned<Stmt>>, Vec<Spanned<Stmt>>), NotInvertible> {
        let mut is_data = Vec::with_capacity(body.len());
        let mut data_indices = Vec::new();
        let mut ctx_out = Vec::new();
        for (i, st) in body.iter().enumerate() {
            let d = self.stmt_affects_data(&st.node, data_vars);
            if d {
                is_data.push(true);
                data_indices.push(i);
            } else {
                is_data.push(false);
                ctx_out.push(st.clone());
            }
        }
        let mut inv = Vec::new();
        let mut destructured: Option<Vec<String>> = None;
        let mut skip_indices: BTreeSet<usize> = BTreeSet::new();
        for &idx in data_indices.iter().rev() {
            if skip_indices.contains(&idx) {
                continue;
            }
            let st = &body[idx];
            let mut tmp_ctx = Vec::new();
            let mut tmp_out = Vec::new();
            self.invert_stmt_reverse(
                &st.node,
                st.span,
                active,
                data_vars,
                &mut tmp_ctx,
                &mut tmp_out,
                &mut destructured,
                body,
                &data_indices,
                idx,
                &mut skip_indices,
            )?;
            ctx_out.extend(tmp_ctx);
            inv.extend(tmp_out);
        }
        // Return (context/prologue statements, inverse data statements) combined as the
        // caller merges both into the reversed loop body.
        let _ = is_data;
        Ok((ctx_out, inv))
    }

    fn try_fold_feistel_temps(
        &self,
        all_stmts: &[Spanned<Stmt>],
        data_indices: &[usize],
        idx: usize,
        tmp1_expr: &Spanned<Expr>,
        tmp2_expr: &Spanned<Expr>,
    ) -> Option<(Spanned<Expr>, Spanned<Expr>, Vec<usize>)> {
        let Expr::Ident(tmp1) = &tmp1_expr.node else {
            return None;
        };
        let Expr::Ident(tmp2) = &tmp2_expr.node else {
            return None;
        };
        let pos = data_indices.iter().position(|&i| i == idx)?;
        if pos < 2 {
            return None;
        }
        let i1 = data_indices[pos - 2];
        let i2 = data_indices[pos - 1];
        let Stmt::Assign { pattern: Pattern::Ident(n1), value: v1, .. } = &all_stmts[i1].node else {
            return None;
        };
        let Stmt::Assign { pattern: Pattern::Ident(n2), value: v2, .. } = &all_stmts[i2].node else {
            return None;
        };
        if n1 == tmp1 && n2 == tmp2 {
            return Some((v1.clone(), v2.clone(), vec![i1, i2]));
        }
        if n1 == tmp2 && n2 == tmp1 {
            return Some((v2.clone(), v1.clone(), vec![i1, i2]));
        }
        None
    }

    fn feistel_inverse_tuple(
        &mut self,
        names: &[String],
        p_expr: &Spanned<Expr>,
        q_expr: &Spanned<Expr>,
        span: Span,
    ) -> Result<(Spanned<Expr>, TraceRule), NotInvertible> {
        let (a, b) = (names[0].clone(), names[1].clone());
        if matches!(&p_expr.node, Expr::Ident(x) if x == &b)
            && matches!(&q_expr.node, Expr::Ident(x) if x == &a)
        {
            return Ok((
                sp(Expr::Tuple(vec![
                    sp(Expr::Ident(a)),
                    sp(Expr::Ident(b)),
                ])),
                TraceRule::SwapPair,
            ));
        }
        if matches!(&p_expr.node, Expr::Ident(x) if x == &b) {
            let Expr::Binary { op: BinOp::Xor, lhs, rhs } = &q_expr.node else {
                return Err(NotInvertible::new(
                    "tuple assignment is not a recognized Feistel swap or Feistel-XOR round",
                    span,
                ));
            };
            let f_expr = if matches!(&lhs.node, Expr::Ident(x) if x == &a) {
                (**rhs).clone()
            } else if matches!(&rhs.node, Expr::Ident(x) if x == &a) {
                (**lhs).clone()
            } else {
                return Err(NotInvertible::new(
                    "Feistel round must XOR the left half with a round function of the right half",
                    span,
                ));
            };
            let mut refs = BTreeSet::new();
            collect_ident_refs(&f_expr.node, &mut refs);
            if refs.contains(&a) {
                return Err(NotInvertible::new(
                    "Feistel round function reads the left half `l`; only `F(r, ...)` is invertible by the Feistel rule",
                    span,
                ));
            }
            let swapped_f = self.swap_idents(&f_expr, &a, &b);
            let old_l = sp(Expr::Binary {
                op: BinOp::Xor,
                lhs: Box::new(sp(Expr::Ident(b.clone()))),
                rhs: Box::new(swapped_f),
            });
            let old_r = sp(Expr::Ident(a.clone()));
            return Ok((
                sp(Expr::Tuple(vec![old_l, old_r])),
                TraceRule::Feistel {
                    f: f_expr,
                    right_var: b,
                },
            ));
        }
        Err(NotInvertible::new(
            "tuple assignment is not a recognized Feistel round or coordinate permutation",
            span,
        ))
    }

    fn swap_idents(&self, expr: &Spanned<Expr>, a: &str, b: &str) -> Spanned<Expr> {
        map_expr(expr, &mut |e| match &e.node {
            Expr::Ident(n) if n == a => sp(Expr::Ident(b.to_string())),
            Expr::Ident(n) if n == b => sp(Expr::Ident(a.to_string())),
            _ => e.clone(),
        })
    }
}

fn display_from_internal(name: &str) -> String {
    crate::names::display_from_any_internal(name)
}

fn callee_ident(callee: &Spanned<Expr>) -> Option<String> {
    match &callee.node {
        Expr::Ident(n) => Some(n.clone()),
        _ => None,
    }
}

fn is_probabilistic_builtin(name: &str) -> bool {
    matches!(
        name,
        "uniform"
            | "bernoulli"
            | "cbd"
            | "discrete_gauss"
            | "laplace"
            | "sample"
            | "choose"
            | "random_bytes"
            | "rand_int"
            | "rand_bits"
    )
}

fn extract_output(body: &[Spanned<Stmt>]) -> Option<(Vec<Spanned<Stmt>>, Spanned<Expr>, Span)> {
    let (last, rest) = body.split_last()?;
    match &last.node {
        Stmt::Return(Some(e)) => Some((rest.to_vec(), e.clone(), last.span)),
        Stmt::Expr(e) => Some((rest.to_vec(), e.clone(), last.span)),
        _ => None,
    }
}

fn sp<T>(node: T) -> Spanned<T> {
    Spanned::new(node, Span::default())
}

fn sp_stmt(node: Stmt) -> Spanned<Stmt> {
    Spanned::new(node, Span::default())
}

fn set_of(s: &str) -> BTreeSet<String> {
    let mut set = BTreeSet::new();
    set.insert(s.to_string());
    set
}

fn collect_pattern_names(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(n) => {
            if n != "_" {
                out.insert(n.clone());
            }
        }
        Pattern::Tuple(ps) => {
            for p in ps {
                collect_pattern_names(p, out);
            }
        }
        _ => {}
    }
}

fn collect_ident_refs(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(n) => {
            out.insert(n.clone());
        }
        Expr::Unary { expr: e, .. } => collect_ident_refs(&e.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_ident_refs(&lhs.node, out);
            collect_ident_refs(&rhs.node, out);
        }
        Expr::Call { callee, args, .. } => {
            collect_ident_refs(&callee.node, out);
            for a in args {
                collect_ident_refs(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_ident_refs(&base.node, out),
        Expr::Index { base, index } => {
            collect_ident_refs(&base.node, out);
            collect_ident_refs(&index.node, out);
        }
        Expr::Slice { base, start, end } => {
            collect_ident_refs(&base.node, out);
            if let Some(s) = start {
                collect_ident_refs(&s.node, out);
            }
            if let Some(e) = end {
                collect_ident_refs(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_ident_refs(&start.node, out);
            collect_ident_refs(&end.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_ident_refs(&x.node, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_ident_refs(&k.node, out);
                collect_ident_refs(&v.node, out);
            }
        }
        Expr::ListComp { elem, var, iter, filter } => {
            let mut bound = BTreeSet::new();
            collect_pattern_names(var, &mut bound);
            let mut inner = BTreeSet::new();
            collect_ident_refs(&elem.node, &mut inner);
            for n in inner {
                if !bound.contains(&n) {
                    out.insert(n);
                }
            }
            collect_ident_refs(&iter.node, out);
            if let Some(f) = filter {
                let mut fin = BTreeSet::new();
                collect_ident_refs(&f.node, &mut fin);
                for n in fin {
                    if !bound.contains(&n) {
                        out.insert(n);
                    }
                }
            }
        }
        Expr::SetComp { elem, var, iter, filter } => {
            let mut bound = BTreeSet::new();
            collect_pattern_names(var, &mut bound);
            let mut inner = BTreeSet::new();
            collect_ident_refs(&elem.node, &mut inner);
            for n in inner {
                if !bound.contains(&n) {
                    out.insert(n);
                }
            }
            collect_ident_refs(&iter.node, out);
            if let Some(f) = filter {
                let mut fin = BTreeSet::new();
                collect_ident_refs(&f.node, &mut fin);
                for n in fin {
                    if !bound.contains(&n) {
                        out.insert(n);
                    }
                }
            }
        }
        Expr::Card(e) => collect_ident_refs(&e.node, out),
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_ident_refs(&cond.node, out);
            collect_ident_refs(&then_expr.node, out);
            collect_ident_refs(&else_expr.node, out);
        }
        _ => {}
    }
}

fn map_expr(
    expr: &Spanned<Expr>,
    f: &mut dyn FnMut(&Spanned<Expr>) -> Spanned<Expr>,
) -> Spanned<Expr> {
    let mapped_node = match &expr.node {
        Expr::Unary { op, expr: inner } => Expr::Unary {
            op: *op,
            expr: Box::new(map_expr(inner, f)),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(map_expr(lhs, f)),
            rhs: Box::new(map_expr(rhs, f)),
        },
        Expr::Call { callee, using, args } => Expr::Call {
            callee: Box::new(map_expr(callee, f)),
            using: using
                .iter()
                .map(|(k, v)| (k.clone(), map_expr(v, f)))
                .collect(),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: map_expr(&a.value, f),
                })
                .collect(),
        },
        Expr::Field { base, field } => Expr::Field {
            base: Box::new(map_expr(base, f)),
            field: field.clone(),
        },
        Expr::Index { base, index } => Expr::Index {
            base: Box::new(map_expr(base, f)),
            index: Box::new(map_expr(index, f)),
        },
        Expr::Slice { base, start, end } => Expr::Slice {
            base: Box::new(map_expr(base, f)),
            start: start.as_ref().map(|e| Box::new(map_expr(e, f))),
            end: end.as_ref().map(|e| Box::new(map_expr(e, f))),
        },
        Expr::Range { start, end, inclusive } => Expr::Range {
            start: Box::new(map_expr(start, f)),
            end: Box::new(map_expr(end, f)),
            inclusive: *inclusive,
        },
        Expr::Tuple(xs) => Expr::Tuple(xs.iter().map(|e| map_expr(e, f)).collect()),
        Expr::List(xs) => Expr::List(xs.iter().map(|e| map_expr(e, f)).collect()),
        Expr::Set(xs) => Expr::Set(xs.iter().map(|e| map_expr(e, f)).collect()),
        Expr::Card(e) => Expr::Card(Box::new(map_expr(e, f))),
        other => other.clone(),
    };
    let res = Spanned::new(mapped_node, expr.span);
    f(&res)
}

fn iter_is_range(iter: &Spanned<Expr>) -> bool {
    matches!(iter.node, Expr::Range { .. })
}

fn const_range(iter: &Spanned<Expr>, d: &Deriver<'_>) -> Option<(i128, i128, bool)> {
    if let Expr::Range { start, end, inclusive } = &iter.node {
        let s = d.eval_const_i128(start)?;
        let e = d.eval_const_i128(end)?;
        Some((s, e, *inclusive))
    } else {
        None
    }
}

fn eval_coord_expr(expr: &Spanned<Expr>, env: &BTreeMap<String, i128>) -> Option<i128> {
    match &expr.node {
        Expr::Int(n) => Some(*n),
        Expr::Ident(n) => env.get(n).copied(),
        Expr::Unary { op: UnaryOp::Neg, expr: e } => eval_coord_expr(e, env).map(|v| -v),
        Expr::Binary { op, lhs, rhs } => {
            let a = eval_coord_expr(lhs, env)?;
            let b = eval_coord_expr(rhs, env)?;
            match op {
                BinOp::Add => a.checked_add(b),
                BinOp::Sub => a.checked_sub(b),
                BinOp::Mul => a.checked_mul(b),
                BinOp::Div if b != 0 => Some(a.div_euclid(b)),
                BinOp::Mod if b != 0 => Some(a.rem_euclid(b)),
                BinOp::Pow if (0..=12).contains(&b) => a.checked_pow(b as u32),
                BinOp::Xor => Some(a ^ b),
                _ => None,
            }
        }
        _ => None,
    }
}

fn expr_has_index_leaf(expr: &Spanned<Expr>, base: &str, index: &str) -> bool {
    match &expr.node {
        Expr::Index { base: b, index: i } => {
            if matches!(&b.node, Expr::Ident(n) if n == base)
                && matches!(&i.node, Expr::Ident(n) if n == index)
            {
                return true;
            }
            expr_has_index_leaf(b, base, index) || expr_has_index_leaf(i, base, index)
        }
        Expr::Unary { expr: e, .. } => expr_has_index_leaf(e, base, index),
        Expr::Binary { lhs, rhs, .. } => {
            expr_has_index_leaf(lhs, base, index) || expr_has_index_leaf(rhs, base, index)
        }
        Expr::Call { callee, args, .. } => {
            expr_has_index_leaf(callee, base, index)
                || args
                    .iter()
                    .any(|a| expr_has_index_leaf(&a.value, base, index))
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| expr_has_index_leaf(x, base, index))
        }
        _ => false,
    }
}

fn expr_has_bare_var(expr: &Spanned<Expr>, var: &str) -> bool {
    match &expr.node {
        Expr::Ident(n) => n == var,
        Expr::Index { base, index } => {
            if matches!(&base.node, Expr::Ident(n) if n == var) {
                expr_has_bare_var(index, var)
            } else {
                expr_has_bare_var(base, var) || expr_has_bare_var(index, var)
            }
        }
        Expr::Unary { expr: e, .. } => expr_has_bare_var(e, var),
        Expr::Binary { lhs, rhs, .. } => {
            expr_has_bare_var(lhs, var) || expr_has_bare_var(rhs, var)
        }
        Expr::Call { callee, args, .. } => {
            expr_has_bare_var(callee, var)
                || args.iter().any(|a| expr_has_bare_var(&a.value, var))
        }
        Expr::Card(e) => expr_has_bare_var(e, var),
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| expr_has_bare_var(x, var))
        }
        _ => false,
    }
}

fn shape_dims(shape: &Shape) -> Option<Vec<usize>> {
    match shape {
        Shape::List(inner, Some(n)) => {
            let mut out = vec![*n];
            let mut cur = inner.as_ref();
            while let Shape::List(inner2, Some(n2)) = cur {
                out.push(*n2);
                cur = inner2.as_ref();
            }
            out.reverse();
            Some(out)
        }
        _ => None,
    }
}

// --------------------------- bigint / GF helpers ---------------------------

fn mod_inv_big(a: &BigInt, m: &BigInt) -> BigInt {
    let (g, x, _) = egcd_big(&a.mod_floor(m), m);
    debug_assert!(g.is_one());
    x.mod_floor(m)
}

fn egcd_big(a: &BigInt, b: &BigInt) -> (BigInt, BigInt, BigInt) {
    let (mut old_r, mut r) = (a.clone(), b.clone());
    let (mut old_s, mut s) = (BigInt::one(), BigInt::zero());
    let (mut old_t, mut t) = (BigInt::zero(), BigInt::one());
    while !r.is_zero() {
        let q = &old_r / &r;
        let nr = &old_r - &q * &r;
        old_r = std::mem::replace(&mut r, nr);
        let ns = &old_s - &q * &s;
        old_s = std::mem::replace(&mut s, ns);
        let nt = &old_t - &q * &t;
        old_t = std::mem::replace(&mut t, nt);
    }
    (old_r, old_s, old_t)
}

fn euler_phi(n: &BigInt) -> Option<BigInt> {
    if *n <= BigInt::zero() {
        return None;
    }
    let n_u64: u64 = n.to_u64()?;
    if n_u64 > 1_000_000_000 {
        return None;
    }
    let mut result = BigInt::from(n_u64);
    let mut temp = n_u64;
    let mut p = 2u64;
    while p * p <= temp {
        if temp % p == 0 {
            while temp % p == 0 {
                temp /= p;
            }
            result = result / BigInt::from(p) * BigInt::from(p - 1);
        }
        p += 1;
        if p > 100_000 {
            return None;
        }
    }
    if temp > 1 {
        result = result / BigInt::from(temp) * BigInt::from(temp - 1);
    }
    Some(result)
}

fn gf_poly_mul_mod_u128(mut a: u128, mut b: u128, m: u128) -> u128 {
    let n = if m == 0 { 0 } else { 127 - m.leading_zeros() };
    let top = 1u128 << n;
    let mut res = 0u128;
    while b != 0 {
        if b & 1 != 0 {
            res ^= a;
        }
        b >>= 1;
        a <<= 1;
        if a & top != 0 {
            a ^= m;
        }
    }
    res
}

fn gf_inv_const(a: u128, deg: u32, low: u64) -> u128 {
    if a == 0 || deg == 0 || deg > 64 {
        return 0;
    }
    let mask: u128 = if deg >= 64 {
        u64::MAX as u128
    } else {
        (1u128 << deg) - 1
    };
    let m = (1u128 << deg) | ((low as u128) & mask);
    if deg == 1 {
        return 1;
    }
    let mut exp = (1u128 << deg) - 2;
    let mut base = a & mask;
    let mut res = 1u128;
    while exp > 0 {
        if exp & 1 == 1 {
            res = gf_poly_mul_mod_u128(res, base, m);
        }
        base = gf_poly_mul_mod_u128(base, base, m);
        exp >>= 1;
    }
    res & mask
}

// --------------------------- pretty printer ---------------------------

pub fn format_fn_decl(f: &FnDecl) -> String {
    let mut out = String::new();
    let params = f
        .params
        .iter()
        .map(format_param)
        .collect::<Vec<_>>()
        .join(", ");
    out.push_str(&format!("fn {}({})", f.name, params));
    if let Some(ret) = &f.ret {
        out.push_str(&format!(" -> {}", format_type(ret)));
    }
    out.push_str(":\n");
    for st in &f.body {
        out.push_str(&format_stmt(&st.node, 1));
    }
    out
}

fn format_param(p: &Param) -> String {
    let mut s = String::new();
    if p.is_secparam {
        s.push_str("secparam ");
    } else if p.is_const {
        s.push_str("const ");
    }
    s.push_str(&p.name);
    if let Some(ty) = &p.ty {
        s.push_str(": ");
        s.push_str(&format_type(ty));
    }
    if let Some(def) = &p.default {
        s.push_str(" = ");
        s.push_str(&format_expr(def, 0));
    }
    s
}

fn format_type(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { path, args } => {
            let head = path.join(".");
            if args.is_empty() {
                head
            } else {
                let args = args
                    .iter()
                    .map(|a| match a {
                        TypeArg::Type(t) => format_type(t),
                        TypeArg::Expr(e) => format_expr(e, 0),
                        TypeArg::Named { name, value } => {
                            format!("{name}: {}", format_type_arg(value))
                        }
                        TypeArg::Star => "*".to_string(),
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{head}({args})")
            }
        }
        TypeExpr::Bits(Some(e)) => format!("Bits({})", format_expr(e, 0)),
        TypeExpr::Bits(None) => "Bits(*)".to_string(),
        TypeExpr::Word(e) => format!("Word({})", format_expr(e, 0)),
        TypeExpr::Array { elem, len } => match len {
            Some(l) => format!("{}[{}]", format_type(elem), format_expr(l, 0)),
            None => format!("{}[*]", format_type(elem)),
        },
        TypeExpr::Tuple(xs) => format!(
            "({})",
            xs.iter().map(format_type).collect::<Vec<_>>().join(", ")
        ),
        TypeExpr::Fn { params, ret } => format!(
            "fn({}) -> {}",
            params.iter().map(format_type).collect::<Vec<_>>().join(", "),
            format_type(ret)
        ),
        TypeExpr::Circuit { input, output } => {
            format!("Circuit({} -> {})", format_type(input), format_type(output))
        }
        TypeExpr::Share { inner, threshold } => {
            format!("Share({}, {})", format_type(inner), format_expr(threshold, 0))
        }
    }
}

fn format_type_arg(a: &TypeArg) -> String {
    match a {
        TypeArg::Type(t) => format_type(t),
        TypeArg::Expr(e) => format_expr(e, 0),
        TypeArg::Star => "*".to_string(),
        TypeArg::Named { name, value } => format!("{name}: {}", format_type_arg(value)),
    }
}

fn format_pattern(pat: &Pattern) -> String {
    match pat {
        Pattern::Ident(n) => n.clone(),
        Pattern::Wildcard => "_".to_string(),
        Pattern::Tuple(ps) => format!(
            "({})",
            ps.iter().map(format_pattern).collect::<Vec<_>>().join(", ")
        ),
        Pattern::Literal(e) => format_expr(e, 0),
        Pattern::Index { base, index } => format!("{base}[{}]", format_expr(index, 0)),
        Pattern::Field { base, field } => format!("{base}.{field}"),
        Pattern::Constructor { name, args } => format!(
            "{name}({})",
            args.iter().map(format_pattern).collect::<Vec<_>>().join(", ")
        ),
    }
}

fn format_stmt(st: &Stmt, indent: usize) -> String {
    let pad = "  ".repeat(indent);
    match st {
        Stmt::Assign { pattern, ty, value } => {
            let ty_s = ty
                .as_ref()
                .map(|t| format!(": {}", format_type(t)))
                .unwrap_or_default();
            format!(
                "{pad}{}{ty_s} = {}\n",
                format_pattern(pattern),
                format_expr(value, 0)
            )
        }
        Stmt::Return(Some(e)) => format!("{pad}return {}\n", format_expr(e, 0)),
        Stmt::Return(None) => format!("{pad}return\n"),
        Stmt::Expr(e) => format!("{pad}{}\n", format_expr(e, 0)),
        Stmt::For { var, iter, body } => {
            let mut s = format!(
                "{pad}for {} in {}:\n",
                format_pattern(var),
                format_expr(iter, 0)
            );
            for b in body {
                s.push_str(&format_stmt(&b.node, indent + 1));
            }
            s
        }
        Stmt::Assert { cond, .. } => format!("{pad}assert({})\n", format_expr(cond, 0)),
        Stmt::Verify { cond, .. } => format!("{pad}verify {}\n", format_expr(cond, 0)),
        Stmt::If { cond, then_branch, else_branch } => {
            let mut s = format!("{pad}if {}:\n", format_expr(cond, 0));
            for b in then_branch {
                s.push_str(&format_stmt(&b.node, indent + 1));
            }
            if let Some(eb) = else_branch {
                s.push_str(&format!("{pad}else:\n"));
                for b in eb {
                    s.push_str(&format_stmt(&b.node, indent + 1));
                }
            }
            s
        }
        _ => format!("{pad}pass\n"),
    }
}

fn expr_prec(expr: &Expr) -> u8 {
    match expr {
        Expr::Unary { .. } => 14,
        Expr::Call { .. } | Expr::Index { .. } | Expr::Field { .. } | Expr::Slice { .. } => 14,
        Expr::Binary { op, .. } => match op {
            BinOp::Pow => 12,
            BinOp::Mul | BinOp::Div | BinOp::Mod | BinOp::ClMul => 10,
            BinOp::Add | BinOp::Sub => 9,
            BinOp::RotL | BinOp::RotR | BinOp::Shl | BinOp::Shr => 8,
            BinOp::Concat | BinOp::Inter | BinOp::Union => 7,
            BinOp::BitAnd => 6,
            BinOp::Xor => 5,
            BinOp::BitOr => 4,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::In => 3,
            BinOp::And => 2,
            BinOp::Or => 1,
            _ => 3,
        },
        Expr::Range { .. } => 7,
        _ => 15,
    }
}

fn binop_symbol(op: BinOp) -> &'static str {
    match op {
        BinOp::Pow => "^",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::ClMul => "clmul",
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::RotL => "<<<",
        BinOp::RotR => ">>>",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::Concat => "||",
        BinOp::Inter => "inter",
        BinOp::Union => "union",
        BinOp::BitAnd => "&",
        BinOp::Xor => "xor",
        BinOp::BitOr => "|",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::In => "in",
        BinOp::And => "and",
        BinOp::Or => "or",
        _ => "?",
    }
}

fn format_expr(expr: &Spanned<Expr>, parent_prec: u8) -> String {
    let s = match &expr.node {
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Float(f) => f.to_string(),
        Expr::Bool(b) => b.to_string(),
        Expr::Str(s) => format!("{s:?}"),
        Expr::Bits { raw, width } => match width {
            Some(w) => format!("{raw}:{w}"),
            None => raw.clone(),
        },
        Expr::HexBytes(bs) => {
            let hex: String = bs.iter().map(|b| format!("{b:02x}")).collect();
            format!("hex\"{hex}\"")
        }
        Expr::Ident(n) => n.clone(),
        Expr::Unary { op, expr: inner } => match op {
            UnaryOp::Inv => format!("{}^-1", format_expr(inner, 14)),
            UnaryOp::Neg => format!("-{}", format_expr(inner, 13)),
            UnaryOp::BitNot => format!("~{}", format_expr(inner, 13)),
            UnaryOp::Not => format!("not {}", format_expr(inner, 13)),
        },
        Expr::Binary { op, lhs, rhs } => {
            let p = expr_prec(&expr.node);
            let l = format_expr(lhs, p);
            let r = format_expr(rhs, p + 1);
            format!("{l} {} {r}", binop_symbol(*op))
        }
        Expr::Call { callee, args, .. } => {
            let arg_s = args
                .iter()
                .map(|a| {
                    let v = format_expr(&a.value, 0);
                    match &a.name {
                        Some(n) => format!("{n} = {v}"),
                        None => v,
                    }
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!("{}({arg_s})", format_expr(callee, 14))
        }
        Expr::Field { base, field } => format!("{}.{field}", format_expr(base, 14)),
        Expr::Index { base, index } => format!(
            "{}[{}]",
            format_expr(base, 14),
            format_expr(index, 0)
        ),
        Expr::Slice { base, start, end } => {
            let s = start.as_ref().map(|e| format_expr(e, 0)).unwrap_or_default();
            let e = end.as_ref().map(|e| format_expr(e, 0)).unwrap_or_default();
            format!("{}[{s}..{e}]", format_expr(base, 14))
        }
        Expr::Range { start, end, inclusive } => format!(
            "{}..{}{}",
            format_expr(start, 7),
            if *inclusive { "=" } else { "" },
            format_expr(end, 8)
        ),
        Expr::Tuple(xs) => format!(
            "({})",
            xs.iter().map(|e| format_expr(e, 0)).collect::<Vec<_>>().join(", ")
        ),
        Expr::List(xs) => format!(
            "[{}]",
            xs.iter().map(|e| format_expr(e, 0)).collect::<Vec<_>>().join(", ")
        ),
        Expr::Set(xs) => format!(
            "{{{}}}",
            xs.iter().map(|e| format_expr(e, 0)).collect::<Vec<_>>().join(", ")
        ),
        Expr::Map(pairs) => format!(
            "{{{}}}",
            pairs
                .iter()
                .map(|(k, v)| format!("{}: {}", format_expr(k, 0), format_expr(v, 0)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Expr::ListComp { elem, var, iter, filter } => {
            let f = filter
                .as_ref()
                .map(|f| format!(" if {}", format_expr(f, 0)))
                .unwrap_or_default();
            format!(
                "[ {} | {} in {}{} ]",
                format_expr(elem, 0),
                format_pattern(var),
                format_expr(iter, 0),
                f
            )
        }
        Expr::SetComp { elem, var, iter, filter } => {
            let f = filter
                .as_ref()
                .map(|f| format!(" if {}", format_expr(f, 0)))
                .unwrap_or_default();
            format!(
                "{{ {} | {} in {}{} }}",
                format_expr(elem, 0),
                format_pattern(var),
                format_expr(iter, 0),
                f
            )
        }
        Expr::Card(e) => format!("|{}|", format_expr(e, 0)),
        Expr::IfExpr { cond, then_expr, else_expr } => format!(
            "if {} then {} else {}",
            format_expr(cond, 0),
            format_expr(then_expr, 0),
            format_expr(else_expr, 0)
        ),
        _ => "...".to_string(),
    };
    let p = expr_prec(&expr.node);
    if p < parent_prec {
        format!("({s})")
    } else {
        s
    }
}

/// Build a `DeriveContext` from a parsed source file (top-level and nested declarations).
pub fn context_from_source_file(ast: &SourceFile) -> DeriveContext {
    let mut ctx = DeriveContext::default();
    collect_ctx_decls(&ast.items, &mut Vec::new(), &mut ctx);
    ctx
}

fn collect_ctx_decls(items: &[Spanned<TopDecl>], prefix: &mut Vec<String>, ctx: &mut DeriveContext) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, body, .. }
            | TopDecl::Scheme { name, body, .. }
            | TopDecl::Algebra { name, body, .. } => {
                prefix.push(name.clone());
                collect_ctx_decls(body, prefix, ctx);
                prefix.pop();
            }
            TopDecl::Fn { attrs, name, params, ret, body, .. } => {
                let decl = FnDecl::from_top_decl(name, attrs, params, ret.as_ref(), body);
                let q = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", prefix.join("."))
                };
                ctx.functions.insert(q.clone(), decl.clone());
                ctx.functions.entry(name.clone()).or_insert(decl);
            }
            TopDecl::SBox { name, table, .. } => {
                ctx.sboxes.insert(name.clone());
                let q = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", prefix.join("."))
                };
                if !prefix.is_empty() {
                    ctx.sboxes.insert(q.clone());
                }
                if let Some(tbl) = table {
                    let mut vals = Vec::with_capacity(tbl.len());
                    let mut ok = true;
                    for e in tbl {
                        if let Some(v) = ctx_eval_i128(e, ctx, 0) {
                            if v >= 0 && v <= u64::MAX as i128 {
                                vals.push(v as u64);
                            } else {
                                ok = false;
                                break;
                            }
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok {
                        ctx.sbox_tables.insert(name.clone(), vals.clone());
                        ctx.sbox_tables.insert(q, vals);
                    }
                }
            }
            TopDecl::Const { name, value, .. } => {
                ctx.consts.insert(name.clone(), value.clone());
                if let Some((deg, low)) = ctx_gf_call(value, ctx) {
                    ctx.gf_fields.insert(name.clone(), (deg, low));
                }
            }
            TopDecl::TypeAlias { name, target, .. } => {
                if let Some(t) = target {
                    ctx.type_aliases.insert(name.clone(), t.clone());
                }
            }
            _ => {}
        }
    }
}

fn ctx_gf_call(expr: &Spanned<Expr>, ctx: &DeriveContext) -> Option<(u8, u64)> {
    let Expr::Call { callee, args, .. } = &expr.node else {
        return None;
    };
    if callee_ident(callee).as_deref() != Some("GF") || args.is_empty() {
        return None;
    }
    let order = ctx_eval_i128(&args[0].value, ctx, 0)?;
    if order < 2 || (order & (order - 1)) != 0 {
        return None;
    }
    let deg = (127 - order.leading_zeros()) as u8;
    let mask = if deg >= 64 { u64::MAX } else { (1u64 << deg) - 1 };
    let low = if let Some(a1) = args.get(1) {
        let p = ctx_eval_i128(&a1.value, ctx, 0).unwrap_or(0x11b) as u64;
        p & mask
    } else if deg == 8 {
        0x1b
    } else {
        return None;
    };
    Some((deg, low))
}

fn ctx_eval_i128(expr: &Spanned<Expr>, ctx: &DeriveContext, depth: usize) -> Option<i128> {
    if depth > 16 {
        return None;
    }
    match &expr.node {
        Expr::Int(n) => Some(*n),
        Expr::Bits { raw, .. } => {
            let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
            if let Some(hex) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
                i128::from_str_radix(hex, 16).ok()
            } else {
                cleaned.parse::<i128>().ok()
            }
        }
        Expr::Unary { op: UnaryOp::Neg, expr: e } => ctx_eval_i128(e, ctx, depth + 1).map(|v| -v),
        Expr::Binary { op, lhs, rhs } => {
            let a = ctx_eval_i128(lhs, ctx, depth + 1)?;
            let b = ctx_eval_i128(rhs, ctx, depth + 1)?;
            match op {
                BinOp::Add => a.checked_add(b),
                BinOp::Sub => a.checked_sub(b),
                BinOp::Mul => a.checked_mul(b),
                BinOp::Pow if (0..=63).contains(&b) => a.checked_pow(b as u32),
                _ => None,
            }
        }
        Expr::Ident(n) => ctx.consts.get(n).and_then(|e| ctx_eval_i128(e, ctx, depth + 1)),
        _ => None,
    }
}
