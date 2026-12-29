//! Phase 11 Step 7 (Wave 7) — Tier D L3 scheme correctness lowering & certification.
//!
//! Lowers a user's hand-written `keygen`/`encrypt`/`decrypt` scheme into the
//! `ProofOven.Kernel.CoreV3Correct` deep-embedded Core semantics, synthesizes a
//! `ProofCertificateV3Correct` carrying the `<Scheme>_correct` obligation and
//! proof method (finite exhaustive evaluation or XOR/OTP / modular-additive
//! algebraic lemmas), checks it with `proofoven-certcheck`, and certifies the
//! emitted Lean theorem live with `lake env lean`.

use crate::certcheck_v3_slices234::run_and_audit_lean_v3;
use proofoven_certcheck::core_v3_correct::{
    check_correct_cert_v3, correct_domains_within_exhaustive_budget, emit_lean_v3_correct_module,
    flatten_derived_rules, sanitize_lean_ident, CCMethod, CCScheme, CCKind, CDomain, CExpr,
    CertCheckResultV3Correct, CorrectProof, DerivedRule, ProofCertificateV3Correct,
    CORE_V3_CORRECT_KIND, CORE_V3_CORRECT_SCHEMA_VERSION,
};
use proofoven_ir::invert::{
    context_from_source_file, derive_inverse_with_trace, FnDecl, TraceRule,
};
use proofoven_ir::schemes::{SchemeInfo, SchemeKind};
use proofoven_ir::type_canon::{eval_const_u128, CanonType};
use proofoven_ir::TypedIr;
use proofoven_syntax::{
    BinOp, CallArg, Expr, Pattern, Spanned, Stmt, TopDecl, TypeArg, TypeExpr, UnaryOp,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::Path;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CorrectV3Outcome {
    pub scheme_name: String,
    pub theorem_name: String,
    pub certificate: Option<ProofCertificateV3Correct>,
    pub check: Option<CertCheckResultV3Correct>,
    pub rust_accepted: bool,
    pub failure_reason: Option<String>,
    pub proved_statement: Option<String>,
    pub trusted_base: Vec<String>,
    pub counterexample_summary: Option<String>,
}

#[derive(Debug, Clone)]
pub struct LeanCorrectV3Result {
    pub accepted: bool,
    pub elapsed_ms: u128,
    pub axioms: Vec<String>,
    pub forbidden_axioms: Vec<String>,
    pub lean_source: String,
    pub stdout: String,
    pub stderr: String,
    pub error: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum LowerShape {
    Scalar,
    Ring(u64),
    List(Box<LowerShape>, Option<u64>),
    Pair(Box<LowerShape>, Box<LowerShape>),
}

impl LowerShape {
    fn is_list(&self) -> bool {
        matches!(self, LowerShape::List(_, _))
    }
    fn ring_mod(&self) -> Option<u64> {
        match self {
            LowerShape::Ring(q) => Some(*q),
            _ => None,
        }
    }
}

fn shape_from_type_expr(ty: &TypeExpr) -> LowerShape {
    match ty {
        TypeExpr::Named { path, args } => {
            let last = path.last().map(String::as_str).unwrap_or("");
            match last {
                "Byte" => LowerShape::Ring(256),
                "Bytes" => LowerShape::List(Box::new(LowerShape::Ring(256)), None),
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
        TypeExpr::Bits(Some(e)) => {
            if eval_const_u128(&e.node) == Some(8) {
                LowerShape::Ring(256)
            } else {
                LowerShape::Scalar
            }
        }
        TypeExpr::Bits(None) | TypeExpr::Word(_) => LowerShape::Scalar,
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

fn shape_from_canon(c: &CanonType) -> LowerShape {
    match c {
        CanonType::Byte | CanonType::Bits(Some(8)) => LowerShape::Ring(256),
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
struct HelperFn {
    params: Vec<String>,
    param_shapes: BTreeMap<String, LowerShape>,
    ret_shape: LowerShape,
    body: Vec<Spanned<Stmt>>,
}

struct CompState {
    bound_var: String,
    msg_src: String,
    key_src: String,
    used_msg: bool,
    used_key: bool,
}

struct Lowerer {
    helpers: BTreeMap<String, HelperFn>,
    sbox_tables: BTreeMap<String, Vec<u64>>,
    sbox_inv_tables: BTreeMap<String, Vec<u64>>,
    depth: u32,
    key_src: Option<String>,
    helper_bind_x: bool,
}

impl Lowerer {
    fn infer_shape(
        &self,
        expr: &Expr,
        shapes: &BTreeMap<String, LowerShape>,
        comp: Option<&CompState>,
    ) -> LowerShape {
        match expr {
            Expr::Ident(n) => shapes.get(n).cloned().unwrap_or(LowerShape::Scalar),
            Expr::Int(_) | Expr::BigInt(_) | Expr::Bool(_) | Expr::Float(_)
            | Expr::Str(_) | Expr::Bits { .. } | Expr::Card(_) => LowerShape::Scalar,
            Expr::HexBytes(bs) => LowerShape::List(
                Box::new(LowerShape::Ring(256)),
                Some(bs.len() as u64),
            ),
            Expr::Unary { op, expr } => match op {
                UnaryOp::Not => LowerShape::Scalar,
                _ => self.infer_shape(&expr.node, shapes, comp),
            },
            Expr::Binary { op, lhs, rhs } => {
                let ls = self.infer_shape(&lhs.node, shapes, comp);
                let rs = self.infer_shape(&rhs.node, shapes, comp);
                match op {
                    BinOp::Mod => {
                        if let Some(q) = eval_const_u128(&rhs.node)
                            && q > 0
                            && q <= u64::MAX as u128
                        {
                            LowerShape::Ring(q as u64)
                        } else {
                            LowerShape::Scalar
                        }
                    }
                    BinOp::Add | BinOp::Sub | BinOp::Mul => {
                        if let Some(q) = ls.ring_mod().or_else(|| rs.ring_mod()) {
                            LowerShape::Ring(q)
                        } else {
                            LowerShape::Scalar
                        }
                    }
                    BinOp::Xor => {
                        if ls.is_list() {
                            ls
                        } else if rs.is_list() {
                            rs
                        } else {
                            LowerShape::Scalar
                        }
                    }
                    _ => LowerShape::Scalar,
                }
            }
            Expr::Tuple(xs) => match xs.as_slice() {
                [a, b] => LowerShape::Pair(
                    Box::new(self.infer_shape(&a.node, shapes, comp)),
                    Box::new(self.infer_shape(&b.node, shapes, comp)),
                ),
                [one] => self.infer_shape(&one.node, shapes, comp),
                _ => LowerShape::Scalar,
            },
            Expr::List(xs) => {
                let elem = xs
                    .first()
                    .map(|x| self.infer_shape(&x.node, shapes, comp))
                    .unwrap_or(LowerShape::Scalar);
                LowerShape::List(Box::new(elem), Some(xs.len() as u64))
            }
            Expr::Index { base, .. } => match self.infer_shape(&base.node, shapes, comp) {
                LowerShape::List(elem, _) => *elem,
                _ => LowerShape::Scalar,
            },
            Expr::ListComp { .. } => LowerShape::List(Box::new(LowerShape::Scalar), None),
            Expr::Call { callee, args, .. } => {
                if let Expr::Field { base, field } = &callee.node {
                    if field == "map" {
                        return self.infer_shape(&base.node, shapes, comp);
                    }
                    return LowerShape::Scalar;
                }
                if let Expr::Ident(name) = &callee.node {
                    match name.as_str() {
                        "bytes" => args
                            .first()
                            .map(|a| self.infer_shape(&a.value.node, shapes, comp))
                            .unwrap_or(LowerShape::Scalar),
                        "len" | "reversed" => LowerShape::Scalar,
                        "xor_bytes" => LowerShape::List(Box::new(LowerShape::Scalar), None),
                        "rotl" | "rotr" | "xor" => args
                            .first()
                            .map(|a| self.infer_shape(&a.value.node, shapes, comp))
                            .unwrap_or(LowerShape::Scalar),
                        _ => self
                            .helpers
                            .get(name)
                            .map(|h| h.ret_shape.clone())
                            .unwrap_or(LowerShape::Scalar),
                    }
                } else {
                    LowerShape::Scalar
                }
            }
            Expr::IfExpr { then_expr, .. } => self.infer_shape(&then_expr.node, shapes, comp),
            _ => LowerShape::Scalar,
        }
    }

    fn lower_ring_expr(
        &mut self,
        expr: &Expr,
        q: u64,
        env: &BTreeMap<String, CExpr>,
        shapes: &BTreeMap<String, LowerShape>,
        comp: &mut Option<CompState>,
    ) -> Result<CExpr, String> {
        match expr {
            Expr::Binary { op: BinOp::Mod, lhs, rhs }
                if eval_const_u128(&rhs.node) == Some(q as u128) =>
            {
                self.lower_ring_expr(&lhs.node, q, env, shapes, comp)
            }
            Expr::Binary { op: BinOp::Add, lhs, rhs } => {
                if eval_const_u128(&rhs.node) == Some(q as u128) {
                    return self.lower_ring_expr(&lhs.node, q, env, shapes, comp);
                }
                if eval_const_u128(&lhs.node) == Some(q as u128) {
                    return self.lower_ring_expr(&rhs.node, q, env, shapes, comp);
                }
                let l = self.lower_ring_expr(&lhs.node, q, env, shapes, comp)?;
                let r = self.lower_ring_expr(&rhs.node, q, env, shapes, comp)?;
                let (sa, sb) = sort_pair(strip_mod_q(l, q), strip_mod_q(r, q));
                Ok(CExpr::ModAdd(Box::new(sa), Box::new(sb), q))
            }
            Expr::Binary { op: BinOp::Sub, lhs, rhs } => {
                let l = self.lower_ring_expr(&lhs.node, q, env, shapes, comp)?;
                let r = self.lower_ring_expr(&rhs.node, q, env, shapes, comp)?;
                Ok(CExpr::ModSub(
                    Box::new(strip_mod_q(l, q)),
                    Box::new(strip_mod_q(r, q)),
                    q,
                ))
            }
            _ => self.lower_expr(expr, env, shapes, comp),
        }
    }

    fn lower_expr(
        &mut self,
        expr: &Expr,
        env: &BTreeMap<String, CExpr>,
        shapes: &BTreeMap<String, LowerShape>,
        comp: &mut Option<CompState>,
    ) -> Result<CExpr, String> {
        self.depth += 1;
        if self.depth > 128 {
            self.depth -= 1;
            return Err("expression lowering recursion depth exceeded".to_string());
        }
        let res = self.lower_expr_inner(expr, env, shapes, comp);
        self.depth -= 1;
        res
    }

    fn lower_expr_inner(
        &mut self,
        expr: &Expr,
        env: &BTreeMap<String, CExpr>,
        shapes: &BTreeMap<String, LowerShape>,
        comp: &mut Option<CompState>,
    ) -> Result<CExpr, String> {
        match expr {
            Expr::Int(n) => {
                if *n < 0 {
                    return Err(format!("negative integer literal {n} unsupported"));
                }
                Ok(CExpr::NatLit(*n as u64))
            }
            Expr::BigInt(raw) => {
                let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
                let n = if let Some(h) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
                    u64::from_str_radix(h, 16)
                } else if let Some(b) = cleaned.strip_prefix("0b").or_else(|| cleaned.strip_prefix("0B")) {
                    u64::from_str_radix(b, 2)
                } else {
                    cleaned.parse::<u64>()
                }
                .map_err(|e| format!("unsupported BigInt literal `{raw}`: {e}"))?;
                Ok(CExpr::NatLit(n))
            }
            Expr::Bool(b) => Ok(CExpr::BoolLit(*b)),
            Expr::Bits { raw, width: _ } => {
                let cleaned = raw.replace('_', "");
                let n = if let Some(h) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
                    u64::from_str_radix(h, 16)
                } else {
                    cleaned.parse::<u64>()
                }
                .map_err(|e| format!("unsupported Bits literal `{raw}`: {e}"))?;
                Ok(CExpr::NatLit(n))
            }
            Expr::HexBytes(bs) => {
                let mut out = CExpr::ListNil;
                for b in bs.iter().rev() {
                    out = CExpr::ListCons(Box::new(CExpr::NatLit(*b as u64)), Box::new(out));
                }
                Ok(out)
            }
            Expr::Ident(name) => env
                .get(name)
                .cloned()
                .ok_or_else(|| format!("unknown identifier `{name}` in Core correctness lowering")),
            Expr::Unary { op, expr } => match op {
                UnaryOp::Not => Ok(CExpr::BNot(Box::new(self.lower_expr(&expr.node, env, shapes, comp)?))),
                _ => Err(format!("unsupported unary op {op:?}")),
            },
            Expr::Binary { op, lhs, rhs } => {
                if matches!(op, BinOp::Mod) {
                    if let Some(q) = eval_const_u128(&rhs.node)
                        && q > 0
                        && q <= u64::MAX as u128
                    {
                        let lshape = self.infer_shape(&lhs.node, shapes, comp.as_ref());
                        if lshape.ring_mod() == Some(q as u64) {
                            return self.lower_ring_expr(&lhs.node, q as u64, env, shapes, comp);
                        }
                        let l = self.lower_expr(&lhs.node, env, shapes, comp)?;
                        let _r = self.lower_expr(&rhs.node, env, shapes, comp)?;
                        return Ok(normalize_mod(l, q as u64));
                    }
                }
                if matches!(op, BinOp::Add | BinOp::Sub) {
                    let ls = self.infer_shape(&lhs.node, shapes, comp.as_ref());
                    let rs = self.infer_shape(&rhs.node, shapes, comp.as_ref());
                    if let Some(q) = ls.ring_mod().or_else(|| rs.ring_mod()) {
                        return self.lower_ring_expr(expr, q, env, shapes, comp);
                    }
                }
                if matches!(op, BinOp::Xor) {
                    let ls = self.infer_shape(&lhs.node, shapes, comp.as_ref());
                    let rs = self.infer_shape(&rhs.node, shapes, comp.as_ref());
                    if ls.is_list() || rs.is_list() {
                        let l = self.lower_expr(&lhs.node, env, shapes, comp)?;
                        let r = self.lower_expr(&rhs.node, env, shapes, comp)?;
                        return Ok(CExpr::ZipMap {
                            var_a: "x".to_string(),
                            var_b: "y".to_string(),
                            list_a: Box::new(l),
                            list_b: Box::new(r),
                            body: Box::new(CExpr::Xor(
                                Box::new(CExpr::Var("x".to_string())),
                                Box::new(CExpr::Var("y".to_string())),
                            )),
                        });
                    }
                }
                let l = self.lower_expr(&lhs.node, env, shapes, comp)?;
                let r = self.lower_expr(&rhs.node, env, shapes, comp)?;
                match op {
                    BinOp::Add => Ok(CExpr::Add(Box::new(l), Box::new(r))),
                    BinOp::Sub => Ok(CExpr::Sub(Box::new(l), Box::new(r))),
                    BinOp::Mul => Ok(CExpr::Mul(Box::new(l), Box::new(r))),
                    BinOp::Mod => Ok(CExpr::Mod(Box::new(l), Box::new(r))),
                    BinOp::Xor => Ok(CExpr::Xor(Box::new(l), Box::new(r))),
                    BinOp::BitAnd => Ok(CExpr::BitAnd(Box::new(l), Box::new(r))),
                    BinOp::BitOr => Ok(CExpr::BitOr(Box::new(l), Box::new(r))),
                    BinOp::Shl => Ok(CExpr::Shl(Box::new(l), Box::new(r))),
                    BinOp::Shr => Ok(CExpr::Shr(Box::new(l), Box::new(r))),
                    BinOp::RotL => Ok(CExpr::Shl(Box::new(l), Box::new(r))),
                    BinOp::RotR => Ok(CExpr::Shr(Box::new(l), Box::new(r))),
                    BinOp::Eq => Ok(CExpr::Eq(Box::new(l), Box::new(r))),
                    BinOp::Ne => Ok(CExpr::BNot(Box::new(CExpr::Eq(Box::new(l), Box::new(r))))),
                    BinOp::Lt => Ok(CExpr::Lt(Box::new(l), Box::new(r))),
                    BinOp::Le => Ok(CExpr::Le(Box::new(l), Box::new(r))),
                    BinOp::Gt => Ok(CExpr::Lt(Box::new(r), Box::new(l))),
                    BinOp::Ge => Ok(CExpr::Le(Box::new(r), Box::new(l))),
                    BinOp::And => Ok(CExpr::BAnd(Box::new(l), Box::new(r))),
                    BinOp::Or => Ok(CExpr::BOr(Box::new(l), Box::new(r))),
                    _ => Err(format!("unsupported binary op {op:?}")),
                }
            }
            Expr::Card(inner) => Ok(CExpr::Len(Box::new(
                self.lower_expr(&inner.node, env, shapes, comp)?,
            ))),
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => Ok(CExpr::Ite(
                Box::new(self.lower_expr(&cond.node, env, shapes, comp)?),
                Box::new(self.lower_expr(&then_expr.node, env, shapes, comp)?),
                Box::new(self.lower_expr(&else_expr.node, env, shapes, comp)?),
            )),
            Expr::Tuple(xs) => match xs.as_slice() {
                [one] => self.lower_expr(&one.node, env, shapes, comp),
                [a, b] => Ok(CExpr::Pair(
                    Box::new(self.lower_expr(&a.node, env, shapes, comp)?),
                    Box::new(self.lower_expr(&b.node, env, shapes, comp)?),
                )),
                _ => Err("tuples with arity != 2 unsupported in Core correctness".to_string()),
            },
            Expr::List(xs) => {
                let mut out = CExpr::ListNil;
                for x in xs.iter().rev() {
                    out = CExpr::ListCons(
                        Box::new(self.lower_expr(&x.node, env, shapes, comp)?),
                        Box::new(out),
                    );
                }
                Ok(out)
            }
            Expr::Index { base, index } => {
                if let Some(cs) = comp.as_mut()
                    && let (Expr::Ident(b), Expr::Ident(idx)) = (&base.node, &index.node)
                    && *idx == cs.bound_var
                {
                    if *b == cs.msg_src {
                        cs.used_msg = true;
                        return Ok(CExpr::Var("x".to_string()));
                    }
                    if *b == cs.key_src {
                        cs.used_key = true;
                        return Ok(CExpr::Var("y".to_string()));
                    }
                }
                Ok(CExpr::Index(
                    Box::new(self.lower_expr(&base.node, env, shapes, comp)?),
                    Box::new(self.lower_expr(&index.node, env, shapes, comp)?),
                ))
            }
            Expr::ListComp {
                elem,
                var,
                iter,
                filter,
            } => {
                if filter.is_some() {
                    return Err("filtered list comprehensions unsupported in Core correctness".to_string());
                }
                let bound_name = match var {
                    Pattern::Ident(s) => s.clone(),
                    _ => return Err("destructuring list-comprehension binder unsupported".to_string()),
                };
                if let Expr::Ident(iter_name) = &iter.node {
                    let list_expr = env
                        .get(iter_name)
                        .cloned()
                        .ok_or_else(|| format!("unknown comprehension iterable `{iter_name}`"))?;
                    let elem_shape = match shapes.get(iter_name) {
                        Some(LowerShape::List(inner, _)) => (**inner).clone(),
                        _ => LowerShape::Scalar,
                    };
                    let mut env2 = env.clone();
                    env2.insert(bound_name.clone(), CExpr::Var("x".to_string()));
                    let mut shapes2 = shapes.clone();
                    shapes2.insert(bound_name.clone(), elem_shape);
                    let mut no_comp = None;
                    let body = self.lower_expr(&elem.node, &env2, &shapes2, &mut no_comp)?;
                    return Ok(CExpr::MapList {
                        var: "x".to_string(),
                        list: Box::new(list_expr),
                        body: Box::new(body),
                    });
                }
                if let Expr::Range {
                    start,
                    end,
                    inclusive: false,
                } = &iter.node
                    && matches!(start.node, Expr::Int(0))
                {
                    let base_src = match &end.node {
                        Expr::Card(inner) => match &inner.node {
                            Expr::Ident(s) => Some(s.clone()),
                            _ => None,
                        },
                        Expr::Call { callee, args, .. } => {
                            if let Expr::Ident(name) = &callee.node
                                && name == "len"
                                && args.len() == 1
                                && let Expr::Ident(s) = &args[0].value.node
                            {
                                Some(s.clone())
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(base) = base_src
                        && let Some(msg_var) = env.get(&base).cloned()
                    {
                        let key_src = self.key_src.clone().unwrap_or_default();
                        let mut cs = CompState {
                            bound_var: bound_name.clone(),
                            msg_src: base.clone(),
                            key_src,
                            used_msg: false,
                            used_key: false,
                        };
                        let mut env2 = env.clone();
                        env2.insert(bound_name.clone(), CExpr::Var("i".to_string()));
                        let mut shapes2 = shapes.clone();
                        shapes2.insert(bound_name.clone(), LowerShape::Scalar);
                        let mut comp_opt = Some(cs);
                        let body = self.lower_expr(&elem.node, &env2, &shapes2, &mut comp_opt)?;
                        cs = comp_opt.unwrap();
                        if cs.used_msg && cs.used_key {
                            let key_var = env
                                .get(&cs.key_src)
                                .cloned()
                                .ok_or_else(|| "key variable not found for zip comprehension".to_string())?;
                            return Ok(CExpr::ZipMap {
                                var_a: "x".to_string(),
                                var_b: "y".to_string(),
                                list_a: Box::new(msg_var),
                                list_b: Box::new(key_var),
                                body: Box::new(body),
                            });
                        }
                        if cs.used_msg {
                            return Ok(CExpr::MapList {
                                var: "x".to_string(),
                                list: Box::new(msg_var),
                                body: Box::new(body),
                            });
                        }
                        return Ok(CExpr::MapRange {
                            var: "i".to_string(),
                            bound: Box::new(CExpr::Len(Box::new(msg_var))),
                            body: Box::new(body),
                        });
                    }
                    let endv = self.lower_expr(&end.node, env, shapes, comp)?;
                    let mut env2 = env.clone();
                    env2.insert(bound_name.clone(), CExpr::Var("i".to_string()));
                    let mut shapes2 = shapes.clone();
                    shapes2.insert(bound_name, LowerShape::Scalar);
                    let mut no_comp = None;
                    let body = self.lower_expr(&elem.node, &env2, &shapes2, &mut no_comp)?;
                    return Ok(CExpr::MapRange {
                        var: "i".to_string(),
                        bound: Box::new(endv),
                        body: Box::new(body),
                    });
                }
                Err("unsupported list-comprehension shape in Core correctness lowering".to_string())
            }
            Expr::Call {
                callee,
                using,
                args,
            } => {
                if !using.is_empty() {
                    return Err("named `using` arguments unsupported".to_string());
                }
                if let Expr::Field { base, field } = &callee.node {
                    if field == "map" && args.len() == 1 && args[0].name.is_none() {
                        let base_shape = self.infer_shape(&base.node, shapes, comp.as_ref());
                        if !base_shape.is_list() {
                            return Err("`.map` receiver must be list-typed in Core correctness lowering".to_string());
                        }
                        let base_c = self.lower_expr(&base.node, env, shapes, comp)?;
                        let table = match &args[0].value.node {
                            Expr::Ident(sname) => self.sbox_tables.get(sname).cloned(),
                            Expr::Unary { op: UnaryOp::Inv, expr: inner } => match &inner.node {
                                Expr::Ident(sname) => self.sbox_inv_tables.get(sname).cloned(),
                                _ => None,
                            },
                            _ => None,
                        }
                        .ok_or_else(|| {
                            "`.map` inverse/forward table not available for derived kernel lowering".to_string()
                        })?;
                        return Ok(CExpr::MapList {
                            var: "x".to_string(),
                            list: Box::new(base_c),
                            body: Box::new(CExpr::Index(
                                Box::new(CExpr::NatList(table)),
                                Box::new(CExpr::Var("x".to_string())),
                            )),
                        });
                    }
                    return Err(format!("method/field call `.{field}` unsupported in Core correctness lowering"));
                }
                let Expr::Ident(name) = &callee.node else {
                    return Err("method/field calls unsupported in Core correctness lowering".to_string());
                };
                match name.as_str() {
                    "bytes" if args.len() == 1 => self.lower_expr(&args[0].value.node, env, shapes, comp),
                    "len" if args.len() == 1 => Ok(CExpr::Len(Box::new(
                        self.lower_expr(&args[0].value.node, env, shapes, comp)?,
                    ))),
                    "xor_bytes" if args.len() == 2 => {
                        let a = self.lower_expr(&args[0].value.node, env, shapes, comp)?;
                        let b = self.lower_expr(&args[1].value.node, env, shapes, comp)?;
                        Ok(CExpr::ZipMap {
                            var_a: "x".to_string(),
                            var_b: "y".to_string(),
                            list_a: Box::new(a),
                            list_b: Box::new(b),
                            body: Box::new(CExpr::Xor(
                                Box::new(CExpr::Var("x".to_string())),
                                Box::new(CExpr::Var("y".to_string())),
                            )),
                        })
                    }
                    "xor" if args.len() == 2 => {
                        let sh = self.infer_shape(&args[0].value.node, shapes, comp.as_ref());
                        let a = self.lower_expr(&args[0].value.node, env, shapes, comp)?;
                        let b = self.lower_expr(&args[1].value.node, env, shapes, comp)?;
                        if sh.is_list() {
                            Ok(CExpr::ZipMap {
                                var_a: "x".to_string(),
                                var_b: "y".to_string(),
                                list_a: Box::new(a),
                                list_b: Box::new(b),
                                body: Box::new(CExpr::Xor(
                                    Box::new(CExpr::Var("x".to_string())),
                                    Box::new(CExpr::Var("y".to_string())),
                                )),
                            })
                        } else {
                            Ok(CExpr::Xor(Box::new(a), Box::new(b)))
                        }
                    }
                    "rotl" | "rotr" if args.len() == 2 => {
                        let sh = self.infer_shape(&args[0].value.node, shapes, comp.as_ref());
                        if !sh.is_list() {
                            return Err(format!("scalar bit rotation `{name}` unsupported in Core correctness lowering"));
                        }
                        let list = self.lower_expr(&args[0].value.node, env, shapes, comp)?;
                        let amount = self.lower_expr(&args[1].value.node, env, shapes, comp)?;
                        Ok(CExpr::RotList {
                            left: name == "rotl",
                            list: Box::new(list),
                            amount: Box::new(amount),
                        })
                    }
                    _ => {
                        let Some(helper) = self.helpers.get(name).cloned() else {
                            return Err(format!("unsupported call `{name}` in Core correctness lowering"));
                        };
                        if args.len() != helper.params.len() {
                            return Err(format!(
                                "helper `{name}` expects {} args, got {}",
                                helper.params.len(),
                                args.len()
                            ));
                        }
                        let mut helper_env = BTreeMap::new();
                        let mut helper_shapes = helper.param_shapes.clone();
                        let bind_x = self.helper_bind_x && !helper.params.is_empty();
                        let mut first_value: Option<CExpr> = None;
                        for (idx, (p, a)) in helper.params.iter().zip(args.iter()).enumerate() {
                            if bind_x && idx == 0 {
                                let v = self.lower_expr(&a.value.node, env, shapes, comp)?;
                                helper_env.insert(p.clone(), CExpr::Var("__x".to_string()));
                                first_value = Some(v);
                                helper_shapes.insert(p.clone(), LowerShape::Scalar);
                            } else {
                                let v = self.lower_expr(&a.value.node, env, shapes, comp)?;
                                helper_env.insert(p.clone(), v);
                            }
                        }
                        let mut helper_pre: Option<CExpr> = None;
                        let mut no_comp = None;
                        let body = self.lower_block(&helper.body, helper_env, helper_shapes, &mut helper_pre, &mut no_comp)?;
                        if helper_pre.is_some() {
                            return Err(format!("helper `{name}` has unsupported verify/assert precondition"));
                        }
                        if let Some(v) = first_value {
                            Ok(CExpr::LetIn {
                                name: "__x".to_string(),
                                value: Box::new(v),
                                body: Box::new(body),
                            })
                        } else {
                            Ok(body)
                        }
                    }
                }
            }
            _ => Err(format!("unsupported expression in Core correctness lowering: {expr:?}")),
        }
    }

    fn lower_block(
        &mut self,
        stmts: &[Spanned<Stmt>],
        env: BTreeMap<String, CExpr>,
        shapes: BTreeMap<String, LowerShape>,
        pre: &mut Option<CExpr>,
        _comp: &mut Option<CompState>,
    ) -> Result<CExpr, String> {
        let Some((first, rest)) = stmts.split_first() else {
            return Err("function body has no return expression".to_string());
        };
        match &first.node {
            Stmt::Return(Some(e)) => self.lower_expr(&e.node, &env, &shapes, &mut None),
            Stmt::Return(None) => Err("return without expression unsupported".to_string()),
            Stmt::Assign {
                pattern: Pattern::Ident(name),
                value,
                ..
            } => {
                let v = self.lower_expr(&value.node, &env, &shapes, &mut None)?;
                let vshape = self.infer_shape(&value.node, &shapes, None);
                let mut env2 = env.clone();
                env2.insert(name.clone(), v);
                let mut shapes2 = shapes.clone();
                shapes2.insert(name.clone(), vshape);
                let mut no_comp = None;
                self.lower_block(rest, env2, shapes2, pre, &mut no_comp)
            }
            Stmt::Assign {
                pattern: Pattern::Tuple(ps),
                value,
                ..
            } if ps.len() == 2 => {
                let Pattern::Ident(a) = &ps[0] else {
                    return Err("destructuring assignment unsupported".to_string());
                };
                let Pattern::Ident(b) = &ps[1] else {
                    return Err("destructuring assignment unsupported".to_string());
                };
                let v = self.lower_expr(&value.node, &env, &shapes, &mut None)?;
                let vshape = self.infer_shape(&value.node, &shapes, None);
                let (va, vb) = match v {
                    CExpr::Pair(va, vb) => (*va, *vb),
                    other => (
                        CExpr::Fst(Box::new(other.clone())),
                        CExpr::Snd(Box::new(other)),
                    ),
                };
                let (sha, shb) = match vshape {
                    LowerShape::Pair(sa, sb) => (*sa, *sb),
                    _ => (LowerShape::Scalar, LowerShape::Scalar),
                };
                let mut env2 = env.clone();
                env2.insert(a.clone(), va);
                env2.insert(b.clone(), vb);
                let mut shapes2 = shapes.clone();
                shapes2.insert(a.clone(), sha);
                shapes2.insert(b.clone(), shb);
                let mut no_comp = None;
                self.lower_block(rest, env2, shapes2, pre, &mut no_comp)
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                let c = self.lower_expr(&cond.node, &env, &shapes, &mut None)?;
                *pre = Some(match pre.take() {
                    None => c,
                    Some(p) => CExpr::BAnd(Box::new(p), Box::new(c)),
                });
                let mut no_comp = None;
                self.lower_block(rest, env, shapes, pre, &mut no_comp)
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let c = self.lower_expr(&cond.node, &env, &shapes, &mut None)?;
                let mut pre_t = pre.clone();
                let mut no_comp = None;
                let t = self.lower_block(then_branch, env.clone(), shapes.clone(), &mut pre_t, &mut no_comp)?;
                let Some(eb) = else_branch else {
                    return Err("if without else unsupported in Core correctness".to_string());
                };
                let mut pre_e = pre.clone();
                let e = self.lower_block(eb, env.clone(), shapes, &mut pre_e, &mut no_comp)?;
                Ok(CExpr::Ite(Box::new(c), Box::new(t), Box::new(e)))
            }
            Stmt::Expr(e) => self.lower_expr(&e.node, &env, &shapes, &mut None),
            _ => Err(format!("unsupported statement in Core correctness: {:?}", first.node)),
        }
    }
}


fn is_nat_lit(expr: &CExpr, q: u64) -> bool {
    matches!(expr, CExpr::NatLit(n) if *n == q)
}

fn strip_mod_q(expr: CExpr, q: u64) -> CExpr {
    match expr {
        CExpr::Mod(inner, b) if is_nat_lit(&b, q) => strip_mod_q(*inner, q),
        other => other,
    }
}

fn expr_sort_key(e: &CExpr) -> String {
    match e {
        CExpr::Var(s) => s.clone(),
        CExpr::NatLit(n) => format!("~{n:020}"),
        _ => format!("{e:?}"),
    }
}

fn sort_pair(a: CExpr, b: CExpr) -> (CExpr, CExpr) {
    if expr_sort_key(&a) <= expr_sort_key(&b) {
        (a, b)
    } else {
        (b, a)
    }
}

fn normalize_mod(lhs: CExpr, q: u64) -> CExpr {
    match lhs {
        CExpr::Sub(x, y) => match *x {
            CExpr::Add(a, b) => {
                if is_nat_lit(&a, q) {
                    CExpr::ModSub(
                        Box::new(strip_mod_q(*b, q)),
                        Box::new(strip_mod_q(*y, q)),
                        q,
                    )
                } else if is_nat_lit(&b, q) {
                    CExpr::ModSub(
                        Box::new(strip_mod_q(*a, q)),
                        Box::new(strip_mod_q(*y, q)),
                        q,
                    )
                } else {
                    CExpr::Mod(
                        Box::new(CExpr::Sub(
                            Box::new(CExpr::Add(a, b)),
                            Box::new(*y),
                        )),
                        Box::new(CExpr::NatLit(q)),
                    )
                }
            }
            other => CExpr::Mod(
                Box::new(CExpr::Sub(Box::new(other), y)),
                Box::new(CExpr::NatLit(q)),
            ),
        },
        CExpr::Add(a, b) => {
            if let CExpr::Sub(ref qa, ref kb) = *a
                && is_nat_lit(qa, q)
            {
                return CExpr::ModSub(
                    Box::new(strip_mod_q(*b, q)),
                    Box::new(strip_mod_q((**kb).clone(), q)),
                    q,
                );
            }
            if let CExpr::Sub(ref qb, ref ka) = *b
                && is_nat_lit(qb, q)
            {
                return CExpr::ModSub(
                    Box::new(strip_mod_q(*a, q)),
                    Box::new(strip_mod_q((**ka).clone(), q)),
                    q,
                );
            }
            // `(x - y + q) % q` and `(q + (x - y)) % q` are modular subtraction
            // (`x` and `y` are ring elements; the explicit `+ q` keeps `x - y`
            // non-negative before the outer reduction).
            if let CExpr::Sub(ref x, ref y) = *a
                && is_nat_lit(&b, q)
            {
                return CExpr::ModSub(
                    Box::new(strip_mod_q((**x).clone(), q)),
                    Box::new(strip_mod_q((**y).clone(), q)),
                    q,
                );
            }
            if let CExpr::Sub(ref x, ref y) = *b
                && is_nat_lit(&a, q)
            {
                return CExpr::ModSub(
                    Box::new(strip_mod_q((**x).clone(), q)),
                    Box::new(strip_mod_q((**y).clone(), q)),
                    q,
                );
            }
            let (sa, sb) = sort_pair(strip_mod_q(*a, q), strip_mod_q(*b, q));
            CExpr::ModAdd(Box::new(sa), Box::new(sb), q)
        }
        other => CExpr::Mod(Box::new(other), Box::new(CExpr::NatLit(q))),
    }
}

fn find_scheme_body<'a>(
    items: &'a [Spanned<TopDecl>],
    module_path: &mut Vec<String>,
    qualified: &str,
) -> Option<&'a [Spanned<TopDecl>]> {
    for item in items {
        match &item.node {
            TopDecl::Module { name, body, .. } => {
                module_path.push(name.clone());
                if let Some(found) = find_scheme_body(body, module_path, qualified) {
                    return Some(found);
                }
                module_path.pop();
            }
            TopDecl::Scheme { name, body, .. } => {
                let q = if module_path.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", module_path.join("."))
                };
                if q == qualified {
                    return Some(body.as_slice());
                }
            }
            _ => {}
        }
    }
    None
}

fn collect_helpers(items: &[Spanned<TopDecl>], out: &mut BTreeMap<String, HelperFn>) {
    for item in items {
        match &item.node {
            TopDecl::Fn { name, params, ret, body, .. } => {
                let mut param_shapes = BTreeMap::new();
                for p in params {
                    let sh = p
                        .ty
                        .as_ref()
                        .map(shape_from_type_expr)
                        .unwrap_or(LowerShape::Scalar);
                    param_shapes.insert(p.name.clone(), sh);
                }
                let ret_shape = ret
                    .as_ref()
                    .map(shape_from_type_expr)
                    .unwrap_or(LowerShape::Scalar);
                out.insert(
                    name.clone(),
                    HelperFn {
                        params: params.iter().map(|p| p.name.clone()).collect(),
                        param_shapes,
                        ret_shape,
                        body: body.clone(),
                    },
                );
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Impl { body, .. } => collect_helpers(body, out),
            TopDecl::Assumption { games, .. } => collect_helpers(games, out),
            _ => {}
        }
    }
}

fn canon_to_domain(c: &CanonType) -> Result<CDomain, String> {
    match c {
        CanonType::Byte | CanonType::Bits(Some(8)) => Ok(CDomain::Nat(256)),
        CanonType::Bits(Some(w)) if *w > 0 && *w <= 63 => Ok(CDomain::Nat(1u64 << *w)),
        CanonType::Word(Some(w)) if *w > 0 && *w <= 63 => Ok(CDomain::Nat(1u64 << *w)),
        CanonType::Bool => Ok(CDomain::Bool),
        CanonType::ZMod(proofoven_ir::type_canon::ModSpec::Const(q))
        | CanonType::Field(proofoven_ir::type_canon::ModSpec::Const(q))
            if *q > 0 && *q <= u64::MAX as u128 =>
        {
            Ok(CDomain::Nat(*q as u64))
        }
        CanonType::Array(elem, Some(len)) => {
            let ed = canon_to_domain(elem)?;
            let len = u64::try_from(*len).map_err(|_| "array length overflow".to_string())?;
            Ok(CDomain::ListOf(Box::new(ed), Some(len)))
        }
        CanonType::Array(elem, None) => Ok(CDomain::ListOf(
            Box::new(canon_to_domain(elem)?),
            None,
        )),
        CanonType::Bytes => Ok(CDomain::ListOf(Box::new(CDomain::Nat(256)), None)),
        CanonType::Tuple(ts) => match ts.as_slice() {
            [one] => canon_to_domain(one),
            [a, b] => Ok(CDomain::Pair(
                Box::new(canon_to_domain(a)?),
                Box::new(canon_to_domain(b)?),
            )),
            _ => Err(format!("tuple domain `{c}` unsupported in Core correctness")),
        },
        CanonType::Int | CanonType::Nat | CanonType::Any => Ok(CDomain::AnyNat),
        CanonType::Bits(_) | CanonType::Word(_) => Ok(CDomain::AnyNat),
        other => Err(format!("type `{other}` has no supported Core correctness domain")),
    }
}

fn is_key_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    matches!(
        low.as_str(),
        "k" | "key" | "sym_key" | "secret_key" | "enc_key" | "sk"
    ) || low.ends_with("_key")
        || low.ends_with("key")
}

fn fn_decl<'a>(
    body: &'a [Spanned<TopDecl>],
    name: &str,
) -> Option<(Vec<String>, &'a [Spanned<Stmt>])> {
    body.iter().find_map(|d| match &d.node {
        TopDecl::Fn {
            name: fn_name,
            params,
            body: fn_body,
            ..
        } if fn_name == name => Some((
            params.iter().map(|p| p.name.clone()).collect(),
            fn_body.as_slice(),
        )),
        _ => None,
    })
}

fn method_role<'a>(scheme: &'a SchemeInfo, role: &str) -> Option<&'a proofoven_ir::schemes::SchemeMethodInfo> {
    scheme.methods.iter().find(|m| {
        m.role_key.as_deref() == Some(role)
            || proofoven_ir::schemes::canonical_method_role(&m.name) == Some(role)
    })
}

fn find_scheme_alias<'a>(
    body: &'a [Spanned<TopDecl>],
    name: &str,
) -> Option<&'a Spanned<Expr>> {
    body.iter().find_map(|d| match &d.node {
        TopDecl::SchemeAlias {
            name: alias_name,
            value,
            ..
        } if alias_name == name => Some(value),
        _ => None,
    })
}

fn find_fn_decl_full<'a>(
    body: &'a [Spanned<TopDecl>],
    name: &str,
) -> Option<FnDecl> {
    body.iter().find_map(|d| match &d.node {
        TopDecl::Fn {
            attrs,
            name: fn_name,
            params,
            ret,
            body: fn_body,
            ..
        } if fn_name == name => Some(FnDecl::from_top_decl(
            fn_name,
            attrs,
            params,
            ret.as_ref(),
            fn_body,
        )),
        _ => None,
    })
}

fn alias_inverse_target(value: &Expr) -> Option<String> {
    match value {
        Expr::Unary {
            op: UnaryOp::Inv,
            expr: inner,
        } => match &inner.node {
            Expr::Ident(n) => Some(n.clone()),
            _ => None,
        },
        Expr::Call { callee, args, .. } => {
            if matches!(&callee.node, Expr::Ident(n) if n == "inv")
                && args.len() == 1
                && args[0].name.is_none()
            {
                match &args[0].value.node {
                    Expr::Ident(n) => Some(n.clone()),
                    _ => None,
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

fn invert_sbox_table(table: &[u64]) -> Result<Vec<u64>, String> {
    if table.is_empty() || table.len() > 65_536 {
        return Err("sbox table length unsupported by derived kernel".to_string());
    }
    let n = table.len() as u64;
    let mut inv = vec![u64::MAX; table.len()];
    for (i, &v) in table.iter().enumerate() {
        if v >= n {
            return Err(format!("sbox table value {v} out of range {n}"));
        }
        if inv[v as usize] != u64::MAX {
            return Err("sbox table is not injective".to_string());
        }
        inv[v as usize] = i as u64;
    }
    Ok(inv)
}

fn lower_trace_expr(
    expr: &Spanned<Expr>,
    env: &BTreeMap<String, CExpr>,
    shapes: &BTreeMap<String, LowerShape>,
    helpers: &BTreeMap<String, HelperFn>,
    sbox_tables: &BTreeMap<String, Vec<u64>>,
    sbox_inv_tables: &BTreeMap<String, Vec<u64>>,
    key_src: Option<String>,
) -> Result<CExpr, String> {
    let mut lower = Lowerer {
        helpers: helpers.clone(),
        sbox_tables: sbox_tables.clone(),
        sbox_inv_tables: sbox_inv_tables.clone(),
        depth: 0,
        key_src,
        helper_bind_x: false,
    };
    let mut no_comp = None;
    lower.lower_expr(&expr.node, env, shapes, &mut no_comp)
}

fn convert_trace_rules(
    rules: &[TraceRule],
    env: &BTreeMap<String, CExpr>,
    shapes: &BTreeMap<String, LowerShape>,
    helpers: &BTreeMap<String, HelperFn>,
    sbox_tables: &BTreeMap<String, Vec<u64>>,
    sbox_inv_tables: &BTreeMap<String, Vec<u64>>,
    key_src: Option<String>,
) -> Result<Vec<DerivedRule>, String> {
    let mut out = Vec::with_capacity(rules.len());
    for rule in rules {
        out.push(convert_trace_rule(
            rule,
            env,
            shapes,
            helpers,
            sbox_tables,
            sbox_inv_tables,
            key_src.clone(),
        )?);
    }
    Ok(out)
}

fn convert_trace_rule(
    rule: &TraceRule,
    env: &BTreeMap<String, CExpr>,
    shapes: &BTreeMap<String, LowerShape>,
    helpers: &BTreeMap<String, HelperFn>,
    sbox_tables: &BTreeMap<String, Vec<u64>>,
    sbox_inv_tables: &BTreeMap<String, Vec<u64>>,
    key_src: Option<String>,
) -> Result<DerivedRule, String> {
    let lx = |e: &Spanned<Expr>,
              env: &BTreeMap<String, CExpr>,
              shapes: &BTreeMap<String, LowerShape>| {
        lower_trace_expr(
            e,
            env,
            shapes,
            helpers,
            sbox_tables,
            sbox_inv_tables,
            key_src.clone(),
        )
    };
    match rule {
        TraceRule::XorScalar { other } => Ok(DerivedRule::XorScalar {
            other: lx(other, env, shapes)?,
        }),
        TraceRule::XorList { other } => Ok(DerivedRule::XorList {
            other: lx(other, env, shapes)?,
        }),
        TraceRule::AddMod { q, other, lhs_data } => Ok(DerivedRule::AddMod {
            q: *q,
            other: lx(other, env, shapes)?,
            lhs_data: *lhs_data,
        }),
        TraceRule::SubMod { q, other, lhs_data } => Ok(DerivedRule::SubMod {
            q: *q,
            other: lx(other, env, shapes)?,
            lhs_data: *lhs_data,
        }),
        TraceRule::MapList { inner } => {
            if inner.len() != 1 {
                return Err(
                    "derived kernel supports single-step elementwise map wrappers only".to_string(),
                );
            }
            Ok(DerivedRule::MapList {
                inner: Box::new(convert_trace_rule(
                    &inner[0],
                    env,
                    shapes,
                    helpers,
                    sbox_tables,
                    sbox_inv_tables,
                    key_src,
                )?),
            })
        }
        TraceRule::MapIndex { .. } => Err(
            "index-dependent list comprehension inverse rule not yet supported by derived kernel"
                .to_string(),
        ),
        TraceRule::RotList { left, amount } => Ok(DerivedRule::RotList {
            left: *left,
            amount: lx(amount, env, shapes)?,
        }),
        TraceRule::RotBits { .. } => Err(
            "scalar bit-rotate inverse rule not yet supported by derived kernel".to_string(),
        ),
        TraceRule::ReverseList => Ok(DerivedRule::ReverseList),
        TraceRule::Permute { perm, inv } => Ok(DerivedRule::Permute {
            perm: perm.clone(),
            inv: inv.clone(),
        }),
        TraceRule::Sbox { table } => {
            let inv_table = invert_sbox_table(table)?;
            Ok(DerivedRule::Sbox {
                table: table.clone(),
                inv_table,
            })
        }
        TraceRule::Feistel { f, right_var } => {
            let mut fenv = env.clone();
            fenv.insert(right_var.clone(), CExpr::Var("__x".to_string()));
            let mut fshapes = shapes.clone();
            fshapes.insert(right_var.clone(), LowerShape::Scalar);
            let fexpr = lx(f, &fenv, &fshapes)?;
            Ok(DerivedRule::Feistel { f: fexpr })
        }
        TraceRule::SwapPair => Ok(DerivedRule::SwapPair),
        TraceRule::Loop { values, var, body } => {
            let mut lenv = env.clone();
            lenv.insert(var.clone(), CExpr::Var(var.clone()));
            let mut lshapes = shapes.clone();
            lshapes.insert(var.clone(), LowerShape::Scalar);
            let body_rules = convert_trace_rules(
                body,
                &lenv,
                &lshapes,
                helpers,
                sbox_tables,
                sbox_inv_tables,
                key_src,
            )?;
            Ok(DerivedRule::Loop {
                values: values.clone(),
                var: var.clone(),
                body: body_rules,
            })
        }
        TraceRule::Unsupported(reason) => Err(format!(
            "derived inverse step has no kernel lemma: {reason}"
        )),
    }
}

fn shapes_from_method_info(
    info: &proofoven_ir::schemes::SchemeMethodInfo,
) -> BTreeMap<String, LowerShape> {
    let mut out = BTreeMap::new();
    for p in &info.params {
        out.insert(p.name.clone(), shape_from_canon(&p.canon_ty));
    }
    out
}

fn shapes_from_fn_decl(decl: &FnDecl) -> BTreeMap<String, LowerShape> {
    let mut out = BTreeMap::new();
    for p in &decl.params {
        out.insert(
            p.name.clone(),
            p.ty.as_ref()
                .map(shape_from_type_expr)
                .unwrap_or(LowerShape::Scalar),
        );
    }
    out
}

fn sbox_table_maps(
    ctx: &proofoven_ir::invert::DeriveContext,
) -> (BTreeMap<String, Vec<u64>>, BTreeMap<String, Vec<u64>>) {
    let tables = ctx.sbox_tables.clone();
    let mut inv = BTreeMap::new();
    for (name, tbl) in &tables {
        if let Ok(it) = invert_sbox_table(tbl) {
            inv.insert(name.clone(), it);
        }
    }
    (tables, inv)
}

fn const_range_values(iter: &Spanned<Expr>) -> Result<Vec<u64>, String> {
    match &iter.node {
        Expr::Range { start, end, inclusive } => {
            let s = eval_const_u128(&start.node)
                .ok_or_else(|| "non-constant loop range start in Core lowering".to_string())?;
            let e = eval_const_u128(&end.node)
                .ok_or_else(|| "non-constant loop range end in Core lowering".to_string())?;
            let stop = if *inclusive { e + 1 } else { e };
            if stop < s || stop - s > 4096 {
                return Err("loop range is empty, reversed, or exceeds 4096 iterations".to_string());
            }
            Ok((s as u64..stop as u64).collect())
        }
        Expr::Call { callee, args, .. }
            if matches!(&callee.node, Expr::Ident(n) if n == "reversed")
                && args.len() == 1
                && args[0].name.is_none() =>
        {
            let mut vals = const_range_values(&args[0].value)?;
            vals.reverse();
            Ok(vals)
        }
        _ => Err("loop iterator must be a constant range or reversed constant range".to_string()),
    }
}

fn subst_expr_loop(e: &Spanned<Expr>, var: &str, val: i128) -> Spanned<Expr> {
    let span = e.span;
    let node = match &e.node {
        Expr::Ident(n) if n == var => Expr::Int(val),
        Expr::Unary { op, expr } => Expr::Unary {
            op: *op,
            expr: Box::new(subst_expr_loop(expr, var, val)),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(subst_expr_loop(lhs, var, val)),
            rhs: Box::new(subst_expr_loop(rhs, var, val)),
        },
        Expr::Call { callee, using, args } => Expr::Call {
            callee: Box::new(subst_expr_loop(callee, var, val)),
            using: using
                .iter()
                .map(|(k, v)| (k.clone(), subst_expr_loop(v, var, val)))
                .collect(),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: subst_expr_loop(&a.value, var, val),
                })
                .collect(),
        },
        Expr::Field { base, field } => Expr::Field {
            base: Box::new(subst_expr_loop(base, var, val)),
            field: field.clone(),
        },
        Expr::Index { base, index } => Expr::Index {
            base: Box::new(subst_expr_loop(base, var, val)),
            index: Box::new(subst_expr_loop(index, var, val)),
        },
        Expr::Slice { base, start, end } => Expr::Slice {
            base: Box::new(subst_expr_loop(base, var, val)),
            start: start.as_ref().map(|x| Box::new(subst_expr_loop(x, var, val))),
            end: end.as_ref().map(|x| Box::new(subst_expr_loop(x, var, val))),
        },
        Expr::Range { start, end, inclusive } => Expr::Range {
            start: Box::new(subst_expr_loop(start, var, val)),
            end: Box::new(subst_expr_loop(end, var, val)),
            inclusive: *inclusive,
        },
        Expr::Tuple(xs) => Expr::Tuple(xs.iter().map(|x| subst_expr_loop(x, var, val)).collect()),
        Expr::List(xs) => Expr::List(xs.iter().map(|x| subst_expr_loop(x, var, val)).collect()),
        Expr::Set(xs) => Expr::Set(xs.iter().map(|x| subst_expr_loop(x, var, val)).collect()),
        Expr::Map(xs) => Expr::Map(
            xs.iter()
                .map(|(k, v)| (subst_expr_loop(k, var, val), subst_expr_loop(v, var, val)))
                .collect(),
        ),
        Expr::ListComp { elem, var: pvar, iter, filter } => {
            let shadowed = matches!(pvar, Pattern::Ident(n) if n == var);
            Expr::ListComp {
                elem: Box::new(if shadowed {
                    (**elem).clone()
                } else {
                    subst_expr_loop(elem, var, val)
                }),
                var: pvar.clone(),
                iter: Box::new(subst_expr_loop(iter, var, val)),
                filter: if shadowed {
                    filter.clone()
                } else {
                    filter.as_ref().map(|f| Box::new(subst_expr_loop(f, var, val)))
                },
            }
        }
        Expr::SetComp { elem, var: pvar, iter, filter } => {
            let shadowed = matches!(pvar, Pattern::Ident(n) if n == var);
            Expr::SetComp {
                elem: Box::new(if shadowed {
                    (**elem).clone()
                } else {
                    subst_expr_loop(elem, var, val)
                }),
                var: pvar.clone(),
                iter: Box::new(subst_expr_loop(iter, var, val)),
                filter: if shadowed {
                    filter.clone()
                } else {
                    filter.as_ref().map(|f| Box::new(subst_expr_loop(f, var, val)))
                },
            }
        }
        Expr::InlineSample(x) => Expr::InlineSample(Box::new(subst_expr_loop(x, var, val))),
        Expr::Card(x) => Expr::Card(Box::new(subst_expr_loop(x, var, val))),
        Expr::IfExpr { cond, then_expr, else_expr } => Expr::IfExpr {
            cond: Box::new(subst_expr_loop(cond, var, val)),
            then_expr: Box::new(subst_expr_loop(then_expr, var, val)),
            else_expr: Box::new(subst_expr_loop(else_expr, var, val)),
        },
        _ => e.node.clone(),
    };
    Spanned::new(node, span)
}

fn subst_stmt_loop(s: &Spanned<Stmt>, var: &str, val: i128) -> Spanned<Stmt> {
    let span = s.span;
    let node = match &s.node {
        Stmt::Assign { pattern, ty, value } => Stmt::Assign {
            pattern: pattern.clone(),
            ty: ty.clone(),
            value: subst_expr_loop(value, var, val),
        },
        Stmt::Verify { cond, abort_msg } => Stmt::Verify {
            cond: subst_expr_loop(cond, var, val),
            abort_msg: abort_msg.clone(),
        },
        Stmt::Assert { cond, msg } => Stmt::Assert {
            cond: subst_expr_loop(cond, var, val),
            msg: msg.clone(),
        },
        Stmt::Return(Some(e)) => Stmt::Return(Some(subst_expr_loop(e, var, val))),
        Stmt::Expr(e) => Stmt::Expr(subst_expr_loop(e, var, val)),
        Stmt::If { cond, then_branch, else_branch } => Stmt::If {
            cond: subst_expr_loop(cond, var, val),
            then_branch: then_branch
                .iter()
                .map(|b| subst_stmt_loop(b, var, val))
                .collect(),
            else_branch: else_branch.as_ref().map(|eb| {
                eb.iter().map(|b| subst_stmt_loop(b, var, val)).collect()
            }),
        },
        Stmt::For { var: pvar, iter, body } => {
            let shadowed = matches!(pvar, Pattern::Ident(n) if n == var);
            Stmt::For {
                var: pvar.clone(),
                iter: subst_expr_loop(iter, var, val),
                body: if shadowed {
                    body.clone()
                } else {
                    body.iter().map(|b| subst_stmt_loop(b, var, val)).collect()
                },
            }
        }
        _ => s.node.clone(),
    };
    Spanned::new(node, span)
}

fn expand_for_stmts(stmts: &[Spanned<Stmt>]) -> Result<Vec<Spanned<Stmt>>, String> {
    let mut out = Vec::new();
    for st in stmts {
        match &st.node {
            Stmt::For { var, iter, body } => {
                let Pattern::Ident(name) = var else {
                    return Err("only identifier loop variables are supported in Core lowering".to_string());
                };
                let vals = const_range_values(iter)?;
                for v in vals {
                    let sub: Vec<Spanned<Stmt>> = body
                        .iter()
                        .map(|b| subst_stmt_loop(b, name, v as i128))
                        .collect();
                    out.extend(expand_for_stmts(&sub)?);
                }
            }
            _ => out.push(st.clone()),
        }
    }
    Ok(out)
}

fn lower_scheme_sym_with_trace(
    ir: &TypedIr,
    scheme: &SchemeInfo,
    kind: CCKind,
    override_steps: Option<&[TraceRule]>,
) -> Result<(CCScheme, Option<Vec<DerivedRule>>), String> {
    let mut path = Vec::new();
    let scheme_body = find_scheme_body(&ir.ast.items, &mut path, &scheme.qualified_name)
        .ok_or_else(|| format!("scheme `{}` AST body not found", scheme.qualified_name))?;
    let derive_ctx = context_from_source_file(&ir.ast);
    let mut helpers = BTreeMap::new();
    collect_helpers(&ir.ast.items, &mut helpers);
    let (sbox_tables, sbox_inv_tables) = sbox_table_maps(&derive_ctx);
    let (enc_role, dec_role) = match kind {
        CCKind::Codec => ("encode", "decode"),
        _ => ("encrypt", "decrypt"),
    };
    let enc_info = method_role(scheme, enc_role)
        .ok_or_else(|| format!("scheme `{}` has no {enc_role} method", scheme.name))?;
    let dec_info = method_role(scheme, dec_role)
        .ok_or_else(|| format!("scheme `{}` has no {dec_role} method", scheme.name))?;
    let (enc_ast_params, enc_body) = fn_decl(scheme_body, &enc_info.name)
        .ok_or_else(|| format!("{enc_role} method `{}` AST body not found", enc_info.name))?;
    let dec_ast_info = fn_decl(scheme_body, &dec_info.name);
    let is_codec = matches!(kind, CCKind::Codec);
    let roles = scheme.roles.as_ref();
    let mut key_name = roles.and_then(|r| r.key.clone());
    if key_name.is_none() {
        key_name = enc_ast_params.iter().find(|p| is_key_name(p)).cloned();
    }
    let key_name = if key_name.is_some() {
        key_name
    } else if is_codec && enc_ast_params.len() == 1 {
        None
    } else {
        Some(
            enc_ast_params
                .last()
                .cloned()
                .ok_or_else(|| format!("cannot infer key parameter for {enc_role}"))?,
        )
    };
    let msg_name = roles
        .and_then(|r| r.msg.clone())
        .or_else(|| {
            enc_ast_params
                .iter()
                .find(|p| key_name.as_deref() != Some(p.as_str()))
                .cloned()
        })
        .ok_or_else(|| format!("cannot infer message parameter for {enc_role}"))?;
    let alias_derivation = if dec_info.is_alias {
        let alias_expr = find_scheme_alias(scheme_body, &dec_info.name)
            .ok_or_else(|| format!("scheme alias `{}` AST not found", dec_info.name))?;
        let target_name = alias_inverse_target(&alias_expr.node).ok_or_else(|| {
            format!(
                "scheme alias `{}.{}` is not of the form `encrypt^-1`",
                scheme.qualified_name, dec_info.name
            )
        })?;
        if target_name != enc_info.name {
            return Err(format!(
                "scheme alias `{}.{}` inverts `{target_name}`, expected `{}`",
                scheme.qualified_name, dec_info.name, enc_info.name
            ));
        }
        let enc_fn = find_fn_decl_full(scheme_body, &enc_info.name)
            .ok_or_else(|| format!("{enc_role} method `{}` FnDecl not found", enc_info.name))?;
        let derived = derive_inverse_with_trace(&enc_fn, &msg_name, &derive_ctx).map_err(|e| {
            format!(
                "Tier C inverse derivation failed for `{}.{}`: {e}",
                scheme.qualified_name, enc_info.name
            )
        })?;
        if !derived.context_stmts.is_empty() {
            return Err(
                "derived inverse has context statements not yet supported by derived kernel proof"
                    .to_string(),
            );
        }
        Some(derived)
    } else {
        None
    };
    let dec_ast_params_owned: Vec<String> = if let Some(ref derived) = alias_derivation {
        derived.decl.params.iter().map(|p| p.name.clone()).collect()
    } else {
        dec_ast_info
            .as_ref()
            .map(|(ps, _)| ps.clone())
            .ok_or_else(|| format!("{dec_role} method `{}` AST body not found", dec_info.name))?
    };
    let dec_ast_params = &dec_ast_params_owned;
    let dec_body_opt = dec_ast_info.as_ref().map(|(_, b)| *b);
    let dec_key_name = match &key_name {
        Some(k) if dec_ast_params.contains(k) => Some(k.clone()),
        Some(_) => dec_ast_params
            .iter()
            .find(|p| is_key_name(p))
            .cloned(),
        None => None,
    };
    if key_name.is_some() && dec_key_name.is_none() {
        return Err(format!("cannot infer key parameter for {dec_role}"));
    }
    let ct_name = roles
        .and_then(|r| r.ct.first().cloned())
        .filter(|n| dec_ast_params.contains(n))
        .or_else(|| {
            dec_ast_params
                .iter()
                .find(|p| dec_key_name.as_deref() != Some(p.as_str()))
                .cloned()
        })
        .ok_or_else(|| format!("cannot infer ciphertext parameter for {dec_role}"))?;
    let key_info_param = key_name.as_ref().and_then(|k| {
        enc_info
            .params
            .iter()
            .find(|p| p.name == *k)
            .or_else(|| enc_info.params.first())
    });
    let msg_info_param = enc_info
        .params
        .iter()
        .find(|p| p.name == msg_name)
        .or_else(|| enc_info.params.last());
    let key_domain = if let Some(kg) = method_role(scheme, "keygen")
        && !matches!(kg.canon_ret, CanonType::Any)
    {
        canon_to_domain(&kg.canon_ret)?
    } else if let Some(p) = key_info_param {
        canon_to_domain(&p.canon_ty)?
    } else if key_name.is_none() {
        // Keyless Codec: single dummy key keeps the canonical two-parameter Core ABI.
        CDomain::Nat(1)
    } else {
        CDomain::AnyNat
    };
    let msg_domain = match msg_info_param {
        Some(p) => canon_to_domain(&p.canon_ty)?,
        None => CDomain::AnyNat,
    };
    let mut enc_env = BTreeMap::new();
    enc_env.insert(msg_name.clone(), CExpr::Var("m".to_string()));
    if let Some(ref k) = key_name {
        enc_env.insert(k.clone(), CExpr::Var("k".to_string()));
    }
    let mut dec_env = BTreeMap::new();
    dec_env.insert(ct_name.clone(), CExpr::Var("c".to_string()));
    if let Some(ref k) = dec_key_name {
        dec_env.insert(k.clone(), CExpr::Var("k".to_string()));
    }
    let key_src = key_name.clone();
    let enc_shapes = shapes_from_method_info(enc_info);
    if let Some(derived) = alias_derivation {
        let mut trace_env = BTreeMap::new();
        if let Some(ref k) = key_name {
            trace_env.insert(k.clone(), CExpr::Var("k".to_string()));
        }
        let steps_owned: Vec<TraceRule> = match override_steps {
            Some(steps) => steps.to_vec(),
            None => derived.steps.clone(),
        };
        let raw_rules = convert_trace_rules(
            &steps_owned,
            &trace_env,
            &enc_shapes,
            &helpers,
            &sbox_tables,
            &sbox_inv_tables,
            key_src.clone(),
        )?;
        let rules_inv = flatten_derived_rules(&raw_rules);

        // Certificate encrypt body is the real Lowerer lowering of the user's
        // encrypt AST body (not reconstructed from the trace).
        let enc_body_exp = expand_for_stmts(&enc_body)?;
        let mut no_comp = None;
        let mut enc_pre: Option<CExpr> = None;
        let mut enc_lower = Lowerer {
            helpers: helpers.clone(),
            sbox_tables: sbox_tables.clone(),
            sbox_inv_tables: sbox_inv_tables.clone(),
            depth: 0,
            key_src: key_src.clone(),
            helper_bind_x: true,
        };
        let enc_core = enc_lower.lower_block(
            &enc_body_exp,
            enc_env.clone(),
            enc_shapes.clone(),
            &mut enc_pre,
            &mut no_comp,
        )?;
        if enc_pre.is_some() {
            return Err(
                "derived encrypt lowering produced a precondition not supported by derived kernel proof"
                    .to_string(),
            );
        }

        // Certificate decrypt body is the Lowerer lowering of the derived FnDecl
        // body returned by derive_inverse_with_trace (the code actually executed).
        let dec_body_exp = expand_for_stmts(&derived.decl.body)?;
        let dec_shapes = shapes_from_fn_decl(&derived.decl);
        let mut no_comp2 = None;
        let mut dec_pre: Option<CExpr> = None;
        let mut dec_lower = Lowerer {
            helpers: helpers.clone(),
            sbox_tables: sbox_tables.clone(),
            sbox_inv_tables: sbox_inv_tables.clone(),
            depth: 0,
            key_src: key_src.clone(),
            helper_bind_x: true,
        };
        let dec_core = dec_lower.lower_block(
            &dec_body_exp,
            dec_env.clone(),
            dec_shapes,
            &mut dec_pre,
            &mut no_comp2,
        )?;
        if dec_pre.is_some() {
            return Err(
                "derived decrypt lowering produced a precondition not supported by derived kernel proof"
                    .to_string(),
            );
        }
        return Ok((
            CCScheme {
                scheme_name: scheme.qualified_name.clone(),
                kind,
                key_domain,
                msg_domain,
                encrypt: CCMethod {
                    params: vec!["m".to_string(), "k".to_string()],
                    body: enc_core,
                    precondition: enc_pre,
                },
                decrypt: CCMethod {
                    params: vec!["c".to_string(), "k".to_string()],
                    body: dec_core,
                    precondition: dec_pre,
                },
            },
            Some(rules_inv),
        ));
    }
    let dec_body = dec_body_opt
        .ok_or_else(|| format!("{dec_role} method `{}` AST body not found", dec_info.name))?;
    let enc_body_exp = expand_for_stmts(&enc_body)?;
    let mut no_comp = None;
    let mut enc_pre: Option<CExpr> = None;
    let mut enc_lower = Lowerer {
        helpers: helpers.clone(),
        sbox_tables: sbox_tables.clone(),
        sbox_inv_tables: sbox_inv_tables.clone(),
        depth: 0,
        key_src: key_src.clone(),
        helper_bind_x: true,
    };
    let enc_core = enc_lower.lower_block(
        &enc_body_exp,
        enc_env,
        enc_shapes,
        &mut enc_pre,
        &mut no_comp,
    )?;
    let dec_body_exp = expand_for_stmts(&dec_body)?;
    let dec_shapes = shapes_from_method_info(dec_info);
    let mut no_comp2 = None;
    let mut dec_pre: Option<CExpr> = None;
    let mut dec_lower = Lowerer {
        helpers,
        sbox_tables,
        sbox_inv_tables,
        depth: 0,
        key_src,
        helper_bind_x: true,
    };
    let dec_core = dec_lower.lower_block(
        &dec_body_exp,
        dec_env,
        dec_shapes,
        &mut dec_pre,
        &mut no_comp2,
    )?;
    Ok((
        CCScheme {
            scheme_name: scheme.qualified_name.clone(),
            kind,
            key_domain,
            msg_domain,
            encrypt: CCMethod {
                params: vec!["m".to_string(), "k".to_string()],
                body: enc_core,
                precondition: enc_pre,
            },
            decrypt: CCMethod {
                params: vec!["c".to_string(), "k".to_string()],
                body: dec_core,
                precondition: dec_pre,
            },
        },
        None,
    ))
}

fn find_mod_q(e: &CExpr) -> Option<u64> {
    match e {
        CExpr::ModAdd(_, _, q) | CExpr::ModSub(_, _, q) => Some(*q),
        CExpr::Add(a, b)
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
        | CExpr::Pair(a, b)
        | CExpr::ListCons(a, b)
        | CExpr::Index(a, b) => find_mod_q(a).or_else(|| find_mod_q(b)),
        CExpr::Fst(a) | CExpr::Snd(a) | CExpr::Len(a) | CExpr::BNot(a) => find_mod_q(a),
        CExpr::Ite(c, t, f) => find_mod_q(c).or_else(|| find_mod_q(t)).or_else(|| find_mod_q(f)),
        CExpr::LetIn { value, body, .. } => find_mod_q(value).or_else(|| find_mod_q(body)),
        CExpr::MapList { list, body, .. } | CExpr::MapRange { bound: list, body, .. } => {
            find_mod_q(list).or_else(|| find_mod_q(body))
        }
        CExpr::ZipMap { list_a, list_b, body, .. } => find_mod_q(list_a)
            .or_else(|| find_mod_q(list_b))
            .or_else(|| find_mod_q(body)),
        _ => None,
    }
}

fn has_xor_body(e: &CExpr) -> bool {
    match e {
        CExpr::MapList { body, .. } | CExpr::ZipMap { body, .. } => {
            matches!(body.as_ref(), CExpr::Xor(_, _))
        }
        _ => matches!(e, CExpr::Xor(_, _)),
    }
}

fn infer_proof_method(core: &CCScheme) -> CorrectProof {
    if correct_domains_within_exhaustive_budget(core) {
        return CorrectProof::Exhaustive;
    }
    let key_scalar_nat = matches!(core.key_domain, CDomain::Nat(_) | CDomain::AnyNat);
    let msg_scalar_nat = matches!(core.msg_domain, CDomain::Nat(_) | CDomain::AnyNat);
    if key_scalar_nat && msg_scalar_nat {
        if let Some(q) = find_mod_q(&core.encrypt.body).or_else(|| find_mod_q(&core.decrypt.body)) {
            return CorrectProof::AddModScalar(q);
        }
        return CorrectProof::XorScalar;
    }
    if key_scalar_nat {
        match core.encrypt.body {
            CExpr::MapList { ref body, .. } => {
                if let CExpr::ModAdd(_, _, q) | CExpr::ModSub(_, _, q) = body.as_ref() {
                    return CorrectProof::AddModListScalarKey(*q);
                }
                return CorrectProof::XorListScalarKey;
            }
            _ => {}
        }
    }
    if let CExpr::ZipMap { ref body, .. } = core.encrypt.body {
        if let CExpr::ModAdd(_, _, q) | CExpr::ModSub(_, _, q) = body.as_ref() {
            return CorrectProof::AddModZipKey(*q);
        }
        if matches!(body.as_ref(), CExpr::Xor(_, _)) {
            return CorrectProof::XorZipKey;
        }
    }
    if let Some(q) = find_mod_q(&core.encrypt.body) {
        if matches!(core.key_domain, CDomain::ListOf(_, Some(_))) {
            return CorrectProof::AddModZipKey(q);
        }
        return CorrectProof::AddModListScalarKey(q);
    }
    if has_xor_body(&core.encrypt.body) {
        match core.key_domain {
            CDomain::ListOf(_, Some(_)) => return CorrectProof::XorZipKey,
            _ => return CorrectProof::XorListScalarKey,
        }
    }
    CorrectProof::Exhaustive
}

pub fn kind_to_cc(kind: SchemeKind) -> Option<CCKind> {
    match kind {
        SchemeKind::SymEnc => Some(CCKind::SymEnc),
        SchemeKind::BlockCipher => Some(CCKind::BlockCipher),
        SchemeKind::Codec => Some(CCKind::Codec),
        _ => None,
    }
}

pub fn synthesize_correct_v3_for_scheme(
    ir: &TypedIr,
    scheme: &SchemeInfo,
) -> Result<CorrectV3Outcome, String> {
    synthesize_correct_v3_for_scheme_with_trace_override(ir, scheme, None)
}

fn synthesize_correct_v3_for_scheme_with_trace_override(
    ir: &TypedIr,
    scheme: &SchemeInfo,
    override_steps: Option<&[TraceRule]>,
) -> Result<CorrectV3Outcome, String> {
    let kind = scheme.effective_kind.or_else(|| scheme.declared_kinds.first().copied());
    let Some(kind) = kind else {
        return Err(format!("scheme `{}` has unknown kind", scheme.name));
    };
    let Some(cc_kind) = kind_to_cc(kind) else {
        return Err(format!(
            "scheme `{}` kind `{kind}` has no supported concrete Core correctness domain yet",
            scheme.name
        ));
    };
    let (core, derived_rules) =
        lower_scheme_sym_with_trace(ir, scheme, cc_kind, override_steps)?;
    let proof = if let Some(rules) = derived_rules {
        CorrectProof::Derived { rules }
    } else {
        infer_proof_method(&core)
    };
    let theorem_name = format!("{}_correct", scheme.name);
    let mut cert = ProofCertificateV3Correct {
        schema_version: CORE_V3_CORRECT_SCHEMA_VERSION,
        kind: CORE_V3_CORRECT_KIND.to_string(),
        theorem_name: theorem_name.clone(),
        scheme_name: core.scheme_name.clone(),
        scheme_kind: kind.name().to_string(),
        core_blake3: String::new(),
        core: core.clone(),
        proof: proof.clone(),
    };
    cert.seal_core_blake3();
    let digest = cert.core_blake3.clone();
    let trusted_base = vec![
        format!("Lean 4 kernel (ProofOven.Kernel.CoreV3Correct; proof={})", proof.kind_label()),
        format!(".oven -> CoreV3Correct lowering (blake3:{digest})"),
    ];
    let check = check_correct_cert_v3(&cert);
    if !check.accepted {
        let reason = check
            .error
            .clone()
            .unwrap_or_else(|| "proofoven-certcheck rejected correctness certificate".to_string());
        return Ok(CorrectV3Outcome {
            scheme_name: scheme.qualified_name.clone(),
            theorem_name,
            certificate: Some(cert),
            check: Some(check),
            rust_accepted: false,
            failure_reason: Some(reason),
            proved_statement: None,
            trusted_base,
            counterexample_summary: Some(format!(
                "small-instance/structural correctness counterexample in scheme `{}` ({})",
                scheme.name,
                proof.kind_label()
            )),
        });
    }
    let proved = format!(
        "∀ k ∈ keyDomain, ∀ m ∈ msgDomain: decrypt(k, encrypt(k, m)) = m  [scheme `{}`, obligation `{}`, proof={}, core_blake3={}]",
        scheme.qualified_name,
        theorem_name,
        proof.kind_label(),
        digest
    );
    Ok(CorrectV3Outcome {
        scheme_name: scheme.qualified_name.clone(),
        theorem_name,
        certificate: Some(cert),
        check: Some(check),
        rust_accepted: true,
        failure_reason: None,
        proved_statement: Some(proved),
        trusted_base,
        counterexample_summary: None,
    })
}

pub fn certify_correct_v3_with_lean(
    cert: &ProofCertificateV3Correct,
    lean_root: Option<&Path>,
) -> LeanCorrectV3Result {
    let lean_source = emit_lean_v3_correct_module(cert);
    let expected = sanitize_lean_ident(&cert.theorem_name);
    let tmp_prefix = format!("v3_correct_{expected}");
    let res: crate::certcheck_v3_bridge::LeanV3CertResult = run_and_audit_lean_v3(
        lean_source,
        lean_root,
        &tmp_prefix,
        &expected,
    );
    LeanCorrectV3Result {
        accepted: res.accepted,
        elapsed_ms: res.elapsed_ms,
        axioms: res.axioms,
        forbidden_axioms: res.forbidden_axioms,
        lean_source: res.lean_source,
        stdout: res.stdout,
        stderr: res.stderr,
        error: res.error,
    }
}

pub fn synthesize_correct_v3_for_ir(ir: &TypedIr) -> Vec<(String, Result<CorrectV3Outcome, String>)> {
    let mut out = Vec::new();
    for scheme in &ir.schemes {
        let kind = scheme.effective_kind.or_else(|| scheme.declared_kinds.first().copied());
        if !matches!(
            kind,
            Some(SchemeKind::SymEnc | SchemeKind::BlockCipher | SchemeKind::Codec)
        ) {
            continue;
        }
        let res = synthesize_correct_v3_for_scheme(ir, scheme);
        out.push((scheme.qualified_name.clone(), res));
    }
    out
}



#[cfg(test)]
mod trace_injection_unit_tests {
    use super::*;

    #[test]
    fn injected_trace_omitting_and_wrong_encrypt_bodies_rejected() {
        let path = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../../tests/phase11_wave7/derived/derived_caesar.oven");
        let src = std::fs::read_to_string(&path).expect("read derived caesar fixture");
        let ast = proofoven_syntax::parse(&src).expect("parse fixture");
        let ir = proofoven_ir::lower_and_check(ast).ir;
        let scheme = ir
            .schemes
            .iter()
            .find(|s| s.name == "DerivedCaesar")
            .expect("DerivedCaesar scheme");
        let mut path_items = Vec::new();
        let scheme_body = find_scheme_body(&ir.ast.items, &mut path_items, &scheme.qualified_name)
            .expect("scheme body");
        let enc_fn = find_fn_decl_full(scheme_body, "encrypt").expect("encrypt FnDecl");
        let ctx = context_from_source_file(&ir.ast);
        let derived = derive_inverse_with_trace(&enc_fn, "pt", &ctx).expect("derive trace");
        assert!(!derived.steps.is_empty());

        let honest = synthesize_correct_v3_for_scheme_with_trace_override(&ir, scheme, None)
            .expect("honest lowering");
        assert!(honest.rust_accepted, "{:?}", honest.failure_reason);

        // Inject a trace that omits a real encrypt step while keeping the real
        // Lowerer-produced encrypt/decrypt bodies in the certificate.
        let mut truncated = derived.steps.clone();
        truncated.pop();
        let outcome = synthesize_correct_v3_for_scheme_with_trace_override(
            &ir,
            scheme,
            Some(&truncated),
        )
        .expect("lowering with injected trace");
        assert!(
            !outcome.rust_accepted,
            "trace omitting a real encrypt step must be rejected against real bodies"
        );
        assert!(outcome.failure_reason.is_some());
        let lean_root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../../lean");
        let cert = outcome.certificate.as_ref().expect("injected-trace cert");
        let lean = certify_correct_v3_with_lean(cert, Some(&lean_root));
        assert!(
            !lean.accepted,
            "live Lean accepted a certificate built from a trace omitting a real step\nsource:\n{}",
            lean.lean_source
        );
    }
}
