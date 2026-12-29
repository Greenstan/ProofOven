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
    sanitize_lean_ident, CCMethod, CCScheme, CCKind, CDomain, CExpr, CertCheckResultV3Correct,
    CorrectProof, ProofCertificateV3Correct, CORE_V3_CORRECT_KIND, CORE_V3_CORRECT_SCHEMA_VERSION,
};
use proofoven_ir::schemes::{SchemeInfo, SchemeKind};
use proofoven_ir::type_canon::{eval_const_u128, CanonType};
use proofoven_ir::TypedIr;
use proofoven_syntax::{
    BinOp, Expr, Pattern, Spanned, Stmt, TopDecl, UnaryOp,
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

#[derive(Clone)]
struct HelperFn {
    params: Vec<String>,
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
    counter: u32,
    depth: u32,
    key_src: Option<String>,
}

impl Lowerer {
    fn fresh(&mut self, base: &str) -> String {
        self.counter += 1;
        format!("__loc{}_{}", self.counter, base)
    }

    fn lower_expr(
        &mut self,
        expr: &Expr,
        env: &BTreeMap<String, CExpr>,
        comp: &mut Option<CompState>,
    ) -> Result<CExpr, String> {
        self.depth += 1;
        if self.depth > 128 {
            self.depth -= 1;
            return Err("expression lowering recursion depth exceeded".to_string());
        }
        let res = self.lower_expr_inner(expr, env, comp);
        self.depth -= 1;
        res
    }

    fn lower_expr_inner(
        &mut self,
        expr: &Expr,
        env: &BTreeMap<String, CExpr>,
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
                UnaryOp::Not => Ok(CExpr::BNot(Box::new(self.lower_expr(&expr.node, env, comp)?))),
                _ => Err(format!("unsupported unary op {op:?}")),
            },
            Expr::Binary { op, lhs, rhs } => {
                let l = self.lower_expr(&lhs.node, env, comp)?;
                let r = self.lower_expr(&rhs.node, env, comp)?;
                match op {
                    BinOp::Add => Ok(CExpr::Add(Box::new(l), Box::new(r))),
                    BinOp::Sub => Ok(CExpr::Sub(Box::new(l), Box::new(r))),
                    BinOp::Mul => Ok(CExpr::Mul(Box::new(l), Box::new(r))),
                    BinOp::Mod => {
                        if let Some(qv) = eval_const_u128(&rhs.node)
                            && qv > 0
                            && qv <= u64::MAX as u128
                        {
                            Ok(normalize_mod(l, qv as u64))
                        } else {
                            Ok(CExpr::Mod(Box::new(l), Box::new(r)))
                        }
                    }
                    BinOp::Xor => Ok(CExpr::Xor(Box::new(l), Box::new(r))),
                    BinOp::BitAnd => Ok(CExpr::BitAnd(Box::new(l), Box::new(r))),
                    BinOp::BitOr => Ok(CExpr::BitOr(Box::new(l), Box::new(r))),
                    BinOp::Shl => Ok(CExpr::Shl(Box::new(l), Box::new(r))),
                    BinOp::Shr => Ok(CExpr::Shr(Box::new(l), Box::new(r))),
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
                self.lower_expr(&inner.node, env, comp)?,
            ))),
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => Ok(CExpr::Ite(
                Box::new(self.lower_expr(&cond.node, env, comp)?),
                Box::new(self.lower_expr(&then_expr.node, env, comp)?),
                Box::new(self.lower_expr(&else_expr.node, env, comp)?),
            )),
            Expr::Tuple(xs) => match xs.as_slice() {
                [one] => self.lower_expr(&one.node, env, comp),
                [a, b] => Ok(CExpr::Pair(
                    Box::new(self.lower_expr(&a.node, env, comp)?),
                    Box::new(self.lower_expr(&b.node, env, comp)?),
                )),
                _ => Err("tuples with arity != 2 unsupported in Core correctness".to_string()),
            },
            Expr::List(xs) => {
                let mut out = CExpr::ListNil;
                for x in xs.iter().rev() {
                    out = CExpr::ListCons(
                        Box::new(self.lower_expr(&x.node, env, comp)?),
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
                    Box::new(self.lower_expr(&base.node, env, comp)?),
                    Box::new(self.lower_expr(&index.node, env, comp)?),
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
                    let mut env2 = env.clone();
                    env2.insert(bound_name.clone(), CExpr::Var("x".to_string()));
                    let mut no_comp = None;
                    let body = self.lower_expr(&elem.node, &env2, &mut no_comp)?;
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
                        let mut comp_opt = Some(cs);
                        let body = self.lower_expr(&elem.node, &env2, &mut comp_opt)?;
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
                    let endv = self.lower_expr(&end.node, env, comp)?;
                    let mut env2 = env.clone();
                    env2.insert(bound_name, CExpr::Var("i".to_string()));
                    let mut no_comp = None;
                    let body = self.lower_expr(&elem.node, &env2, &mut no_comp)?;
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
                let Expr::Ident(name) = &callee.node else {
                    return Err("method/field calls unsupported in Core correctness lowering".to_string());
                };
                match name.as_str() {
                    "bytes" if args.len() == 1 => self.lower_expr(&args[0].value.node, env, comp),
                    "len" if args.len() == 1 => Ok(CExpr::Len(Box::new(
                        self.lower_expr(&args[0].value.node, env, comp)?,
                    ))),
                    "xor_bytes" if args.len() == 2 => {
                        let a = self.lower_expr(&args[0].value.node, env, comp)?;
                        let b = self.lower_expr(&args[1].value.node, env, comp)?;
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
                        for (p, a) in helper.params.iter().zip(args.iter()) {
                            let v = self.lower_expr(&a.value.node, env, comp)?;
                            helper_env.insert(p.clone(), v);
                        }
                        let mut helper_pre: Option<CExpr> = None;
                        let mut no_comp = None;
                        let body = self.lower_block(&helper.body, helper_env, &mut helper_pre, &mut no_comp)?;
                        if helper_pre.is_some() {
                            return Err(format!("helper `{name}` has unsupported verify/assert precondition"));
                        }
                        Ok(body)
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
        pre: &mut Option<CExpr>,
        _comp: &mut Option<CompState>,
    ) -> Result<CExpr, String> {
        let Some((first, rest)) = stmts.split_first() else {
            return Err("function body has no return expression".to_string());
        };
        match &first.node {
            Stmt::Return(Some(e)) => self.lower_expr(&e.node, &env, &mut None),
            Stmt::Return(None) => Err("return without expression unsupported".to_string()),
            Stmt::Assign {
                pattern: Pattern::Ident(name),
                value,
                ..
            } => {
                let v = self.lower_expr(&value.node, &env, &mut None)?;
                let fresh = self.fresh(name);
                let mut env2 = env.clone();
                env2.insert(name.clone(), CExpr::Var(fresh.clone()));
                let mut no_comp = None;
                let body = self.lower_block(rest, env2, pre, &mut no_comp)?;
                Ok(CExpr::LetIn {
                    name: fresh,
                    value: Box::new(v),
                    body: Box::new(body),
                })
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
                let v = self.lower_expr(&value.node, &env, &mut None)?;
                let ft = self.fresh("tuple");
                let fa = self.fresh(a);
                let fb = self.fresh(b);
                let mut env1 = env.clone();
                env1.insert(a.clone(), CExpr::Var(fa.clone()));
                let mut env2 = env1.clone();
                env2.insert(b.clone(), CExpr::Var(fb.clone()));
                let mut no_comp = None;
                let body = self.lower_block(rest, env2, pre, &mut no_comp)?;
                let inner_b = CExpr::LetIn {
                    name: fb,
                    value: Box::new(CExpr::Snd(Box::new(CExpr::Var(ft.clone())))),
                    body: Box::new(body),
                };
                let inner_a = CExpr::LetIn {
                    name: fa,
                    value: Box::new(CExpr::Fst(Box::new(CExpr::Var(ft.clone())))),
                    body: Box::new(inner_b),
                };
                Ok(CExpr::LetIn {
                    name: ft,
                    value: Box::new(v),
                    body: Box::new(inner_a),
                })
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                let c = self.lower_expr(&cond.node, &env, &mut None)?;
                *pre = Some(match pre.take() {
                    None => c,
                    Some(p) => CExpr::BAnd(Box::new(p), Box::new(c)),
                });
                let mut no_comp = None;
                self.lower_block(rest, env, pre, &mut no_comp)
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let c = self.lower_expr(&cond.node, &env, &mut None)?;
                let mut pre_t = pre.clone();
                let mut no_comp = None;
                let t = self.lower_block(then_branch, env.clone(), &mut pre_t, &mut no_comp)?;
                let Some(eb) = else_branch else {
                    return Err("if without else unsupported in Core correctness".to_string());
                };
                let mut pre_e = pre.clone();
                let e = self.lower_block(eb, env.clone(), &mut pre_e, &mut no_comp)?;
                Ok(CExpr::Ite(Box::new(c), Box::new(t), Box::new(e)))
            }
            Stmt::Expr(e) => self.lower_expr(&e.node, &env, &mut None),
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
            TopDecl::Fn { name, params, body, .. } => {
                out.insert(
                    name.clone(),
                    HelperFn {
                        params: params.iter().map(|p| p.name.clone()).collect(),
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

fn lower_scheme_sym(
    ir: &TypedIr,
    scheme: &SchemeInfo,
    kind: CCKind,
) -> Result<CCScheme, String> {
    let mut path = Vec::new();
    let scheme_body = find_scheme_body(&ir.ast.items, &mut path, &scheme.qualified_name)
        .ok_or_else(|| format!("scheme `{}` AST body not found", scheme.qualified_name))?;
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
    let (dec_ast_params, dec_body) = fn_decl(scheme_body, &dec_info.name)
        .ok_or_else(|| format!("{dec_role} method `{}` AST body not found", dec_info.name))?;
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
    let mut helpers = BTreeMap::new();
    collect_helpers(&ir.ast.items, &mut helpers);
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
    let mut no_comp = None;
    let mut enc_pre: Option<CExpr> = None;
    let mut enc_lower = Lowerer {
        helpers: helpers.clone(),
        counter: 0,
        depth: 0,
        key_src: key_src.clone(),
    };
    let enc_core = enc_lower.lower_block(&enc_body, enc_env, &mut enc_pre, &mut no_comp)?;
    let mut no_comp2 = None;
    let mut dec_pre: Option<CExpr> = None;
    let mut dec_lower = Lowerer {
        helpers,
        counter: 1000,
        depth: 0,
        key_src,
    };
    let dec_core = dec_lower.lower_block(&dec_body, dec_env, &mut dec_pre, &mut no_comp2)?;
    Ok(CCScheme {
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
    })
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
    let core = lower_scheme_sym(ir, scheme, cc_kind)?;
    let proof = infer_proof_method(&core);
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

