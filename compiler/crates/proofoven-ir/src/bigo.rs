use num_bigint::BigInt;
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::DiagnosticEnvelope;
use crate::lower::{callee_base_name, collect_all_top_decls, format_expr};
use crate::types::{BigOEstimate, TypedIr};

/// Maximum allowed range length (`end - start` for half-open `..`, or `end - start + 1`
/// for inclusive `..=`) for a `big_o(..., vary = (n: start..end))` range, and maximum
/// number of elements in a `vary` sample list.
pub const MAX_VARY_SPAN: i128 = 10_000;

/// Maximum allowed individual sample value passed to `big_o(..., vary = ...)`
/// (range endpoints, explicit sample-list elements, and runtime probe sizes).
pub const MAX_BIGO_INPUT_VALUE: i128 = 65_536;

/// Validate constant bounds on a `big_o(..., vary = (n: start..end))` range.
///
/// Rejects reversed ranges (`start > end`) and spans exceeding [`MAX_VARY_SPAN`]
/// (including large `BigInt` literals and oversized exponentiations like `2^1000000`).
pub fn validate_bigo_vary_range(
    vname: &str,
    start: &Expr,
    end: &Expr,
    inclusive: bool,
) -> Option<String> {
    let s = match eval_const_bigint(start) {
        ConstBigInt::Value(v) => v,
        ConstBigInt::Overflow => {
            return Some(format!(
                "big_o `vary` entry `{vname}` range `{}`..`{}` exceeds the maximum allowed span of {MAX_VARY_SPAN}",
                format_expr(start),
                format_expr(end),
            ));
        }
        ConstBigInt::Dynamic => return None,
    };
    let e = match eval_const_bigint(end) {
        ConstBigInt::Value(v) => v,
        ConstBigInt::Overflow => {
            return Some(format!(
                "big_o `vary` entry `{vname}` range `{}`..`{}` exceeds the maximum allowed span of {MAX_VARY_SPAN}",
                format_expr(start),
                format_expr(end),
            ));
        }
        ConstBigInt::Dynamic => return None,
    };
    if s > e {
        let sep = if inclusive { "..=" } else { ".." };
        return Some(format!(
            "big_o `vary` entry `{vname}` has reversed range `{s}{sep}{e}` (start must be <= end)"
        ));
    }
    let max_v = BigInt::from(MAX_BIGO_INPUT_VALUE);
    let min_v = -&max_v;
    if s < min_v || s > max_v || e < min_v || e > max_v {
        let sep = if inclusive { "..=" } else { ".." };
        return Some(format!(
            "big_o `vary` entry `{vname}` range `{s}{sep}{e}` exceeds the maximum allowed input value of {MAX_BIGO_INPUT_VALUE}"
        ));
    }
    let extra = if inclusive {
        BigInt::from(1)
    } else {
        BigInt::from(0)
    };
    let span = &e - &s + extra;
    if span > BigInt::from(MAX_VARY_SPAN) {
        let sep = if inclusive { "..=" } else { ".." };
        return Some(format!(
            "big_o `vary` entry `{vname}` range `{s}{sep}{e}` spans {span} values, exceeding the maximum allowed span of {MAX_VARY_SPAN}"
        ));
    }
    None
}

enum ConstBigInt {
    Value(BigInt),
    Overflow,
    Dynamic,
}

fn eval_const_bigint(expr: &Expr) -> ConstBigInt {
    const MAX_CONST_POW_EXP: u32 = 128;
    const MAX_CONST_POW_BITS: u64 = 256;

    match expr {
        Expr::Int(n) => ConstBigInt::Value(BigInt::from(*n)),
        Expr::BigInt(raw) => match parse_bigint_literal(raw) {
            Some(v) => ConstBigInt::Value(v),
            None => ConstBigInt::Dynamic,
        },
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => match eval_const_bigint(&inner.node) {
            ConstBigInt::Value(v) => ConstBigInt::Value(-v),
            other => other,
        },
        Expr::Binary { op, lhs, rhs } => {
            let l = match eval_const_bigint(&lhs.node) {
                ConstBigInt::Value(v) => v,
                other => return other,
            };
            let r = match eval_const_bigint(&rhs.node) {
                ConstBigInt::Value(v) => v,
                other => return other,
            };
            match op {
                BinOp::Add => ConstBigInt::Value(l + r),
                BinOp::Sub => ConstBigInt::Value(l - r),
                BinOp::Mul => ConstBigInt::Value(l * r),
                BinOp::Div if r != BigInt::from(0) => ConstBigInt::Value(l / r),
                BinOp::Mod if r != BigInt::from(0) => ConstBigInt::Value(l % r),
                BinOp::Pow => {
                    if r > BigInt::from(MAX_CONST_POW_EXP) {
                        return ConstBigInt::Overflow;
                    }
                    let Ok(exp) = u32::try_from(&r) else {
                        return ConstBigInt::Dynamic;
                    };
                    if l.bits() > 1 && l.bits().saturating_mul(exp as u64) > MAX_CONST_POW_BITS {
                        return ConstBigInt::Overflow;
                    }
                    ConstBigInt::Value(l.pow(exp))
                }
                _ => ConstBigInt::Dynamic,
            }
        }
        _ => ConstBigInt::Dynamic,
    }
}

fn parse_bigint_literal(raw: &str) -> Option<BigInt> {
    let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
    if let Some(hex) = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
    {
        BigInt::parse_bytes(hex.as_bytes(), 16)
    } else if let Some(bin) = cleaned
        .strip_prefix("0b")
        .or_else(|| cleaned.strip_prefix("0B"))
    {
        BigInt::parse_bytes(bin.as_bytes(), 2)
    } else if let Some(oct) = cleaned
        .strip_prefix("0o")
        .or_else(|| cleaned.strip_prefix("0O"))
    {
        BigInt::parse_bytes(oct.as_bytes(), 8)
    } else {
        BigInt::parse_bytes(cleaned.as_bytes(), 10)
    }
}

/// Analyze static Big-O / Theta time, round, query, and space complexity for every `Fn` and `Protocol`.
pub fn analyze_bigo(ir: &TypedIr) -> Vec<BigOEstimate> {
    analyze_bigo_with_diagnostics(ir).0
}

/// Analyze static Big-O complexity and emit `W_BIGO_MISMATCH` warnings when declared
/// `@ Cost { time: ... }` annotations disagree with inferred asymptotic bounds.
pub fn analyze_bigo_with_diagnostics(ir: &TypedIr) -> (Vec<BigOEstimate>, Vec<DiagnosticEnvelope>) {
    let mut estimates = Vec::new();
    let mut diags = Vec::new();
    let all_decls = collect_all_top_decls(&ir.ast.items);

    let mut oracle_names: BTreeSet<String> = BTreeSet::new();
    oracle_names.insert("query".to_string());
    for decl in &all_decls {
        match &decl.node {
            TopDecl::Oracle { name, .. } => {
                oracle_names.insert(name.clone());
            }
            TopDecl::Protocol { oracles, .. } => {
                for (n, _) in oracles {
                    oracle_names.insert(n.clone());
                }
            }
            _ => {}
        }
    }

    let mut fn_costs: BTreeMap<String, Cost> = BTreeMap::new();
    let fn_decls: Vec<(&str, &Vec<Spanned<Stmt>>)> = all_decls
        .iter()
        .filter_map(|d| match &d.node {
            TopDecl::Fn { name, body, .. } => Some((name.as_str(), body)),
            _ => None,
        })
        .collect();
    let pass_count = fn_decls.len().clamp(1, 8);
    for _ in 0..pass_count {
        let mut changed = false;
        let snapshot = fn_costs.clone();
        for &(name, body) in &fn_decls {
            let mut ctx = CostCtx {
                fn_name: Some(name.to_string()),
                oracle_names: &oracle_names,
                callee_costs: &snapshot,
                has_unbounded: false,
                space: Cost::one(),
                queries: Cost::zero(),
                self_calls_in_branch: 0,
                max_self_calls_in_branch: 0,
                self_halves: false,
            };
            let mut time = ctx.stmts_cost(body);
            if ctx.max_self_calls_in_branch >= 2 && !ctx.self_halves {
                time = time.max_add(Cost::factor("2^n"));
            } else if ctx.max_self_calls_in_branch >= 2 && ctx.self_halves {
                time = time.max_add(Cost::factor("n"));
            }
            if ctx.has_unbounded && time.is_one() {
                time = Cost::factor("unbounded");
            }
            if fn_costs.get(name) != Some(&time) {
                fn_costs.insert(name.to_string(), time);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    for decl in &all_decls {
        match &decl.node {
            TopDecl::Fn { name, cost, body, .. } => {
                let mut ctx = CostCtx {
                    fn_name: Some(name.clone()),
                    oracle_names: &oracle_names,
                    callee_costs: &fn_costs,
                    has_unbounded: false,
                    space: Cost::one(),
                    queries: Cost::zero(),
                    self_calls_in_branch: 0,
                    max_self_calls_in_branch: 0,
                    self_halves: false,
                };
                let mut time = ctx.stmts_cost(body);
                if ctx.max_self_calls_in_branch >= 2 && !ctx.self_halves {
                    time = time.max_add(Cost::factor("2^n"));
                } else if ctx.max_self_calls_in_branch >= 2 && ctx.self_halves {
                    time = time.max_add(Cost::factor("n"));
                }
                if ctx.has_unbounded && time.is_one() {
                    time = Cost::factor("unbounded");
                }
                let queries_str = if ctx.queries.is_zero() {
                    "O(0)".to_string()
                } else {
                    ctx.queries.format_bigo()
                };
                let time_str = time.format_bigo();
                let space_str = ctx.space.format_bigo();

                let declared_time = cost
                    .as_ref()
                    .and_then(|spec| spec.time.as_ref())
                    .map(|expr| format_expr(&expr.node).replace(' ', ""));
                let (matches_declared, normalized_mismatch) = match declared_time.as_deref() {
                    Some(decl_cost) => {
                        let decl_norm = parse_declared_cost(decl_cost);
                        let ok = costs_match(&decl_norm, &time_str);
                        (ok, (!ok).then(|| (decl_cost.to_string(), decl_norm)))
                    }
                    None => (true, None),
                };

                if let Some((raw_decl, _)) = normalized_mismatch {
                    diags.push(
                        DiagnosticEnvelope::warning(
                            "W_BIGO_MISMATCH",
                            decl.span,
                            format!(
                                "declared cost '{raw_decl}' on fn '{name}' disagrees with inferred static complexity '{time_str}'"
                            ),
                        )
                        .with_repair(format!("Update the cost annotation on '{name}' to '{time_str}' or verify loop bounds.")),
                    );
                }

                estimates.push(BigOEstimate {
                    target: name.clone(),
                    time: time_str,
                    rounds: "O(1)".to_string(),
                    queries: queries_str,
                    space: space_str,
                    declared_cost: declared_time,
                    matches_declared,
                });
            }
            TopDecl::Protocol { name, oracles, body, .. } => {
                let mut proto_oracles = oracle_names.clone();
                for (oname, _) in oracles {
                    proto_oracles.insert(oname.clone());
                }
                let mut ctx = CostCtx {
                    fn_name: None,
                    oracle_names: &proto_oracles,
                    callee_costs: &fn_costs,
                    has_unbounded: false,
                    space: Cost::one(),
                    queries: Cost::zero(),
                    self_calls_in_branch: 0,
                    max_self_calls_in_branch: 0,
                    self_halves: false,
                };
                let (time, rounds) = ctx.proto_cost(body);
                let time_str = time.format_bigo();
                let rounds_str = rounds.format_bigo();
                let queries_str = if ctx.queries.is_zero() {
                    "O(0)".to_string()
                } else {
                    ctx.queries.format_bigo()
                };
                let space_str = ctx.space.format_bigo();

                estimates.push(BigOEstimate {
                    target: name.clone(),
                    time: time_str,
                    rounds: rounds_str,
                    queries: queries_str,
                    space: space_str,
                    declared_cost: None,
                    matches_declared: true,
                });
            }
            _ => {}
        }
    }

    (estimates, diags)
}

// ---------------------------------------------------------------------------
// Symbolic Monomial / Polynomial Cost Algebra
// ---------------------------------------------------------------------------

type Monomial = BTreeMap<String, usize>;

#[derive(Debug, Clone, PartialEq, Eq)]
struct Cost {
    /// Empty vec represents O(0). A single empty BTreeMap represents O(1).
    terms: Vec<Monomial>,
}

impl Cost {
    fn zero() -> Self {
        Self { terms: Vec::new() }
    }

    fn one() -> Self {
        Self {
            terms: vec![BTreeMap::new()],
        }
    }

    fn factor(name: impl Into<String>) -> Self {
        let s = name.into();
        if s.is_empty() || s == "1" {
            return Self::one();
        }
        let mut m = BTreeMap::new();
        m.insert(s, 1);
        Self { terms: vec![m] }
    }

    fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    fn is_one(&self) -> bool {
        self.terms.len() == 1 && self.terms[0].is_empty()
    }

    fn max_add(self, other: Self) -> Self {
        if self.is_zero() {
            return other;
        }
        if other.is_zero() {
            return self;
        }
        let mut all = self.terms;
        all.extend(other.terms);
        simplify_terms(all)
    }

    fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let mut prod = Vec::new();
        for a in &self.terms {
            for b in &other.terms {
                let mut m = a.clone();
                for (k, v) in b {
                    *m.entry(k.clone()).or_insert(0) += *v;
                }
                prod.push(m);
            }
        }
        simplify_terms(prod)
    }

    fn format_bigo(&self) -> String {
        if self.is_zero() {
            return "O(0)".to_string();
        }
        if self.is_one() {
            return "O(1)".to_string();
        }
        let parts: Vec<String> = self.terms.iter().map(format_monomial).collect();
        format!("O({})", parts.join(" + "))
    }
}

fn simplify_terms(mut terms: Vec<Monomial>) -> Cost {
    // Deduplicate identical monomials.
    terms.sort_by_key(|m| monomial_sort_key(m));
    terms.dedup();

    // Remove any term subsumed (divided) by another term of strictly higher degree
    // (e.g. `1` subsumed by `n`, `n` subsumed by `n^2`, `delta` subsumed by `delta * |X|`).
    let mut kept = Vec::new();
    for (i, a) in terms.iter().enumerate() {
        let subsumed = terms.iter().enumerate().any(|(j, b)| i != j && divides(a, b));
        if !subsumed {
            kept.push(a.clone());
        }
    }
    if kept.is_empty() {
        Cost::one()
    } else {
        Cost { terms: kept }
    }
}

fn divides(small: &Monomial, big: &Monomial) -> bool {
    let small_deg: usize = small.values().sum();
    let big_deg: usize = big.values().sum();
    if small_deg >= big_deg {
        return false;
    }
    small
        .iter()
        .all(|(k, v)| big.get(k).is_some_and(|bv| *bv >= *v))
}

fn factor_priority(name: &str) -> (u8, &str) {
    let rank = match name {
        "delta" => 0,
        "r" => 1,
        "n" => 2,
        "m" => 3,
        "k" => 4,
        "q" => 5,
        _ if name.starts_with('|') => 6,
        "unbounded" => 9,
        _ => 7,
    };
    (rank, name)
}

fn monomial_sort_key(m: &Monomial) -> Vec<(u8, String, usize)> {
    let mut items: Vec<(u8, String, usize)> = m
        .iter()
        .map(|(k, v)| {
            let (r, _) = factor_priority(k);
            (r, k.clone(), *v)
        })
        .collect();
    items.sort();
    items
}

fn format_monomial(m: &Monomial) -> String {
    if m.is_empty() {
        return "1".to_string();
    }
    let mut entries: Vec<(&str, usize)> = m.iter().map(|(k, v)| (k.as_str(), *v)).collect();
    entries.sort_by_key(|(k, _)| factor_priority(k));
    let parts: Vec<String> = entries
        .into_iter()
        .map(|(k, exp)| {
            if exp == 1 {
                k.to_string()
            } else {
                format!("{k}^{exp}")
            }
        })
        .collect();
    parts.join(" * ")
}

// ---------------------------------------------------------------------------
// AST Traversal for Cost Extraction
// ---------------------------------------------------------------------------

struct CostCtx<'a> {
    fn_name: Option<String>,
    oracle_names: &'a BTreeSet<String>,
    callee_costs: &'a BTreeMap<String, Cost>,
    has_unbounded: bool,
    space: Cost,
    queries: Cost,
    self_calls_in_branch: usize,
    max_self_calls_in_branch: usize,
    self_halves: bool,
}

impl<'a> CostCtx<'a> {
    fn proto_cost(&mut self, stmts: &[Spanned<ProtoStmt>]) -> (Cost, Cost) {
        let mut time = Cost::one();
        let mut rounds = Cost::one();
        for item in stmts {
            match &item.node {
                ProtoStmt::LoopRound { range, body, .. } => {
                    let bound = iter_bound_cost(&range.node);
                    let prev_q = std::mem::replace(&mut self.queries, Cost::zero());
                    let (inner_t, inner_r) = self.proto_cost(body);
                    let inner_q = std::mem::replace(&mut self.queries, prev_q);

                    time = time.max_add(bound.mul(&inner_t));
                    rounds = rounds.max_add(bound.mul(&inner_r));
                    self.queries = self.queries.clone().max_add(bound.mul(&inner_q));
                }
                ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                    let (inner_t, inner_r) = self.proto_cost(body);
                    time = time.max_add(inner_t);
                    rounds = rounds.max_add(inner_r);
                }
                ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                    let c = self.stmts_cost(body);
                    time = time.max_add(c);
                }
                ProtoStmt::SendArrow { msg, .. } => {
                    let c = self.expr_cost(&msg.node);
                    time = time.max_add(c);
                }
                ProtoStmt::Stmt(s) => {
                    let c = self.stmt_cost(s);
                    time = time.max_add(c);
                }
                ProtoStmt::State(fields) => {
                    for (_, e) in fields {
                        let c = self.expr_cost(&e.node);
                        time = time.max_add(c);
                    }
                }
            }
        }
        (time, rounds)
    }

    fn stmts_cost(&mut self, stmts: &[Spanned<Stmt>]) -> Cost {
        let mut acc = Cost::one();
        for s in stmts {
            let c = self.stmt_cost(&s.node);
            acc = acc.max_add(c);
        }
        acc
    }

    fn stmt_cost(&mut self, stmt: &Stmt) -> Cost {
        match stmt {
            Stmt::For { iter, body, .. } => {
                let bound = iter_bound_cost(&iter.node);
                let prev_q = std::mem::replace(&mut self.queries, Cost::zero());
                let body_cost = self.stmts_cost(body);
                let inner_q = std::mem::replace(&mut self.queries, prev_q);
                self.queries = self.queries.clone().max_add(bound.mul(&inner_q));
                bound.mul(&body_cost)
            }
            Stmt::While { cond, expected_iters, body } => {
                let bound = match expected_iters {
                    Some(e) => iter_bound_cost(&e.node),
                    None => {
                        self.has_unbounded = true;
                        Cost::factor("unbounded")
                    }
                };
                let cond_cost = self.expr_cost(&cond.node);
                let prev_q = std::mem::replace(&mut self.queries, Cost::zero());
                let body_cost = self.stmts_cost(body);
                let inner_q = std::mem::replace(&mut self.queries, prev_q);
                self.queries = self.queries.clone().max_add(bound.mul(&inner_q));
                bound.mul(&body_cost.max_add(cond_cost))
            }
            Stmt::Loop { body } => {
                self.has_unbounded = true;
                let bound = Cost::factor("unbounded");
                let body_cost = self.stmts_cost(body);
                bound.mul(&body_cost)
            }
            Stmt::If { cond, then_branch, else_branch } => {
                let c = self.expr_cost(&cond.node);
                let base_calls = self.self_calls_in_branch;
                let t = self.stmts_cost(then_branch);
                let after_then = self.self_calls_in_branch;
                self.self_calls_in_branch = base_calls;
                let e = else_branch
                    .as_deref()
                    .map(|b| self.stmts_cost(b))
                    .unwrap_or_else(Cost::one);
                self.self_calls_in_branch = after_then.max(self.self_calls_in_branch);
                c.max_add(t).max_add(e)
            }
            Stmt::Match { scrutinee, arms } => {
                let mut acc = self.expr_cost(&scrutinee.node);
                let base_calls = self.self_calls_in_branch;
                let mut max_arm_calls = base_calls;
                for (_, body) in arms {
                    self.self_calls_in_branch = base_calls;
                    acc = acc.max_add(self.stmts_cost(body));
                    max_arm_calls = max_arm_calls.max(self.self_calls_in_branch);
                }
                self.self_calls_in_branch = max_arm_calls;
                acc
            }
            Stmt::Assign { value, .. } => self.expr_cost(&value.node),
            Stmt::Sample { dist, .. } => self.expr_cost(&dist.node),
            Stmt::Recv { source, .. } => self.expr_cost(&source.node),
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => self.expr_cost(&cond.node),
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => self.expr_cost(&e.node),
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => self.expr_cost(&msg.node),
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => self.expr_cost(&e.node),
            Stmt::Print(xs) | Stmt::Log(xs) => xs
                .iter()
                .fold(Cost::one(), |acc, x| acc.max_add(self.expr_cost(&x.node))),
            Stmt::Leak(args) | Stmt::Plot { args } => args
                .iter()
                .fold(Cost::one(), |acc, a| acc.max_add(self.expr_cost(&a.value.node))),
            Stmt::StepRound { round } => self.expr_cost(&round.node),
            Stmt::Time { expr, iters, .. } => {
                let c = self.expr_cost(&expr.node);
                match iters {
                    Some(i) => iter_bound_cost(&i.node).mul(&c),
                    None => c,
                }
            }
            Stmt::BigO { target, .. } => self.expr_cost(&target.node),
            Stmt::Return(None) | Stmt::Break(None) | Stmt::Abort(_) | Stmt::Continue => Cost::one(),
        }
    }

    fn expr_cost(&mut self, expr: &Expr) -> Cost {
        match expr {
            Expr::ListComp { elem, iter, filter, .. }
            | Expr::SetComp { elem, iter, filter, .. } => {
                let bound = iter_bound_cost(&iter.node);
                self.space = self.space.clone().max_add(bound.clone());
                let prev_q = std::mem::replace(&mut self.queries, Cost::zero());
                let mut inner = self.expr_cost(&elem.node);
                if let Some(f) = filter {
                    inner = inner.max_add(self.expr_cost(&f.node));
                }
                let inner_q = std::mem::replace(&mut self.queries, prev_q);
                self.queries = self.queries.clone().max_add(bound.mul(&inner_q));
                bound.mul(&inner)
            }
            Expr::Call { callee, args, .. } => {
                let mut acc = Cost::one();
                if let Some(name) = callee_base_name(&callee.node) {
                    if self.oracle_names.contains(name) {
                        self.queries = self.queries.clone().max_add(Cost::one());
                    }
                    if self.fn_name.as_deref() == Some(name) {
                        // Direct recursion: halving -> O(log n), else O(n);
                        // >= 2 non-halving calls in same branch -> O(2^n).
                        let halves = args.iter().any(|a| {
                            matches!(
                                &a.value.node,
                                Expr::Binary { op: BinOp::Div | BinOp::Shr, .. }
                            )
                        });
                        if halves {
                            self.self_halves = true;
                        }
                        self.self_calls_in_branch = self.self_calls_in_branch.saturating_add(1);
                        self.max_self_calls_in_branch =
                            self.max_self_calls_in_branch.max(self.self_calls_in_branch);
                        acc = acc.max_add(if halves {
                            Cost::factor("log(n)")
                        } else {
                            Cost::factor("n")
                        });
                    } else if let Some(callee_cost) = self.callee_costs.get(name) {
                        acc = acc.max_add(callee_cost.clone());
                    }
                }
                acc = acc.max_add(self.expr_cost(&callee.node));
                for a in args {
                    acc = acc.max_add(self.expr_cost(&a.value.node));
                }
                acc
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.expr_cost(&lhs.node).max_add(self.expr_cost(&rhs.node))
            }
            Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) | Expr::Prob(expr) => {
                self.expr_cost(&expr.node)
            }
            Expr::Field { base, .. } => self.expr_cost(&base.node),
            Expr::Index { base, index } => {
                self.expr_cost(&base.node).max_add(self.expr_cost(&index.node))
            }
            Expr::Slice { base, start, end, .. } => {
                let mut acc = self.expr_cost(&base.node);
                if let Some(s) = start {
                    acc = acc.max_add(self.expr_cost(&s.node));
                }
                if let Some(e) = end {
                    acc = acc.max_add(self.expr_cost(&e.node));
                }
                acc
            }
            Expr::Range { start, end, .. } => {
                self.expr_cost(&start.node).max_add(self.expr_cost(&end.node))
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => xs
                .iter()
                .fold(Cost::one(), |acc, x| acc.max_add(self.expr_cost(&x.node))),
            Expr::Map(pairs) => pairs.iter().fold(Cost::one(), |acc, (k, v)| {
                acc.max_add(self.expr_cost(&k.node))
                    .max_add(self.expr_cost(&v.node))
            }),
            Expr::Lambda { body: LambdaBody::Expr(e), .. } => self.expr_cost(&e.node),
            Expr::Lambda { body: LambdaBody::Block(stmts), .. } => self.stmts_cost(stmts),
            Expr::IfExpr { cond, then_expr, else_expr } => self
                .expr_cost(&cond.node)
                .max_add(self.expr_cost(&then_expr.node))
                .max_add(self.expr_cost(&else_expr.node)),
            Expr::Realizes { proto, func } => {
                self.expr_cost(&proto.node).max_add(self.expr_cost(&func.node))
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                let mut c = self
                    .expr_cost(&construction.node)
                    .max_add(self.expr_cost(&ideal.node));
                if let Some(sim) = simulator {
                    c = c.max_add(self.expr_cost(&sim.node));
                }
                c
            }
            Expr::Int(_)
            | Expr::BigInt(_)
            | Expr::Float(_)
            | Expr::Bool(_)
            | Expr::Str(_)
            | Expr::Bits { .. }
            | Expr::HexBytes(_)
            | Expr::Ident(_) => Cost::one(),
        }
    }
}

fn iter_bound_cost(expr: &Expr) -> Cost {
    match expr {
        Expr::Range { start, end, .. } => {
            if matches!(start.node, Expr::Int(_)) && matches!(end.node, Expr::Int(_)) {
                Cost::one()
            } else {
                expr_as_bound(&end.node)
            }
        }
        Expr::Card(inner) => Cost::factor(format!("|{}|", format_expr(&inner.node))),
        Expr::Field { base, field } if matches!(field.as_str(), "len" | "size") => {
            Cost::factor(format!("|{}|", format_expr(&base.node)))
        }
        Expr::Ident(name) => Cost::factor(format!("|{name}|")),
        Expr::List(_) | Expr::Tuple(_) | Expr::Set(_) => Cost::one(),
        other => expr_as_bound(other),
    }
}

fn expr_as_bound(expr: &Expr) -> Cost {
    match expr {
        Expr::Int(_) | Expr::BigInt(_) => Cost::one(),
        Expr::Ident(s) => Cost::factor(s.clone()),
        Expr::Card(inner) => Cost::factor(format!("|{}|", format_expr(&inner.node))),
        Expr::Binary { op: BinOp::Mul, lhs, rhs } => {
            expr_as_bound(&lhs.node).mul(&expr_as_bound(&rhs.node))
        }
        other => Cost::factor(format_expr(other).replace(' ', "")),
    }
}

// ---------------------------------------------------------------------------
// Comparing Declared vs Inferred Complexity
// ---------------------------------------------------------------------------

fn parse_declared_cost(raw: &str) -> String {
    let mut s = raw.trim().to_string();
    // Handle `@ Cost { time: O(n) }` or `time: O(n)` forms.
    if let Some(idx) = s.find("time") {
        let rest = &s[idx + 4..];
        if let Some(colon) = rest.find(':') {
            let after = rest[colon + 1..].trim();
            let trimmed = after
                .split([',', '}'])
                .next()
                .unwrap_or(after)
                .trim();
            s = trimmed.to_string();
        }
    }
    s
}

fn canonicalize_cost_str(s: &str) -> Monomial {
    let mut t = s.trim();
    if let Some(inner) = t
        .strip_prefix("O(")
        .or_else(|| t.strip_prefix("Theta("))
        .or_else(|| t.strip_prefix("Θ("))
        .and_then(|x| x.strip_suffix(')'))
    {
        t = inner.trim();
    }
    if t == "1" || t.is_empty() {
        return BTreeMap::new();
    }
    let mut m = BTreeMap::new();
    for part in t.split(['*', '·']) {
        let p = part.trim();
        if p.is_empty() || p == "1" {
            continue;
        }
        if let Some((base, exp_s)) = p.split_once('^') {
            let exp = exp_s.trim().parse::<usize>().unwrap_or(1);
            *m.entry(base.trim().to_string()).or_insert(0) += exp;
        } else {
            *m.entry(p.to_string()).or_insert(0) += 1;
        }
    }
    m
}

fn costs_match(declared: &str, inferred: &str) -> bool {
    let d_clean = declared.replace(' ', "");
    let i_clean = inferred.replace(' ', "");
    if d_clean == i_clean {
        return true;
    }
    // Single monomial equivalence (e.g., O(n * m) == O(m * n), O(n * n) == O(n^2)).
    if !declared.contains('+') && !inferred.contains('+') {
        return canonicalize_cost_str(declared) == canonicalize_cost_str(inferred);
    }
    false
}
