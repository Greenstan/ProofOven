use proofoven_syntax::{CallArg, Expr, LambdaBody, Param, Spanned, Stmt, TypeArg, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

use super::lower_expr::canonical_bits_hex;

// ============================================================================
// 5a. PRF-13 — Resolved Games & `game H2 = H1 with:` Patch Application
// ============================================================================

/// A game declaration whose transitive `base` inheritance and `with:` patches
/// have already been applied to produce concrete AST statements and parameters.
#[derive(Debug, Clone, Default)]
pub struct ResolvedGame {
    pub params: Vec<String>,
    pub body: Vec<Spanned<Stmt>>,
    /// Declared game parameter type tags (e.g. `m: Bits(256)` -> `m$t$b$256`, `DEEP-KRN-12`).
    pub param_types: BTreeMap<String, String>,
    /// Declared game parameters positively typed as group elements (`G.Elem`, `GroupElem`, `PrimeOrderGroup`).
    pub group_params: BTreeSet<String>,
    /// Declared game parameters NOT positively typed as group elements (e.g. `g: Int`, `b: Box`, untyped `g`),
    /// seeded into `non_group_vars` during lowering (`RT-GW1-6`).
    pub non_group_params: BTreeSet<String>,
    /// Validation errors detected while resolving `with:` inheritance/patches (`R3-PRV-09`).
    pub patch_errors: Vec<String>,
}

pub(super) fn is_group_elem_type_expr(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => {
            let last = path.last().map(|s| s.to_ascii_lowercase()).unwrap_or_default();
            let qualified_elem = path.len() >= 2
                && matches!(
                    last.as_str(),
                    "elem" | "element" | "point" | "groupelem" | "g1" | "g2" | "gt"
                );
            qualified_elem
                || matches!(
                    last.as_str(),
                    "groupelem"
                        | "groupelement"
                        | "primeordergroup"
                        | "group"
                        | "curvepoint"
                        | "g1"
                        | "g2"
                        | "gt"
                )
        }
        _ => false,
    }
}

/// Extract parameter names positively typed as group elements (e.g. `pk: G.Elem`, `h: GroupElem`).
pub fn extract_param_group_vars(params: &[Param]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for p in params {
        if p.ty.as_ref().is_some_and(is_group_elem_type_expr) {
            out.insert(p.name.clone());
        }
    }
    out
}

/// Extract EVERY parameter name whose type is NOT explicitly a group element type (`RT-GW1-6`):
/// includes `Int`, `Nat`, `Bool`, `Bytes`, `Bits(...)`, `Z(...)`, `Z_q`, `String`, struct types,
/// and untyped parameters so none of them can fall through to hardcoded generator names (`g`, `h`, ...).
pub fn extract_param_non_group_vars(params: &[Param]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for p in params {
        if !p.ty.as_ref().is_some_and(is_group_elem_type_expr) {
            out.insert(p.name.clone());
        }
    }
    out
}

/// Extract typed variable names (`m$t$b$256`, `x$t$z$17`, `y$t$s$5`) from declared game params.
pub fn extract_param_types(params: &[Param]) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for p in params {
        let Some(ty) = &p.ty else { continue };
        let dist_tok = match ty {
            TypeExpr::Bits(Some(w_expr)) => match &w_expr.node {
                Expr::Int(n) if *n > 0 => Some(format!("$bits${n}")),
                Expr::Ident(sym) => Some(format!("$bits$sym${sym}")),
                _ => None,
            },
            TypeExpr::Named { path, args } => {
                let last = path.last().map(|s| s.to_ascii_lowercase()).unwrap_or_default();
                let arg_tok = args.first().and_then(|a| match a {
                    TypeArg::Expr(e) => match &e.node {
                        Expr::Int(n) if *n > 0 => Some(n.to_string()),
                        Expr::Ident(sym) => Some(format!("sym${sym}")),
                        _ => None,
                    },
                    TypeArg::Type(TypeExpr::Named { path: tp, .. }) => {
                        tp.last().map(|s| format!("sym${s}"))
                    }
                    _ => None,
                });
                match (last.as_str(), arg_tok) {
                    ("bits" | "bitvec", Some(a)) => Some(format!("$bits${a}")),
                    ("z" | "zmod" | "zq" | "z_q", Some(a)) => Some(format!("$zq${a}")),
                    ("z_q" | "scalar", None) => Some("$zq$q".to_string()),
                    ("zqstar" | "zq_star", Some(a)) => Some(format!("$zqstar${a}")),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(tok) = dist_tok {
            if let Some(dom) = proofoven_rewrite::parse_dist_token(&tok) {
                out.insert(
                    p.name.clone(),
                    proofoven_rewrite::tag_var_name(&p.name, dom),
                );
            }
        }
    }
    out
}

/// Structural AST expression equality ignoring source spans.
pub fn expr_eq_ignore_span(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Int(x), Expr::Int(y)) => x == y,
        (Expr::BigInt(x), Expr::BigInt(y)) => x == y,
        (Expr::Float(x), Expr::Float(y)) => x.to_bits() == y.to_bits(),
        (Expr::Bool(x), Expr::Bool(y)) => x == y,
        (Expr::Str(x), Expr::Str(y)) => x == y,
        (
            Expr::Bits {
                raw: x,
                width: w1,
            },
            Expr::Bits {
                raw: y,
                width: w2,
            },
        ) => w1 == w2 && canonical_bits_hex(x) == canonical_bits_hex(y),
        (Expr::HexBytes(x), Expr::HexBytes(y)) => x == y,
        (Expr::Ident(x), Expr::Ident(y)) => x == y,
        (
            Expr::Unary { op: o1, expr: e1 },
            Expr::Unary { op: o2, expr: e2 },
        ) => o1 == o2 && expr_eq_ignore_span(&e1.node, &e2.node),
        (
            Expr::Binary {
                op: o1,
                lhs: l1,
                rhs: r1,
            },
            Expr::Binary {
                op: o2,
                lhs: l2,
                rhs: r2,
            },
        ) => {
            o1 == o2
                && expr_eq_ignore_span(&l1.node, &l2.node)
                && expr_eq_ignore_span(&r1.node, &r2.node)
        }
        (
            Expr::Call {
                callee: c1,
                using: u1,
                args: a1,
            },
            Expr::Call {
                callee: c2,
                using: u2,
                args: a2,
            },
        ) => {
            expr_eq_ignore_span(&c1.node, &c2.node)
                && u1.len() == u2.len()
                && u1
                    .iter()
                    .zip(u2.iter())
                    .all(|((k1, v1), (k2, v2))| k1 == k2 && expr_eq_ignore_span(&v1.node, &v2.node))
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| x.name == y.name && expr_eq_ignore_span(&x.value.node, &y.value.node))
        }
        (
            Expr::Field {
                base: b1,
                field: f1,
            },
            Expr::Field {
                base: b2,
                field: f2,
            },
        ) => f1 == f2 && expr_eq_ignore_span(&b1.node, &b2.node),
        (
            Expr::Index {
                base: b1,
                index: i1,
            },
            Expr::Index {
                base: b2,
                index: i2,
            },
        ) => expr_eq_ignore_span(&b1.node, &b2.node) && expr_eq_ignore_span(&i1.node, &i2.node),
        (Expr::Tuple(x), Expr::Tuple(y))
        | (Expr::List(x), Expr::List(y))
        | (Expr::Set(x), Expr::Set(y)) => {
            x.len() == y.len()
                && x.iter()
                    .zip(y.iter())
                    .all(|(ex, ey)| expr_eq_ignore_span(&ex.node, &ey.node))
        }
        (
            Expr::Range {
                start: s1,
                end: e1,
                inclusive: i1,
            },
            Expr::Range {
                start: s2,
                end: e2,
                inclusive: i2,
            },
        ) => {
            i1 == i2
                && expr_eq_ignore_span(&s1.node, &s2.node)
                && expr_eq_ignore_span(&e1.node, &e2.node)
        }
        (
            Expr::IfExpr {
                cond: c1,
                then_expr: t1,
                else_expr: e1,
            },
            Expr::IfExpr {
                cond: c2,
                then_expr: t2,
                else_expr: e2,
            },
        ) => {
            expr_eq_ignore_span(&c1.node, &c2.node)
                && expr_eq_ignore_span(&t1.node, &t2.node)
                && expr_eq_ignore_span(&e1.node, &e2.node)
        }
        (Expr::InlineSample(x), Expr::InlineSample(y))
        | (Expr::Card(x), Expr::Card(y))
        | (Expr::Prob(x), Expr::Prob(y)) => expr_eq_ignore_span(&x.node, &y.node),
        (
            Expr::Realizes {
                proto: p1,
                func: f1,
            },
            Expr::Realizes {
                proto: p2,
                func: f2,
            },
        ) => expr_eq_ignore_span(&p1.node, &p2.node) && expr_eq_ignore_span(&f1.node, &f2.node),
        _ => false,
    }
}

/// Structurally replace every subexpression matching `target` (ignoring spans) with `replacement`.
pub fn replace_expr_in_expr(
    expr: &Spanned<Expr>,
    target: &Expr,
    replacement: &Spanned<Expr>,
) -> Spanned<Expr> {
    if expr_eq_ignore_span(&expr.node, target) {
        return Spanned::new(replacement.node.clone(), expr.span);
    }
    let node = match &expr.node {
        Expr::Unary { op, expr: inner } => Expr::Unary {
            op: *op,
            expr: Box::new(replace_expr_in_expr(inner, target, replacement)),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(replace_expr_in_expr(lhs, target, replacement)),
            rhs: Box::new(replace_expr_in_expr(rhs, target, replacement)),
        },
        Expr::Call {
            callee,
            using,
            args,
        } => Expr::Call {
            callee: Box::new(replace_expr_in_expr(callee, target, replacement)),
            using: using
                .iter()
                .map(|(k, v)| (k.clone(), replace_expr_in_expr(v, target, replacement)))
                .collect(),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: replace_expr_in_expr(&a.value, target, replacement),
                })
                .collect(),
        },
        Expr::Field { base, field } => Expr::Field {
            base: Box::new(replace_expr_in_expr(base, target, replacement)),
            field: field.clone(),
        },
        Expr::Index { base, index } => Expr::Index {
            base: Box::new(replace_expr_in_expr(base, target, replacement)),
            index: Box::new(replace_expr_in_expr(index, target, replacement)),
        },
        Expr::Slice { base, start, end } => Expr::Slice {
            base: Box::new(replace_expr_in_expr(base, target, replacement)),
            start: start
                .as_ref()
                .map(|s| Box::new(replace_expr_in_expr(s, target, replacement))),
            end: end
                .as_ref()
                .map(|e| Box::new(replace_expr_in_expr(e, target, replacement))),
        },
        Expr::Range {
            start,
            end,
            inclusive,
        } => Expr::Range {
            start: Box::new(replace_expr_in_expr(start, target, replacement)),
            end: Box::new(replace_expr_in_expr(end, target, replacement)),
            inclusive: *inclusive,
        },
        Expr::Tuple(xs) => Expr::Tuple(
            xs.iter()
                .map(|x| replace_expr_in_expr(x, target, replacement))
                .collect(),
        ),
        Expr::List(xs) => Expr::List(
            xs.iter()
                .map(|x| replace_expr_in_expr(x, target, replacement))
                .collect(),
        ),
        Expr::Set(xs) => Expr::Set(
            xs.iter()
                .map(|x| replace_expr_in_expr(x, target, replacement))
                .collect(),
        ),
        Expr::Map(entries) => Expr::Map(
            entries
                .iter()
                .map(|(k, v)| {
                    (
                        replace_expr_in_expr(k, target, replacement),
                        replace_expr_in_expr(v, target, replacement),
                    )
                })
                .collect(),
        ),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Expr::IfExpr {
            cond: Box::new(replace_expr_in_expr(cond, target, replacement)),
            then_expr: Box::new(replace_expr_in_expr(then_expr, target, replacement)),
            else_expr: Box::new(replace_expr_in_expr(else_expr, target, replacement)),
        },
        Expr::InlineSample(inner) => {
            Expr::InlineSample(Box::new(replace_expr_in_expr(inner, target, replacement)))
        }
        Expr::Card(inner) => Expr::Card(Box::new(replace_expr_in_expr(inner, target, replacement))),
        Expr::Prob(inner) => Expr::Prob(Box::new(replace_expr_in_expr(inner, target, replacement))),
        Expr::Lambda { params, body } => {
            let new_body = match body {
                LambdaBody::Expr(e) => {
                    LambdaBody::Expr(Box::new(replace_expr_in_expr(e, target, replacement)))
                }
                LambdaBody::Block(bs) => {
                    LambdaBody::Block(replace_expr_in_stmts(bs, target, replacement))
                }
            };
            Expr::Lambda {
                params: params.clone(),
                body: new_body,
            }
        }
        other => other.clone(),
    };
    Spanned::new(node, expr.span)
}

/// Structurally replace expressions matching `target` throughout a statement slice.
pub fn replace_expr_in_stmts(
    stmts: &[Spanned<Stmt>],
    target: &Expr,
    replacement: &Spanned<Expr>,
) -> Vec<Spanned<Stmt>> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        let new_node = match &s.node {
            Stmt::Assign { pattern, ty, value } => Stmt::Assign {
                pattern: pattern.clone(),
                ty: ty.clone(),
                value: replace_expr_in_expr(value, target, replacement),
            },
            Stmt::Sample { pattern, dist } => Stmt::Sample {
                pattern: pattern.clone(),
                dist: replace_expr_in_expr(dist, target, replacement),
            },
            Stmt::Recv {
                pattern,
                source,
                from_recv,
            } => Stmt::Recv {
                pattern: pattern.clone(),
                source: replace_expr_in_expr(source, target, replacement),
                from_recv: *from_recv,
            },
            Stmt::Return(e) => {
                Stmt::Return(e.as_ref().map(|ex| replace_expr_in_expr(ex, target, replacement)))
            }
            Stmt::Output(e) => Stmt::Output(replace_expr_in_expr(e, target, replacement)),
            Stmt::Yield(e) => Stmt::Yield(replace_expr_in_expr(e, target, replacement)),
            Stmt::Expr(e) => Stmt::Expr(replace_expr_in_expr(e, target, replacement)),
            Stmt::Verify { cond, abort_msg } => Stmt::Verify {
                cond: replace_expr_in_expr(cond, target, replacement),
                abort_msg: abort_msg.clone(),
            },
            Stmt::Assert { cond, msg } => Stmt::Assert {
                cond: replace_expr_in_expr(cond, target, replacement),
                msg: msg.clone(),
            },
            Stmt::Send { msg, to } => Stmt::Send {
                msg: replace_expr_in_expr(msg, target, replacement),
                to: to.clone(),
            },
            Stmt::Deliver { party, msg } => Stmt::Deliver {
                party: party.clone(),
                msg: replace_expr_in_expr(msg, target, replacement),
            },
            Stmt::Leak(args) => Stmt::Leak(
                args.iter()
                    .map(|a| CallArg {
                        name: a.name.clone(),
                        value: replace_expr_in_expr(&a.value, target, replacement),
                    })
                    .collect(),
            ),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => Stmt::If {
                cond: replace_expr_in_expr(cond, target, replacement),
                then_branch: replace_expr_in_stmts(then_branch, target, replacement),
                else_branch: else_branch
                    .as_ref()
                    .map(|eb| replace_expr_in_stmts(eb, target, replacement)),
            },
            Stmt::For { var, iter, body } => Stmt::For {
                var: var.clone(),
                iter: replace_expr_in_expr(iter, target, replacement),
                body: replace_expr_in_stmts(body, target, replacement),
            },
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => Stmt::While {
                cond: replace_expr_in_expr(cond, target, replacement),
                expected_iters: expected_iters
                    .as_ref()
                    .map(|ei| replace_expr_in_expr(ei, target, replacement)),
                body: replace_expr_in_stmts(body, target, replacement),
            },
            Stmt::Loop { body } => Stmt::Loop {
                body: replace_expr_in_stmts(body, target, replacement),
            },
            Stmt::Match { scrutinee, arms } => Stmt::Match {
                scrutinee: replace_expr_in_expr(scrutinee, target, replacement),
                arms: arms
                    .iter()
                    .map(|(pat, ab)| (pat.clone(), replace_expr_in_stmts(ab, target, replacement)))
                    .collect(),
            },
            other => other.clone(),
        };
        out.push(Spanned::new(new_node, s.span));
    }
    out
}

