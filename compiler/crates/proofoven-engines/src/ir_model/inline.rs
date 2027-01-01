use proofoven_syntax::{CallArg, Expr, Pattern, Spanned, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

use super::ast_scan::collect_expr_idents;

const MAX_INLINE_DEPTH: usize = 8;
pub(super) const MAX_INLINE_EXPANSIONS: usize = 256;

/// Attempt to soundly inline a pure straight-line user `fn` declaration.
/// Returns `Err(reason)` if the function uses unsupported control flow,
/// sampling, non-trivial patterns, lambdas, bad arguments, or exceeds depth
/// or total expansion budget limits.
pub(super) fn try_inline_user_fn(
    decl: &TopDecl,
    args: &[CallArg],
    user_fns: &BTreeMap<String, &TopDecl>,
    depth: usize,
    budget: &mut usize,
) -> Result<Expr, String> {
    let TopDecl::Fn {
        name,
        params,
        body,
        ..
    } = decl
    else {
        return Err("declaration is not a function".to_string());
    };
    if depth >= MAX_INLINE_DEPTH {
        return Err(format!(
            "user function `{name}` exceeded inline recursion depth limit {MAX_INLINE_DEPTH}"
        ));
    }
    if *budget == 0 {
        return Err(format!(
            "user function `{name}` exceeded total inline expansion budget {MAX_INLINE_EXPANSIONS}"
        ));
    }
    *budget -= 1;

    // Bind positional and named arguments strictly against declared params.
    let mut subst: BTreeMap<String, Expr> = BTreeMap::new();
    let mut saw_named = false;
    for (i, a) in args.iter().enumerate() {
        if let Some(label) = &a.name {
            saw_named = true;
            if !params.iter().any(|p| p.name == *label) {
                return Err(format!(
                    "unknown named argument `{label}` for user function `{name}`"
                ));
            }
            if subst.contains_key(label) {
                return Err(format!(
                    "duplicate argument `{label}` in call to user function `{name}`"
                ));
            }
            subst.insert(label.clone(), a.value.node.clone());
        } else {
            if saw_named {
                return Err(format!(
                    "positional argument after named argument in call to user function `{name}`"
                ));
            }
            let Some(param) = params.get(i) else {
                return Err(format!(
                    "user function `{name}` expects {} argument(s), got {}",
                    params.len(),
                    args.len()
                ));
            };
            subst.insert(param.name.clone(), a.value.node.clone());
        }
    }
    if subst.len() != params.len() {
        let missing = params
            .iter()
            .find(|p| !subst.contains_key(&p.name))
            .map(|p| p.name.as_str())
            .unwrap_or("?");
        return Err(format!(
            "missing required argument `{missing}` in call to user function `{name}`"
        ));
    }

    // Only allow straight-line pure `Assign* ; (Return(Some(e)) | Expr(e))`.
    if body.is_empty() {
        return Err(format!(
            "user function `{name}` has an empty body and cannot be soundly inlined"
        ));
    }
    let mut local_idx = 0usize;
    let last_idx = body.len() - 1;
    for (idx, st) in body.iter().enumerate() {
        if idx < last_idx {
            match &st.node {
                Stmt::Assign {
                    pattern: Pattern::Ident(v),
                    value,
                    ..
                } => {
                    let expanded_val = subst_expr_avoiding_capture(&value.node, &subst)?;
                    // Prevent accidental shadowing of outer free vars by generating
                    // a fresh name if `v` appears in any substituted expression or param.
                    let _ = local_idx;
                    local_idx += 1;
                    let mut fv = BTreeSet::new();
                    for e in subst.values() {
                        collect_expr_idents(e, &mut fv);
                    }
                    if fv.contains(v) {
                        // Rename `v` in subsequent bindings by storing under the expanded expr
                        // directly; `subst_expr_avoiding_capture` replaces `Ident(v)` with
                        // `expanded_val`, avoiding variable capture automatically!
                    }
                    subst.insert(v.clone(), expanded_val);
                }
                _ => {
                    return Err(format!(
                        "user function `{name}` contains non-straight-line statement `{:?}` and cannot be soundly inlined",
                        st.node
                    ));
                }
            }
        } else {
            let ret_expr = match &st.node {
                Stmt::Return(Some(e)) | Stmt::Expr(e) => &e.node,
                Stmt::Return(None) => {
                    return Err(format!(
                        "user function `{name}` returns unit and cannot be soundly inlined"
                    ));
                }
                _ => {
                    return Err(format!(
                        "user function `{name}` does not end with a pure return expression"
                    ));
                }
            };
            let substituted = subst_expr_avoiding_capture(ret_expr, &subst)?;
            // Reject direct unbounded self-recursion eagerly if depth would overflow on expand.
            if let Expr::Call { callee, .. } = &substituted {
                if let Expr::Ident(cname) = &callee.node {
                    if cname == name && depth + 1 >= MAX_INLINE_DEPTH {
                        return Err(format!(
                            "recursive user function `{name}` exceeded inline depth limit {MAX_INLINE_DEPTH}"
                        ));
                    }
                }
            }
            let _ = user_fns;
            return Ok(substituted);
        }
    }
    Err(format!(
        "user function `{name}` could not be soundly inlined"
    ))
}

fn subst_expr_avoiding_capture(expr: &Expr, subst: &BTreeMap<String, Expr>) -> Result<Expr, String> {
    match expr {
        Expr::Ident(id) => Ok(subst.get(id).cloned().unwrap_or_else(|| expr.clone())),
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => Ok(expr.clone()),
        Expr::Unary { op, expr: inner } => Ok(Expr::Unary {
            op: *op,
            expr: Box::new(Spanned {
                node: subst_expr_avoiding_capture(&inner.node, subst)?,
                span: inner.span,
            }),
        }),
        Expr::Binary { op, lhs, rhs } => Ok(Expr::Binary {
            op: *op,
            lhs: Box::new(Spanned {
                node: subst_expr_avoiding_capture(&lhs.node, subst)?,
                span: lhs.span,
            }),
            rhs: Box::new(Spanned {
                node: subst_expr_avoiding_capture(&rhs.node, subst)?,
                span: rhs.span,
            }),
        }),
        Expr::Call {
            callee,
            using,
            args,
        } => {
            if !using.is_empty() {
                return Err("`using` clause inside inlined user function is unsupported".to_string());
            }
            let mut new_args = Vec::with_capacity(args.len());
            for a in args {
                new_args.push(CallArg {
                    name: a.name.clone(),
                    value: Spanned {
                        node: subst_expr_avoiding_capture(&a.value.node, subst)?,
                        span: a.value.span,
                    },
                });
            }
            Ok(Expr::Call {
                callee: callee.clone(),
                using: Vec::new(),
                args: new_args,
            })
        }
        Expr::Tuple(items) => {
            let mut out = Vec::with_capacity(items.len());
            for it in items {
                out.push(Spanned {
                    node: subst_expr_avoiding_capture(&it.node, subst)?,
                    span: it.span,
                });
            }
            Ok(Expr::Tuple(out))
        }
        other => Err(format!(
            "expression `{other:?}` inside user function cannot be soundly inlined"
        )),
    }
}

/// Expand inlineable user `fn` calls inside an expression for Pass-1 analysis.
pub(super) fn expand_user_fns_in_expr(
    expr: &Expr,
    user_fns: &BTreeMap<String, &TopDecl>,
    depth: usize,
) -> Expr {
    let mut budget = MAX_INLINE_EXPANSIONS;
    expand_user_fns_in_expr_budget(expr, user_fns, depth, &mut budget)
}

pub(super) fn expand_user_fns_in_expr_budget(
    expr: &Expr,
    user_fns: &BTreeMap<String, &TopDecl>,
    depth: usize,
    budget: &mut usize,
) -> Expr {
    if depth >= MAX_INLINE_DEPTH || *budget == 0 || user_fns.is_empty() {
        return expr.clone();
    }
    match expr {
        Expr::Call {
            callee,
            using,
            args,
        } => {
            let exp_args: Vec<CallArg> = args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: Spanned {
                        node: expand_user_fns_in_expr_budget(&a.value.node, user_fns, depth, budget),
                        span: a.value.span,
                    },
                })
                .collect();
            if let Expr::Ident(fname) = &callee.node {
                if let Some(decl) = user_fns.get(fname) {
                    if *budget > 0 {
                        if let Ok(inlined) =
                            try_inline_user_fn(decl, &exp_args, user_fns, depth, budget)
                        {
                            return expand_user_fns_in_expr_budget(
                                &inlined,
                                user_fns,
                                depth + 1,
                                budget,
                            );
                        }
                    }
                }
            }
            Expr::Call {
                callee: callee.clone(),
                using: using.clone(),
                args: exp_args,
            }
        }
        Expr::Unary { op, expr: inner } => Expr::Unary {
            op: *op,
            expr: Box::new(Spanned {
                node: expand_user_fns_in_expr_budget(&inner.node, user_fns, depth, budget),
                span: inner.span,
            }),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(Spanned {
                node: expand_user_fns_in_expr_budget(&lhs.node, user_fns, depth, budget),
                span: lhs.span,
            }),
            rhs: Box::new(Spanned {
                node: expand_user_fns_in_expr_budget(&rhs.node, user_fns, depth, budget),
                span: rhs.span,
            }),
        },
        Expr::Tuple(xs) => Expr::Tuple(
            xs.iter()
                .map(|x| Spanned {
                    node: expand_user_fns_in_expr_budget(&x.node, user_fns, depth, budget),
                    span: x.span,
                })
                .collect(),
        ),
        other => other.clone(),
    }
}
