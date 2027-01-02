//! Invertibility trace-rule lowering and constant-bound `for`-loop unrolling.

use super::extract::invert_sbox_table;
use super::shapes::{shape_from_canon, shape_from_type_expr, HelperFn, LowerShape, Lowerer};
use proofoven_certcheck::core_v3_correct::{CExpr, DerivedRule};
use proofoven_ir::invert::{FnDecl, TraceRule};
use proofoven_ir::type_canon::eval_const_u128;
use proofoven_syntax::{CallArg, Expr, Pattern, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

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
        bound_c_vars: BTreeSet::new(),
        fresh_counter: 0,
        expected_ret_ring: None,
    };
    let mut no_comp = None;
    lower.lower_expr(&expr.node, env, shapes, &mut no_comp)
}

pub(super) fn convert_trace_rules(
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

pub(super) fn shapes_from_method_info(
    info: &proofoven_ir::schemes::SchemeMethodInfo,
) -> BTreeMap<String, LowerShape> {
    let mut out = BTreeMap::new();
    for p in &info.params {
        out.insert(p.name.clone(), shape_from_canon(&p.canon_ty));
    }
    out
}

pub(super) fn shapes_from_fn_decl(decl: &FnDecl) -> BTreeMap<String, LowerShape> {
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

pub(super) fn sbox_table_maps(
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
        Expr::Slice {
            base,
            start,
            end,
            inclusive,
        } => Expr::Slice {
            base: Box::new(subst_expr_loop(base, var, val)),
            start: start.as_ref().map(|x| Box::new(subst_expr_loop(x, var, val))),
            end: end.as_ref().map(|x| Box::new(subst_expr_loop(x, var, val))),
            inclusive: *inclusive,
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

fn pattern_binds_name(p: &Pattern, name: &str) -> bool {
    match p {
        Pattern::Ident(n) => n == name,
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            ps.iter().any(|sub| pattern_binds_name(sub, name))
        }
        Pattern::Index { base, .. }
        | Pattern::Field { base, .. }
        | Pattern::Place { root: base, .. } => base == name,
        Pattern::Wildcard | Pattern::Literal(_) => false,
    }
}

fn stmts_assign_var(stmts: &[Spanned<Stmt>], name: &str) -> bool {
    for st in stmts {
        match &st.node {
            Stmt::Assign { pattern, .. } if pattern_binds_name(pattern, name) => return true,
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                if stmts_assign_var(then_branch, name)
                    || else_branch
                        .as_ref()
                        .is_some_and(|eb| stmts_assign_var(eb, name))
                {
                    return true;
                }
            }
            Stmt::For { var, body, .. } => {
                if pattern_binds_name(var, name) || stmts_assign_var(body, name) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

pub(super) fn expand_for_stmts(stmts: &[Spanned<Stmt>]) -> Result<Vec<Spanned<Stmt>>, String> {
    let mut out = Vec::new();
    for st in stmts {
        match &st.node {
            Stmt::For { var, iter, body } => {
                let Pattern::Ident(name) = var else {
                    return Err("only identifier loop variables are supported in Core lowering".to_string());
                };
                if stmts_assign_var(body, name) {
                    return Err(format!(
                        "mutating or shadowing loop variable `{name}` inside `for` body unsupported in Core lowering"
                    ));
                }
                let vals = const_range_values(iter)?;
                for &v in &vals {
                    let sub: Vec<Spanned<Stmt>> = body
                        .iter()
                        .map(|b| subst_stmt_loop(b, name, v as i128))
                        .collect();
                    out.extend(expand_for_stmts(&sub)?);
                }
                // AUD-COR-41: `.oven` runtime leaves `name` bound to the final iteration
                // value after a non-empty `for` loop — preserve that binding for post-loop reads!
                if let Some(&last_v) = vals.last() {
                    out.push(Spanned::new(
                        Stmt::Assign {
                            pattern: Pattern::Ident(name.clone()),
                            ty: None,
                            value: Spanned::new(Expr::Int(last_v as i128), st.span),
                        },
                        st.span,
                    ));
                }
            }
            _ => out.push(st.clone()),
        }
    }
    Ok(out)
}
