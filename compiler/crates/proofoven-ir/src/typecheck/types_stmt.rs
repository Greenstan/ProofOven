use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::callee_base_name;
use crate::type_canon::{CanonType, FnSig, TypeAliasTable, canonicalize_type, eval_const_u128};

use super::types_expr::check_and_infer_expr;
use super::types_proto_stmt::check_value_against_expected;

pub(super) fn check_stmts_types(
    stmts: &[Spanned<Stmt>],
    env: &mut BTreeMap<String, CanonType>,
    aliases: &TypeAliasTable,
    sigs: &BTreeMap<String, FnSig>,
    expected_ret: Option<&CanonType>,
    fn_name: Option<&str>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        check_stmt_types(
            &s.node,
            s.span,
            env,
            aliases,
            sigs,
            expected_ret,
            fn_name,
            diags,
        );
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_stmt_types(
    stmt: &Stmt,
    span: Span,
    env: &mut BTreeMap<String, CanonType>,
    aliases: &TypeAliasTable,
    sigs: &BTreeMap<String, FnSig>,
    expected_ret: Option<&CanonType>,
    fn_name: Option<&str>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let _ = span;
    match stmt {
        Stmt::Assign { pattern, ty, value } => {
            let val_ty = check_and_infer_expr(&value.node, value.span, env, aliases, sigs, diags);
            if let Some(ty_expr) = ty {
                let ann_ty = canonicalize_type(ty_expr, aliases);
                let target_desc = match pattern {
                    Pattern::Ident(n) => format!("assignment to '{n}'"),
                    _ => "typed assignment".to_string(),
                };
                check_value_against_expected(
                    &value.node,
                    value.span,
                    &val_ty,
                    &ann_ty,
                    &target_desc,
                    diags,
                );
                bind_pattern_type(pattern, ann_ty, env);
            } else {
                bind_pattern_type(pattern, val_ty, env);
            }
        }
        Stmt::Sample { pattern, dist } => {
            let _ = check_and_infer_expr(&dist.node, dist.span, env, aliases, sigs, diags);
            let sampled_ty = infer_sampled_domain_type(&dist.node, aliases);
            bind_pattern_type(pattern, sampled_ty, env);
        }
        Stmt::Recv {
            pattern, source, ..
        } => {
            let _ = check_and_infer_expr(&source.node, source.span, env, aliases, sigs, diags);
            bind_pattern_type(pattern, CanonType::Any, env);
        }
        Stmt::Return(Some(expr)) => {
            let expr_ty = check_and_infer_expr(&expr.node, expr.span, env, aliases, sigs, diags);
            if let Some(ret_ty) = expected_ret {
                let ctx = match fn_name {
                    Some(n) => format!("return statement in fn '{n}'"),
                    None => "return statement".to_string(),
                };
                check_value_against_expected(&expr.node, expr.span, &expr_ty, ret_ty, &ctx, diags);
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cond_ty = check_and_infer_expr(&cond.node, cond.span, env, aliases, sigs, diags);
            if cond_ty.is_concrete_non_bool() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        cond.span,
                        format!("`if` condition must be `Bool`, got `{cond_ty}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Use a boolean comparison (e.g. `x != 0`, `len(s) > 0`) as the `if` condition."),
                );
            }
            let mut then_env = env.clone();
            check_stmts_types(
                then_branch,
                &mut then_env,
                aliases,
                sigs,
                expected_ret,
                fn_name,
                diags,
            );
            let mut else_env = env.clone();
            if let Some(eb) = else_branch {
                check_stmts_types(
                    eb,
                    &mut else_env,
                    aliases,
                    sigs,
                    expected_ret,
                    fn_name,
                    diags,
                );
            }
            merge_branch_envs(env, &then_env, &else_env);
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            let cond_ty = check_and_infer_expr(&cond.node, cond.span, env, aliases, sigs, diags);
            if cond_ty.is_concrete_non_bool() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        cond.span,
                        format!("`while` condition must be `Bool`, got `{cond_ty}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Use a boolean expression as the `while` loop condition."),
                );
            }
            if let Some(ei) = expected_iters {
                let _ = check_and_infer_expr(&ei.node, ei.span, env, aliases, sigs, diags);
            }
            let mut loop_env = env.clone();
            check_stmts_types(
                body,
                &mut loop_env,
                aliases,
                sigs,
                expected_ret,
                fn_name,
                diags,
            );
            merge_single_branch_env(env, &loop_env);
        }
        Stmt::Loop { body } => {
            let mut loop_env = env.clone();
            check_stmts_types(
                body,
                &mut loop_env,
                aliases,
                sigs,
                expected_ret,
                fn_name,
                diags,
            );
            merge_single_branch_env(env, &loop_env);
        }
        Stmt::For { var, iter, body } => {
            let iter_ty = check_and_infer_expr(&iter.node, iter.span, env, aliases, sigs, diags);
            let elem_ty = match iter_ty {
                CanonType::Array(e, _) | CanonType::Set(e) => *e,
                CanonType::Bytes => CanonType::Byte,
                CanonType::Str => CanonType::Str,
                _ => CanonType::Any,
            };
            let mut loop_env = env.clone();
            bind_pattern_type(var, elem_ty, &mut loop_env);
            check_stmts_types(
                body,
                &mut loop_env,
                aliases,
                sigs,
                expected_ret,
                fn_name,
                diags,
            );
            merge_single_branch_env(env, &loop_env);
        }
        Stmt::Match { scrutinee, arms } => {
            let _ = check_and_infer_expr(&scrutinee.node, scrutinee.span, env, aliases, sigs, diags);
            for (pat, body) in arms {
                let mut arm_env = env.clone();
                bind_pattern_type(pat, CanonType::Any, &mut arm_env);
                check_stmts_types(
                    body,
                    &mut arm_env,
                    aliases,
                    sigs,
                    expected_ret,
                    fn_name,
                    diags,
                );
            }
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            let _ = check_and_infer_expr(&cond.node, cond.span, env, aliases, sigs, diags);
        }
        Stmt::Expr(e) | Stmt::Output(e) | Stmt::Yield(e) => {
            let _ = check_and_infer_expr(&e.node, e.span, env, aliases, sigs, diags);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            let _ = check_and_infer_expr(&msg.node, msg.span, env, aliases, sigs, diags);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                let _ = check_and_infer_expr(&x.node, x.span, env, aliases, sigs, diags);
            }
        }
        Stmt::Break(Some(e)) => {
            let _ = check_and_infer_expr(&e.node, e.span, env, aliases, sigs, diags);
        }
        Stmt::BigO { target, vary } => {
            let _ = check_and_infer_expr(&target.node, target.span, env, aliases, sigs, diags);
            for (vname, vexpr) in vary {
                let vty =
                    check_and_infer_expr(&vexpr.node, vexpr.span, env, aliases, sigs, diags);
                match &vexpr.node {
                    Expr::Range {
                        start,
                        end,
                        inclusive,
                    } => {
                        let st =
                            check_and_infer_expr(&start.node, start.span, env, aliases, sigs, diags);
                        let et =
                            check_and_infer_expr(&end.node, end.span, env, aliases, sigs, diags);
                        if !matches!(st, CanonType::Int | CanonType::Nat | CanonType::Any)
                            || !matches!(et, CanonType::Int | CanonType::Nat | CanonType::Any)
                        {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_TYPE_MISMATCH",
                                    OvenVerdict::Raw,
                                    vexpr.span,
                                    format!(
                                        "big_o `vary` entry `{vname}` range bounds must be `Int`, got `{st}..{et}`"
                                    ),
                                )
                                .with_cause(BurnCause::SyntaxOrTypeError)
                                .with_repair("Write an integer range such as `vary = (n: 1..16)`."),
                            );
                        } else if let Some(msg) = crate::bigo::validate_bigo_vary_range(
                            vname,
                            &start.node,
                            &end.node,
                            *inclusive,
                        ) {
                            // Kimi:RT-4-17 & Q3.8:EXT-GW5-18/19: reject reversed or huge ranges.
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_TYPE_MISMATCH",
                                    OvenVerdict::Raw,
                                    vexpr.span,
                                    msg,
                                )
                                .with_cause(BurnCause::SyntaxOrTypeError)
                                .with_repair(format!(
                                    "Use a non-reversed integer range with span <= {}, e.g. `vary = ({vname}: 1..16)`.",
                                    crate::bigo::MAX_VARY_SPAN
                                )),
                            );
                        }
                    }
                    _ if !matches!(vty, CanonType::Array(_, _) | CanonType::Any) => {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_MISMATCH",
                                OvenVerdict::Raw,
                                vexpr.span,
                                format!(
                                    "big_o `vary` entry `{vname}` must be an integer range or list, got `{vty}`"
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair("Write an integer range such as `vary = (n: 1..16)`."),
                        );
                    }
                    _ => {
                        if let CanonType::Array(elem, _) = &vty {
                            if !matches!(
                                elem.as_ref(),
                                CanonType::Int | CanonType::Nat | CanonType::Any
                            ) {
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_TYPE_MISMATCH",
                                        OvenVerdict::Raw,
                                        vexpr.span,
                                        format!(
                                            "big_o `vary` entry `{vname}` list elements must be `Int`, got `{elem}`"
                                        ),
                                    )
                                    .with_cause(BurnCause::SyntaxOrTypeError)
                                    .with_repair(
                                        "Use an integer list such as `vary = (n: [1, 4, 16])` or range `1..16`.",
                                    ),
                                );
                            }
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

pub(super) fn bind_pattern_type(pat: &Pattern, ty: CanonType, env: &mut BTreeMap<String, CanonType>) {
    match pat {
        Pattern::Ident(name) if name != "_" => {
            env.insert(name.clone(), ty);
        }
        Pattern::Tuple(ps) => {
            if let CanonType::Tuple(ts) = ty {
                for (i, p) in ps.iter().enumerate() {
                    let elem_ty = ts.get(i).cloned().unwrap_or(CanonType::Any);
                    bind_pattern_type(p, elem_ty, env);
                }
            } else {
                for p in ps {
                    bind_pattern_type(p, CanonType::Any, env);
                }
            }
        }
        Pattern::Constructor { args, .. } => {
            for p in args {
                bind_pattern_type(p, CanonType::Any, env);
            }
        }
        _ => {}
    }
}

fn merge_branch_envs(
    base: &mut BTreeMap<String, CanonType>,
    a: &BTreeMap<String, CanonType>,
    b: &BTreeMap<String, CanonType>,
) {
    let mut keys: BTreeSet<&String> = BTreeSet::new();
    keys.extend(a.keys());
    keys.extend(b.keys());
    for k in keys {
        match (a.get(k), b.get(k)) {
            (Some(ta), Some(tb)) if ta == tb => {
                base.insert(k.clone(), ta.clone());
            }
            (Some(_), Some(_)) => {
                base.insert(k.clone(), CanonType::Any);
            }
            (Some(t), None) | (None, Some(t)) => {
                if !base.contains_key(k) {
                    base.insert(k.clone(), t.clone());
                } else {
                    base.insert(k.clone(), CanonType::Any);
                }
            }
            (None, None) => {}
        }
    }
}

fn merge_single_branch_env(
    base: &mut BTreeMap<String, CanonType>,
    branch: &BTreeMap<String, CanonType>,
) {
    for (k, v) in branch {
        match base.get(k) {
            Some(prev) if prev == v => {}
            Some(_) => {
                base.insert(k.clone(), CanonType::Any);
            }
            None => {
                base.insert(k.clone(), v.clone());
            }
        }
    }
}

pub(super) fn infer_sampled_domain_type(dist: &Expr, aliases: &TypeAliasTable) -> CanonType {
    match dist {
        Expr::Ident(name) => {
            let te = TypeExpr::Named {
                path: vec![name.clone()],
                args: Vec::new(),
            };
            let c = canonicalize_type(&te, aliases);
            if matches!(c, CanonType::Named(_)) {
                CanonType::Any
            } else {
                c
            }
        }
        Expr::Call { callee, args, .. } => match callee_base_name(&callee.node) {
            Some("Bits") => {
                let w = args
                    .first()
                    .and_then(|a| eval_const_u128(&a.value.node))
                    .and_then(|v| u64::try_from(v).ok());
                CanonType::Bits(w)
            }
            Some("uniform") => args
                .first()
                .map(|a| infer_sampled_domain_type(&a.value.node, aliases))
                .unwrap_or(CanonType::Any),
            Some("bernoulli") => CanonType::Bool,
            Some("cbd" | "discrete_gauss") => CanonType::Int,
            Some("laplace") => CanonType::Float,
            _ => CanonType::Any,
        },
        _ => CanonType::Any,
    }
}

