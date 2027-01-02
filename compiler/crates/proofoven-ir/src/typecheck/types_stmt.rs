use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::callee_base_name;
use crate::type_canon::{
    CanonType, FnSig, ModSpec, TypeAliasTable, canonicalize_type, eval_const_u128, types_compatible,
};

use super::types_expr::check_and_infer_expr;
use super::types_proto_stmt::{check_expr_against_expected, check_value_against_expected};
use super::types_scope::TypeMeta;

#[allow(clippy::too_many_arguments)]
pub(super) fn check_stmts_types(
    stmts: &[Spanned<Stmt>],
    env: &mut BTreeMap<String, CanonType>,
    aliases: &TypeAliasTable,
    sigs: &BTreeMap<String, FnSig>,
    meta: &TypeMeta,
    expected_ret: Option<&CanonType>,
    fn_name: Option<&str>,
    is_tail_block: bool,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let last_idx = stmts.len().saturating_sub(1);
    for (idx, s) in stmts.iter().enumerate() {
        let is_tail = is_tail_block && idx == last_idx;
        check_stmt_types(
            &s.node,
            s.span,
            env,
            aliases,
            sigs,
            meta,
            expected_ret,
            fn_name,
            is_tail,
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
    meta: &TypeMeta,
    expected_ret: Option<&CanonType>,
    fn_name: Option<&str>,
    is_tail: bool,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match stmt {
        Stmt::Assign { pattern, ty, value } => {
            let val_ty =
                check_and_infer_expr(&value.node, value.span, env, aliases, sigs, meta, diags);
            check_pattern_place_types(pattern, env, aliases, sigs, meta, diags);
            if let Some(ty_expr) = ty {
                let ann_ty = canonicalize_type(ty_expr, aliases);
                let target_desc = match pattern {
                    Pattern::Ident(n) => format!("assignment to '{n}'"),
                    _ => "typed assignment".to_string(),
                };
                check_expr_against_expected(
                    &value.node,
                    value.span,
                    &val_ty,
                    &ann_ty,
                    &target_desc,
                    env,
                    aliases,
                    sigs,
                    meta,
                    diags,
                );
                check_tuple_destructure(pattern, &ann_ty, span, "typed assignment", diags);
                bind_pattern_type(pattern, ann_ty, env);
            } else {
                check_tuple_destructure(pattern, &val_ty, span, "assignment", diags);
                // DEEP-SYN-03 / DS:EXT-GW5-199 / DS:EXT-GW5-213: disallow silent incompatible
                // reassignment of an already-typed variable (e.g. `let mut x: Int = 1; x = "hi"`).
                if let Pattern::Ident(name) = pattern {
                    if let Some(prev_ty) = env.get(name) {
                        if !matches!(prev_ty, CanonType::Any)
                            && !matches!(val_ty, CanonType::Any)
                            && !types_compatible(&val_ty, prev_ty)
                        {
                            check_value_against_expected(
                                &value.node,
                                value.span,
                                &val_ty,
                                prev_ty,
                                &format!("reassignment to '{name}'"),
                                diags,
                            );
                            return;
                        }
                    }
                }
                bind_pattern_type(pattern, val_ty, env);
            }
        }
        Stmt::Sample { pattern, ty, dist } => {
            let _ = check_and_infer_expr(&dist.node, dist.span, env, aliases, sigs, meta, diags);
            check_pattern_place_types(pattern, env, aliases, sigs, meta, diags);
            let sampled_ty = infer_sampled_domain_type(&dist.node, aliases);
            let bound_ty = if let Some(ty_expr) = ty {
                let ann_ty = canonicalize_type(ty_expr, aliases);
                let target_desc = match pattern {
                    Pattern::Ident(n) => format!("sampled binding '{n}'"),
                    _ => "typed sample".to_string(),
                };
                check_value_against_expected(
                    &dist.node,
                    dist.span,
                    &sampled_ty,
                    &ann_ty,
                    &target_desc,
                    diags,
                );
                ann_ty
            } else {
                sampled_ty
            };
            check_tuple_destructure(pattern, &bound_ty, span, "sample binding", diags);
            bind_pattern_type(pattern, bound_ty, env);
        }
        Stmt::Recv {
            pattern,
            ty,
            source,
            ..
        } => {
            let src_ty =
                check_and_infer_expr(&source.node, source.span, env, aliases, sigs, meta, diags);
            check_pattern_place_types(pattern, env, aliases, sigs, meta, diags);
            let bound_ty = if let Some(ty_expr) = ty {
                let ann_ty = canonicalize_type(ty_expr, aliases);
                let target_desc = match pattern {
                    Pattern::Ident(n) => format!("received binding '{n}'"),
                    _ => "typed receive".to_string(),
                };
                if !matches!(src_ty, CanonType::Any) {
                    check_value_against_expected(
                        &source.node,
                        source.span,
                        &src_ty,
                        &ann_ty,
                        &target_desc,
                        diags,
                    );
                }
                ann_ty
            } else {
                CanonType::Any
            };
            check_tuple_destructure(pattern, &bound_ty, span, "receive binding", diags);
            bind_pattern_type(pattern, bound_ty, env);
        }
        Stmt::Return(Some(expr)) => {
            let expr_ty =
                check_and_infer_expr(&expr.node, expr.span, env, aliases, sigs, meta, diags);
            if let Some(ret_ty) = expected_ret {
                let ctx = match fn_name {
                    Some(n) => format!("return statement in fn '{n}'"),
                    None => "return statement".to_string(),
                };
                check_expr_against_expected(
                    &expr.node,
                    expr.span,
                    &expr_ty,
                    ret_ty,
                    &ctx,
                    env,
                    aliases,
                    sigs,
                    meta,
                    diags,
                );
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cond_ty =
                check_and_infer_expr(&cond.node, cond.span, env, aliases, sigs, meta, diags);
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
                meta,
                expected_ret,
                fn_name,
                is_tail,
                diags,
            );
            let mut else_env = env.clone();
            if let Some(eb) = else_branch {
                check_stmts_types(
                    eb,
                    &mut else_env,
                    aliases,
                    sigs,
                    meta,
                    expected_ret,
                    fn_name,
                    is_tail,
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
            let cond_ty =
                check_and_infer_expr(&cond.node, cond.span, env, aliases, sigs, meta, diags);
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
                let _ = check_and_infer_expr(&ei.node, ei.span, env, aliases, sigs, meta, diags);
            }
            let mut loop_env = env.clone();
            check_stmts_types(
                body,
                &mut loop_env,
                aliases,
                sigs,
                meta,
                expected_ret,
                fn_name,
                false,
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
                meta,
                expected_ret,
                fn_name,
                false,
                diags,
            );
            merge_single_branch_env(env, &loop_env);
        }
        Stmt::For { var, iter, body } => {
            let iter_ty =
                check_and_infer_expr(&iter.node, iter.span, env, aliases, sigs, meta, diags);
            let elem_ty = match iter_ty {
                CanonType::Array(e, _) | CanonType::Set(e) => *e,
                CanonType::Bytes => CanonType::Byte,
                CanonType::Str => CanonType::Str,
                _ => CanonType::Any,
            };
            check_tuple_destructure(var, &elem_ty, span, "`for` loop binding", diags);
            let mut loop_env = env.clone();
            bind_pattern_type(var, elem_ty, &mut loop_env);
            check_stmts_types(
                body,
                &mut loop_env,
                aliases,
                sigs,
                meta,
                expected_ret,
                fn_name,
                false,
                diags,
            );
            merge_single_branch_env(env, &loop_env);
        }
        Stmt::Match { scrutinee, arms } => {
            let scrut_ty = check_and_infer_expr(
                &scrutinee.node,
                scrutinee.span,
                env,
                aliases,
                sigs,
                meta,
                diags,
            );
            let mut arm_envs: Vec<BTreeMap<String, CanonType>> = Vec::with_capacity(arms.len());
            for (pat, body) in arms {
                let mut arm_env = env.clone();
                bind_pattern_type(pat, scrut_ty.clone(), &mut arm_env);
                check_stmts_types(
                    body,
                    &mut arm_env,
                    aliases,
                    sigs,
                    meta,
                    expected_ret,
                    fn_name,
                    is_tail,
                    diags,
                );
                arm_envs.push(arm_env);
            }
            merge_multi_branch_envs(env, &arm_envs);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            let cond_ty =
                check_and_infer_expr(&cond.node, cond.span, env, aliases, sigs, meta, diags);
            if cond_ty.is_concrete_non_bool() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        cond.span,
                        format!("assertion condition must be `Bool`, got `{cond_ty}`"),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Pass a boolean predicate to `assert`/`verify`."),
                );
            }
        }
        Stmt::Expr(e) => {
            let e_ty = check_and_infer_expr(&e.node, e.span, env, aliases, sigs, meta, diags);
            if is_tail {
                if let Some(ret_ty) = expected_ret {
                    if !matches!(ret_ty, CanonType::Unit) {
                        let ctx = match fn_name {
                            Some(n) => format!("tail return expression in fn '{n}'"),
                            None => "tail return expression".to_string(),
                        };
                        check_expr_against_expected(
                            &e.node, e.span, &e_ty, ret_ty, &ctx, env, aliases, sigs, meta, diags,
                        );
                    }
                }
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) => {
            let _ = check_and_infer_expr(&e.node, e.span, env, aliases, sigs, meta, diags);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            let _ = check_and_infer_expr(&msg.node, msg.span, env, aliases, sigs, meta, diags);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                let _ = check_and_infer_expr(&x.node, x.span, env, aliases, sigs, meta, diags);
            }
        }
        Stmt::Break(Some(e)) => {
            let _ = check_and_infer_expr(&e.node, e.span, env, aliases, sigs, meta, diags);
        }
        Stmt::BigO { target, vary } => {
            let _ = check_and_infer_expr(&target.node, target.span, env, aliases, sigs, meta, diags);
            for (vname, vexpr) in vary {
                let vty = check_and_infer_expr(
                    &vexpr.node, vexpr.span, env, aliases, sigs, meta, diags,
                );
                match &vexpr.node {
                    Expr::Range {
                        start,
                        end,
                        inclusive,
                    } => {
                        let st = check_and_infer_expr(
                            &start.node, start.span, env, aliases, sigs, meta, diags,
                        );
                        let et = check_and_infer_expr(
                            &end.node, end.span, env, aliases, sigs, meta, diags,
                        );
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

pub(super) fn check_tuple_destructure(
    pat: &Pattern,
    rhs_ty: &CanonType,
    span: Span,
    context: &str,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if let Pattern::Tuple(ps) = pat {
        match rhs_ty.strip_label() {
            CanonType::Tuple(ts) => {
                if ps.len() != ts.len() {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_MISMATCH",
                            OvenVerdict::Raw,
                            span,
                            format!(
                                "{context} tuple destructuring expects {} element(s), got {}",
                                ps.len(),
                                ts.len()
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair("Match the number of pattern bindings to the tuple arity."),
                    );
                } else {
                    for (p, t) in ps.iter().zip(ts.iter()) {
                        check_tuple_destructure(p, t, span, context, diags);
                    }
                }
            }
            CanonType::Any => {}
            CanonType::Named(n) if n == "Tuple" => {}
            other => {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "{context} cannot destructure non-tuple type `{other}` into a {}-tuple",
                            ps.len()
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Assign a tuple matching the pattern arity."),
                );
            }
        }
    }
}

fn check_pattern_place_types(
    pat: &Pattern,
    env: &BTreeMap<String, CanonType>,
    aliases: &TypeAliasTable,
    sigs: &BTreeMap<String, FnSig>,
    meta: &TypeMeta,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match pat {
        Pattern::Index { index, .. } => {
            let _ = check_and_infer_expr(
                &index.node, index.span, env, aliases, sigs, meta, diags,
            );
        }
        Pattern::Place { steps, .. } => {
            for step in steps {
                if let PlaceStep::Index(index) = step {
                    let _ = check_and_infer_expr(
                        &index.node, index.span, env, aliases, sigs, meta, diags,
                    );
                }
            }
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                check_pattern_place_types(p, env, aliases, sigs, meta, diags);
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
    // DS:EXT-GW5-213: only keep new bindings introduced on BOTH branches;
    // join types conservatively for pre-existing bindings.
    let mut keys: BTreeSet<String> = BTreeSet::new();
    keys.extend(a.keys().cloned());
    keys.extend(b.keys().cloned());
    for k in keys {
        if base.contains_key(&k) {
            let joined = match (a.get(&k), b.get(&k)) {
                (Some(ta), Some(tb)) if ta == tb => ta.clone(),
                (Some(_), Some(_)) => CanonType::Any,
                (Some(t), None) | (None, Some(t)) => t.clone(),
                (None, None) => continue,
            };
            base.insert(k, joined);
        } else if let (Some(ta), Some(tb)) = (a.get(&k), b.get(&k)) {
            let joined = if ta == tb {
                ta.clone()
            } else {
                CanonType::Any
            };
            base.insert(k, joined);
        }
    }
}

fn merge_multi_branch_envs(
    base: &mut BTreeMap<String, CanonType>,
    branches: &[BTreeMap<String, CanonType>],
) {
    if branches.is_empty() {
        return;
    }
    let mut all_keys: BTreeSet<String> = BTreeSet::new();
    for br in branches {
        all_keys.extend(br.keys().cloned());
    }
    for k in all_keys {
        if base.contains_key(&k) {
            let mut joined: Option<CanonType> = None;
            for br in branches {
                if let Some(t) = br.get(&k) {
                    joined = match joined {
                        None => Some(t.clone()),
                        Some(prev) if prev == *t => Some(prev),
                        Some(_) => Some(CanonType::Any),
                    };
                }
            }
            if let Some(j) = joined {
                base.insert(k, j);
            }
        } else if branches.iter().all(|br| br.contains_key(&k)) {
            let mut joined: Option<CanonType> = None;
            for br in branches {
                if let Some(t) = br.get(&k) {
                    joined = match joined {
                        None => Some(t.clone()),
                        Some(prev) if prev == *t => Some(prev),
                        Some(_) => Some(CanonType::Any),
                    };
                }
            }
            if let Some(j) = joined {
                base.insert(k, j);
            }
        }
    }
}

fn merge_single_branch_env(
    base: &mut BTreeMap<String, CanonType>,
    branch: &BTreeMap<String, CanonType>,
) {
    // DS:EXT-GW5-213: loop/while/for may run 0 times, so do not leak new bindings to outer scope.
    let base_keys: Vec<String> = base.keys().cloned().collect();
    for k in base_keys {
        if let Some(v) = branch.get(&k) {
            if base.get(&k) != Some(v) {
                base.insert(k, CanonType::Any);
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
            Some("Z") => {
                if let Some(first) = args.first() {
                    let m = if let Some(n) = eval_const_u128(&first.value.node) {
                        ModSpec::Const(n)
                    } else if let Expr::Ident(id) = &first.value.node {
                        ModSpec::Symbolic(id.clone())
                    } else {
                        return CanonType::Int;
                    };
                    CanonType::ZMod(m)
                } else {
                    CanonType::Int
                }
            }
            Some("F" | "GF") => {
                if let Some(first) = args.first() {
                    let m = if let Some(n) = eval_const_u128(&first.value.node) {
                        ModSpec::Const(n)
                    } else if let Expr::Ident(id) = &first.value.node {
                        ModSpec::Symbolic(id.clone())
                    } else {
                        return CanonType::Any;
                    };
                    CanonType::Field(m)
                } else {
                    CanonType::Field(ModSpec::Symbolic("p".to_string()))
                }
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

