use std::collections::BTreeMap;

use proofoven_syntax::{Expr, Pattern, ProtoStmt, Spanned, Stmt};

use crate::symbolic_msr::Term;

use super::biterm::BiTerm;
use super::lower_api::{OvenLowerCtx, UserFnDef, MAX_USER_FN_EXPANSIONS};
use super::lower_const::eval_concrete_for_iter;
use super::lower_expr::{lower_oven_expr_inner, lower_oven_expr_to_biterm};
use super::lower_stmts::{bind_local_fn_pattern, lower_oven_stmts};
use super::model::BiAction;

pub(super) fn lower_oven_proto_stmts(stmts: &[Spanned<ProtoStmt>], ctx: &mut OvenLowerCtx) {
    let mut i = 0;
    while i < stmts.len() {
        match &stmts[i].node {
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                lower_oven_proto_stmts(body, ctx);
            }
            ProtoStmt::LoopRound { var, range, body } => {
                match eval_concrete_for_iter(&range.node, ctx) {
                    Ok(items) => {
                        let prev_loop_val = ctx.loop_bindings.get(var).cloned();
                        let prev_party_bound: Vec<(String, bool)> = ctx
                            .party_bound
                            .iter()
                            .map(|(p, set)| (p.clone(), set.contains(var)))
                            .collect();
                        for item in items {
                            let item_bt = lower_oven_expr_to_biterm(&item, "", ctx);
                            ctx.loop_bindings.insert(var.clone(), item_bt);
                            for set in ctx.party_bound.values_mut() {
                                set.remove(var);
                            }
                            lower_oven_proto_stmts(body, ctx);
                        }
                        match prev_loop_val {
                            Some(v) => {
                                ctx.loop_bindings.insert(var.clone(), v);
                            }
                            None => {
                                ctx.loop_bindings.remove(var);
                            }
                        }
                        for (p, had) in prev_party_bound {
                            if let Some(set) = ctx.party_bound.get_mut(&p) {
                                if had {
                                    set.insert(var.clone());
                                } else {
                                    set.remove(var);
                                }
                            }
                        }
                    }
                    Err(reason) => ctx
                        .lowering_incomplete
                        .push(format!("unsupported LoopRound `{var}`: {reason}")),
                }
            }
            ProtoStmt::PartyBlock { party, body } => {
                ctx.ensure_party(party);
                // Consume any pending incoming messages addressed to `party` before running block.
                if let Some(incoming) = ctx.pending_in.remove(party) {
                    for (from, fields) in incoming {
                        let ch = format!("{from}_to_{party}");
                        if fields.len() == 1 {
                            let v = fields[0].clone();
                            ctx.party_bound.get_mut(party).unwrap().insert(v.clone());
                            ctx.party_actions.get_mut(party).unwrap().push(BiAction::In {
                                channel: ch,
                                var: v,
                                pattern: None,
                            });
                        } else if fields.len() > 1 {
                            let tuple_var = format!("msg_from_{from}");
                            let pat_vars: Vec<BiTerm> =
                                fields.iter().map(BiTerm::var).collect();
                            for f in &fields {
                                ctx.party_bound.get_mut(party).unwrap().insert(f.clone());
                            }
                            ctx.party_actions.get_mut(party).unwrap().push(BiAction::In {
                                channel: ch,
                                var: tuple_var,
                                pattern: Some(BiTerm::tuple(pat_vars)),
                            });
                        } else {
                            let v = format!("in_{from}");
                            ctx.party_bound.get_mut(party).unwrap().insert(v.clone());
                            ctx.party_actions.get_mut(party).unwrap().push(BiAction::In {
                                channel: ch,
                                var: v,
                                pattern: None,
                            });
                        }
                    }
                }
                lower_oven_stmts(party, body, ctx);

                // Look ahead for immediately following SendArrows from `party`.
                while i + 1 < stmts.len() {
                    if let ProtoStmt::SendArrow { from, to, msg } = &stmts[i + 1].node {
                        if from == party {
                            ctx.ensure_party(to);
                            let bt = lower_oven_expr_to_biterm(&msg.node, party, ctx);
                            let ch = format!("{from}_to_{to}");
                            ctx.party_actions.get_mut(party).unwrap().push(BiAction::Out {
                                channel: ch,
                                msg: bt,
                            });
                            let fields = oven_expr_field_names(&msg.node);
                            ctx.pending_in
                                .entry(to.clone())
                                .or_default()
                                .push((party.clone(), fields));
                            i += 1;
                            continue;
                        }
                    }
                    break;
                }
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                ctx.ensure_party(from);
                ctx.ensure_party(to);
                let bt = lower_oven_expr_to_biterm(&msg.node, from, ctx);
                let ch = format!("{from}_to_{to}");
                ctx.party_actions.get_mut(from).unwrap().push(BiAction::Out {
                    channel: ch,
                    msg: bt,
                });
                let fields = oven_expr_field_names(&msg.node);
                ctx.pending_in
                    .entry(to.clone())
                    .or_default()
                    .push((from.clone(), fields));
            }
            ProtoStmt::State(_) => {
                ctx.lowering_incomplete
                    .push("unsupported ProtoStmt::State".to_string());
            }
            ProtoStmt::OnHandler { trigger, .. } => {
                ctx.lowering_incomplete
                    .push(format!("unsupported ProtoStmt::OnHandler `{trigger}`"));
            }
            ProtoStmt::Stmt(s) => {
                ctx.lowering_incomplete
                    .push(format!("unsupported top-level ProtoStmt::Stmt ({s:?})"));
            }
        }
        i += 1;
    }
}

pub(super) fn tuple_project_biterm(base: BiTerm, idx: usize, total: usize) -> BiTerm {
    let mut cur = base;
    for _ in 0..idx {
        cur = BiTerm::snd(cur);
    }
    if idx + 1 < total {
        cur = BiTerm::fst(cur);
    }
    cur
}

pub(super) fn flatten_qualified_ident(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(id) => Some(id.clone()),
        Expr::Field { base, field } => {
            let prefix = flatten_qualified_ident(&base.node)?;
            Some(format!("{prefix}.{field}"))
        }
        _ => None,
    }
}

pub(super) fn parse_int_term(t: &Term) -> Option<i128> {
    match t {
        Term::Pub(s) => s.strip_prefix("int:").and_then(|v| v.parse::<i128>().ok()),
        _ => None,
    }
}

pub(super) fn parse_bool_term(t: &Term) -> Option<bool> {
    match t {
        Term::Pub(s) if s == "bool:true" => Some(true),
        Term::Pub(s) if s == "bool:false" => Some(false),
        _ => None,
    }
}

pub(super) fn is_typed_const_pub(t: &Term) -> bool {
    matches!(
        t,
        Term::Pub(s)
            if s.starts_with("int:")
                || s.starts_with("str:")
                || s.starts_with("bool:")
                || s.starts_with("bits:")
                || s.starts_with("hex:")
                || s.starts_with("float:")
                || s.starts_with("ident:")
    )
}

pub(super) fn is_oven_zero_biterm(bt: &BiTerm) -> bool {
    let z = |t: &Term| matches!(t, Term::Pub(s) if s == "int:0" || s == "zero");
    z(&bt.left) && z(&bt.right)
}

pub(super) fn is_pure_no_diff_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(_)
        | Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => true,
        Expr::Field { base, .. } => is_pure_no_diff_expr(&base.node),
        Expr::Tuple(es) | Expr::List(es) => es.iter().all(|e| is_pure_no_diff_expr(&e.node)),
        Expr::Unary { expr: inner, .. } => is_pure_no_diff_expr(&inner.node),
        Expr::Binary { lhs, rhs, .. } => {
            is_pure_no_diff_expr(&lhs.node) && is_pure_no_diff_expr(&rhs.node)
        }
        Expr::Call { .. } => false,
        _ => false,
    }
}

pub(super) fn map_verify_true_tag(t: Term) -> Term {
    if matches!(&t, Term::Pub(s) if s == "true") {
        Term::pub_const("bool:true")
    } else {
        t
    }
}

pub(super) fn try_inline_user_fn(
    fn_def: &UserFnDef,
    using: &[(String, Spanned<Expr>)],
    args: &[proofoven_syntax::CallArg],
    party: &str,
    caller_fn_env: Option<&BTreeMap<String, BiTerm>>,
    ctx: &mut OvenLowerCtx,
) -> BiTerm {
    if !using.is_empty() {
        ctx.lowering_incomplete.push(format!(
            "user fn `{}` uses `using` bindings and cannot be inlined",
            fn_def.name
        ));
        return BiTerm::pub_const("opaque_user_fn");
    }
    if ctx.inline_expansions_used >= MAX_USER_FN_EXPANSIONS {
        ctx.lowering_incomplete.push(format!(
            "user fn inline budget ({MAX_USER_FN_EXPANSIONS}) exceeded calling `{}`",
            fn_def.name
        ));
        return BiTerm::pub_const("opaque_user_fn");
    }
    if ctx.inline_stack.contains(&fn_def.name) {
        ctx.lowering_incomplete.push(format!(
            "recursive user fn `{}` cannot be inlined",
            fn_def.name
        ));
        return BiTerm::pub_const("opaque_user_fn");
    }
    if fn_def.body.is_empty() {
        ctx.lowering_incomplete.push(format!(
            "user fn `{}` has an empty body and cannot be inlined",
            fn_def.name
        ));
        return BiTerm::pub_const("opaque_user_fn");
    }

    // Bind positional and named arguments strictly against `fn_def.params`.
    let mut saw_named = false;
    let mut arg_exprs: Vec<Option<&Expr>> = vec![None; fn_def.params.len()];
    for (idx, a) in args.iter().enumerate() {
        if let Some(label) = &a.name {
            saw_named = true;
            let Some(pidx) = fn_def.params.iter().position(|p| p == label) else {
                ctx.lowering_incomplete.push(format!(
                    "unknown named argument `{label}` in call to user fn `{}`",
                    fn_def.name
                ));
                return BiTerm::pub_const("invalid_call");
            };
            if arg_exprs[pidx].is_some() {
                ctx.lowering_incomplete.push(format!(
                    "duplicate argument `{label}` in call to user fn `{}`",
                    fn_def.name
                ));
                return BiTerm::pub_const("invalid_call");
            }
            arg_exprs[pidx] = Some(&a.value.node);
        } else {
            if saw_named {
                ctx.lowering_incomplete.push(format!(
                    "positional argument after named argument in call to user fn `{}`",
                    fn_def.name
                ));
                return BiTerm::pub_const("invalid_call");
            }
            let Some(slot) = arg_exprs.get_mut(idx) else {
                ctx.lowering_incomplete.push(format!(
                    "user fn `{}` expects {} argument(s), got {}",
                    fn_def.name,
                    fn_def.params.len(),
                    args.len()
                ));
                return BiTerm::pub_const("invalid_call");
            };
            if slot.is_some() {
                ctx.lowering_incomplete.push(format!(
                    "duplicate argument at index {idx} in call to user fn `{}`",
                    fn_def.name
                ));
                return BiTerm::pub_const("invalid_call");
            }
            *slot = Some(&a.value.node);
        }
    }
    if let Some(missing_idx) = arg_exprs.iter().position(|a| a.is_none()) {
        ctx.lowering_incomplete.push(format!(
            "missing argument `{}` in call to user fn `{}`",
            fn_def.params[missing_idx], fn_def.name
        ));
        return BiTerm::pub_const("invalid_call");
    }

    // Validate straight-line pure shape before lowering arguments.
    let last_idx = fn_def.body.len() - 1;
    for (idx, st) in fn_def.body.iter().enumerate() {
        if idx < last_idx {
            if !matches!(&st.node, Stmt::Assign { .. }) {
                ctx.lowering_incomplete.push(format!(
                    "user fn `{}` contains non-straight-line statement `{:?}` and cannot be inlined",
                    fn_def.name, st.node
                ));
                return BiTerm::pub_const("opaque_user_fn");
            }
        } else if !matches!(&st.node, Stmt::Return(Some(_)) | Stmt::Expr(_)) {
            ctx.lowering_incomplete.push(format!(
                "user fn `{}` does not end with a pure return expression",
                fn_def.name
            ));
            return BiTerm::pub_const("opaque_user_fn");
        }
    }

    ctx.inline_expansions_used += 1;

    // Lower arguments eagerly in the caller's lexical scope (call-by-value, capture-free).
    let mut local_env: BTreeMap<String, BiTerm> = BTreeMap::new();
    for (param, aexpr) in fn_def.params.iter().zip(arg_exprs.into_iter()) {
        let bt = lower_oven_expr_inner(aexpr.unwrap(), party, caller_fn_env, ctx);
        local_env.insert(param.clone(), bt);
    }

    // Lower body in the callee's defining lexical scope, always restoring caller scope.
    let saved_scope = std::mem::replace(&mut ctx.scope, fn_def.scope.clone());
    ctx.inline_stack.push(fn_def.name.clone());
    let mut result = BiTerm::pub_const("opaque_user_fn");
    for (idx, st) in fn_def.body.iter().enumerate() {
        if idx < last_idx {
            if let Stmt::Assign { pattern, value, .. } = &st.node {
                let bt = lower_oven_expr_inner(&value.node, party, Some(&local_env), ctx);
                if let Err(err) = bind_local_fn_pattern(pattern, bt, &mut local_env) {
                    ctx.lowering_incomplete
                        .push(format!("user fn `{}`: {err}", fn_def.name));
                    ctx.inline_stack.pop();
                    ctx.scope = saved_scope;
                    return BiTerm::pub_const("opaque_user_fn");
                }
            }
        } else if let Stmt::Return(Some(e)) | Stmt::Expr(e) = &st.node {
            result = lower_oven_expr_inner(&e.node, party, Some(&local_env), ctx);
        }
    }
    ctx.inline_stack.pop();
    ctx.scope = saved_scope;
    result
}

pub(super) fn oven_callee_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{field}", oven_callee_name(&base.node)),
        _ => "call".to_string(),
    }
}

pub(super) fn oven_pattern_idents(pat: &Pattern) -> Vec<String> {
    match pat {
        Pattern::Ident(s) => vec![s.clone()],
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            ps.iter().flat_map(oven_pattern_idents).collect()
        }
        _ => Vec::new(),
    }
}

pub(super) fn oven_expr_field_names(expr: &Expr) -> Vec<String> {
    match expr {
        Expr::Ident(id) => vec![id.clone()],
        Expr::Tuple(elems) => elems
            .iter()
            .enumerate()
            .map(|(i, e)| match &e.node {
                Expr::Ident(id) => id.clone(),
                _ => format!("f{i}"),
            })
            .collect(),
        _ => Vec::new(),
    }
}
