use std::collections::BTreeMap;

use proofoven_ir::call_schema::{
    classify_verify_owner_with_schemes, resolve_call_args_aead_flex, VerifyKind,
};
use proofoven_syntax::{BinOp, Expr, Pattern, Spanned, Stmt, UnaryOp};

use super::biterm::BiTerm;
use super::lower_api::{OvenLowerCtx, MAX_BOOL_SPLIT_DEPTH};
use super::lower_const::{
    eval_concrete_for_iter, eval_decidable_cond, extract_singleton_dist_expr,
};
use super::lower_expr::lower_oven_expr_to_biterm;
use super::lower_proto::{
    oven_callee_name, oven_expr_field_names, oven_pattern_idents, tuple_project_biterm,
};
use super::model::BiAction;

fn bind_oven_pattern_value(
    party: &str,
    pattern: &Pattern,
    bt: BiTerm,
    ctx: &mut OvenLowerCtx,
) {
    match pattern {
        Pattern::Ident(v) => {
            ctx.party_bound.get_mut(party).unwrap().insert(v.clone());
            ctx.party_actions.get_mut(party).unwrap().push(BiAction::Let {
                var: v.clone(),
                expr: bt,
            });
        }
        Pattern::Tuple(ps) if ps.len() > 1 => {
            let total = ps.len();
            for (idx, subpat) in ps.iter().enumerate() {
                let proj = tuple_project_biterm(bt.clone(), idx, total);
                bind_oven_pattern_value(party, subpat, proj, ctx);
            }
        }
        Pattern::Wildcard => {}
        other => {
            let idents = oven_pattern_idents(other);
            if idents.len() == 1 {
                let v = idents[0].clone();
                ctx.party_bound.get_mut(party).unwrap().insert(v.clone());
                ctx.party_actions
                    .get_mut(party)
                    .unwrap()
                    .push(BiAction::Let { var: v, expr: bt });
            } else if idents.len() > 1 {
                let total = idents.len();
                for (idx, v) in idents.into_iter().enumerate() {
                    let proj = tuple_project_biterm(bt.clone(), idx, total);
                    ctx.party_bound.get_mut(party).unwrap().insert(v.clone());
                    ctx.party_actions
                        .get_mut(party)
                        .unwrap()
                        .push(BiAction::Let { var: v, expr: proj });
                }
            } else {
                ctx.lowering_incomplete
                    .push(format!("unsupported binding pattern in `{party}`: {other:?}"));
            }
        }
    }
}

pub(super) fn bind_local_fn_pattern(pattern: &Pattern, bt: BiTerm, env: &mut BTreeMap<String, BiTerm>) -> Result<(), String> {
    match pattern {
        Pattern::Ident(v) => {
            env.insert(v.clone(), bt);
            Ok(())
        }
        Pattern::Tuple(ps) if ps.len() > 1 => {
            let total = ps.len();
            for (idx, subpat) in ps.iter().enumerate() {
                let proj = tuple_project_biterm(bt.clone(), idx, total);
                bind_local_fn_pattern(subpat, proj, env)?;
            }
            Ok(())
        }
        Pattern::Wildcard => Ok(()),
        other => Err(format!("unsupported binding pattern `{other:?}` in user fn")),
    }
}

fn lower_oven_cond(
    cond: &Expr,
    party: &str,
    ctx: &mut OvenLowerCtx,
) -> (BiTerm, BiTerm, bool) {
    if let Some(b) = eval_decidable_cond(cond, party, None, ctx) {
        return (
            BiTerm::pub_const("bool:true"),
            BiTerm::pub_const("bool:true"),
            !b,
        );
    }
    match cond {
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => {
            let (l, r, neg) = lower_oven_cond(&inner.node, party, ctx);
            (l, r, !neg)
        }
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => (
            lower_oven_expr_to_biterm(&lhs.node, party, ctx),
            lower_oven_expr_to_biterm(&rhs.node, party, ctx),
            false,
        ),
        Expr::Binary {
            op: BinOp::Ne,
            lhs,
            rhs,
        } => (
            lower_oven_expr_to_biterm(&lhs.node, party, ctx),
            lower_oven_expr_to_biterm(&rhs.node, party, ctx),
            true,
        ),
        Expr::Ident(_) | Expr::Field { .. } => (
            lower_oven_expr_to_biterm(cond, party, ctx),
            BiTerm::pub_const("bool:true"),
            false,
        ),
        Expr::Call {
            callee,
            using,
            args,
        } => {
            let name = oven_callee_name(&callee.node);
            if ctx.lookup_scoped_fn(&name).is_none()
                && using.is_empty()
                && classify_verify_owner_with_schemes(&name, &ctx.schemes) == VerifyKind::Mac
            {
                return match resolve_call_args_aead_flex(&name, args) {
                    Ok(ordered) if ordered.len() == 3 => {
                        let k = lower_oven_expr_to_biterm(ordered[0], party, ctx);
                        let m = lower_oven_expr_to_biterm(ordered[1], party, ctx);
                        let t = lower_oven_expr_to_biterm(ordered[2], party, ctx);
                        (t, BiTerm::kdf(vec![k, m]).normalize(), false)
                    }
                    Ok(ordered) => {
                        ctx.lowering_incomplete.push(format!(
                            "unsupported arity ({}) for `{name}` in `{party}`",
                            ordered.len()
                        ));
                        (
                            BiTerm::pub_const("invalid_call"),
                            BiTerm::pub_const("bool:true"),
                            false,
                        )
                    }
                    Err(reason) => {
                        ctx.lowering_incomplete.push(format!(
                            "invalid call arguments for `{name}` in `{party}`: {reason}"
                        ));
                        (
                            BiTerm::pub_const("invalid_call"),
                            BiTerm::pub_const("bool:true"),
                            false,
                        )
                    }
                };
            }
            let tail_lc = name
                .rsplit('.')
                .next()
                .unwrap_or("")
                .to_ascii_lowercase();
            let bt = lower_oven_expr_to_biterm(cond, party, ctx);
            if classify_verify_owner_with_schemes(&name, &ctx.schemes) != VerifyKind::Signature
                && tail_lc != "diff"
                && ctx.lookup_scoped_fn(&name).is_none()
            {
                // Already marked lowering_incomplete if unknown; ensure condition is flagged.
                ctx.lowering_incomplete
                    .push(format!("unmodeled call condition `{name}` in `{party}`"));
            }
            (bt, BiTerm::pub_const("bool:true"), false)
        }
        other => {
            ctx.lowering_incomplete
                .push(format!("unmodeled guard/condition in `{party}`: {other:?}"));
            let l = lower_oven_expr_to_biterm(other, party, ctx);
            (l, BiTerm::pub_const("bool:true"), false)
        }
    }
}

fn lower_oven_guard_stmt(
    cond: &Expr,
    party: &str,
    ctx: &mut OvenLowerCtx,
    depth: usize,
) {
    if depth >= MAX_BOOL_SPLIT_DEPTH {
        ctx.lowering_incomplete
            .push(format!("guard boolean nesting exceeded limit in `{party}`"));
        return;
    }
    if let Expr::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = cond
    {
        if eval_decidable_cond(cond, party, None, ctx).is_none() {
            lower_oven_guard_stmt(&lhs.node, party, ctx, depth + 1);
            lower_oven_guard_stmt(&rhs.node, party, ctx, depth + 1);
            return;
        }
    }
    let (lhs, rhs, negate) = lower_oven_cond(cond, party, ctx);
    ctx.party_actions
        .get_mut(party)
        .unwrap()
        .push(BiAction::Guard { lhs, rhs, negate });
}

fn lower_oven_if_stmt(
    cond: &Expr,
    then_branch: &[Spanned<Stmt>],
    else_branch: Option<&[Spanned<Stmt>]>,
    party: &str,
    ctx: &mut OvenLowerCtx,
    depth: usize,
) -> Vec<BiAction> {
    if depth >= MAX_BOOL_SPLIT_DEPTH {
        ctx.lowering_incomplete
            .push(format!("if boolean nesting exceeded limit in `{party}`"));
        return Vec::new();
    }
    if let Some(b) = eval_decidable_cond(cond, party, None, ctx) {
        let saved = std::mem::take(ctx.party_actions.get_mut(party).unwrap());
        if b {
            lower_oven_stmts(party, then_branch, ctx);
        } else if let Some(eb) = else_branch {
            lower_oven_stmts(party, eb, ctx);
        }
        let branch_acts = std::mem::take(ctx.party_actions.get_mut(party).unwrap());
        let mut acts = saved;
        acts.extend(branch_acts);
        return acts;
    }
    match cond {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            let saved = std::mem::take(ctx.party_actions.get_mut(party).unwrap());
            let saved_bound = ctx.party_bound.get(party).cloned().unwrap_or_default();
            let (l, r, swap) = lower_oven_cond(&lhs.node, party, ctx);
            let inner_then =
                lower_oven_if_stmt(&rhs.node, then_branch, else_branch, party, ctx, depth + 1);
            let then_bound = ctx.party_bound.get(party).cloned().unwrap_or_default();
            *ctx.party_bound.get_mut(party).unwrap() = saved_bound.clone();
            let _ = std::mem::take(ctx.party_actions.get_mut(party).unwrap());
            if let Some(eb) = else_branch {
                lower_oven_stmts(party, eb, ctx);
            }
            let else_acts = std::mem::take(ctx.party_actions.get_mut(party).unwrap());
            let else_bound = ctx.party_bound.get(party).cloned().unwrap_or_default();
            let mut merged_bound = saved_bound;
            if else_branch.is_some() {
                merged_bound.extend(then_bound.intersection(&else_bound).cloned());
            }
            *ctx.party_bound.get_mut(party).unwrap() = merged_bound;
            let (tb, eb) = if swap {
                (else_acts, inner_then)
            } else {
                (inner_then, else_acts)
            };
            let mut acts = saved;
            acts.push(BiAction::IfElse {
                lhs: l,
                rhs: r,
                then_branch: tb,
                else_branch: eb,
            });
            acts
        }
        Expr::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => {
            let saved = std::mem::take(ctx.party_actions.get_mut(party).unwrap());
            let saved_bound = ctx.party_bound.get(party).cloned().unwrap_or_default();
            let (l, r, swap) = lower_oven_cond(&lhs.node, party, ctx);
            lower_oven_stmts(party, then_branch, ctx);
            let then_acts = std::mem::take(ctx.party_actions.get_mut(party).unwrap());
            let then_bound = ctx.party_bound.get(party).cloned().unwrap_or_default();
            *ctx.party_bound.get_mut(party).unwrap() = saved_bound.clone();
            let inner_else =
                lower_oven_if_stmt(&rhs.node, then_branch, else_branch, party, ctx, depth + 1);
            let else_bound = ctx.party_bound.get(party).cloned().unwrap_or_default();
            let mut merged_bound = saved_bound;
            if else_branch.is_some() {
                merged_bound.extend(then_bound.intersection(&else_bound).cloned());
            }
            *ctx.party_bound.get_mut(party).unwrap() = merged_bound;
            let (tb, eb) = if swap {
                (inner_else, then_acts)
            } else {
                (then_acts, inner_else)
            };
            let mut acts = saved;
            acts.push(BiAction::IfElse {
                lhs: l,
                rhs: r,
                then_branch: tb,
                else_branch: eb,
            });
            acts
        }
        _ => {
            let (l, r, swap) = lower_oven_cond(cond, party, ctx);
            let saved = std::mem::take(ctx.party_actions.get_mut(party).unwrap());
            let saved_bound = ctx.party_bound.get(party).cloned().unwrap_or_default();
            lower_oven_stmts(party, then_branch, ctx);
            let then_acts = std::mem::take(ctx.party_actions.get_mut(party).unwrap());
            let then_bound = ctx.party_bound.get(party).cloned().unwrap_or_default();
            *ctx.party_bound.get_mut(party).unwrap() = saved_bound.clone();
            if let Some(eb) = else_branch {
                lower_oven_stmts(party, eb, ctx);
            }
            let else_acts = std::mem::take(ctx.party_actions.get_mut(party).unwrap());
            let else_bound = ctx.party_bound.get(party).cloned().unwrap_or_default();
            let mut merged_bound = saved_bound;
            if else_branch.is_some() {
                merged_bound.extend(then_bound.intersection(&else_bound).cloned());
            }
            *ctx.party_bound.get_mut(party).unwrap() = merged_bound;
            let (tb, eb) = if swap {
                (else_acts, then_acts)
            } else {
                (then_acts, else_acts)
            };
            let mut acts = saved;
            acts.push(BiAction::IfElse {
                lhs: l,
                rhs: r,
                then_branch: tb,
                else_branch: eb,
            });
            acts
        }
    }
}

pub(super) fn lower_oven_stmts(party: &str, stmts: &[Spanned<Stmt>], ctx: &mut OvenLowerCtx) {
    for s in stmts {
        match &s.node {
            Stmt::Sample { pattern, dist, .. } => {
                if let Some(singleton_expr) = extract_singleton_dist_expr(&dist.node, party, ctx) {
                    let bt = lower_oven_expr_to_biterm(&singleton_expr, party, ctx);
                    bind_oven_pattern_value(party, pattern, bt, ctx);
                } else {
                    for ident in oven_pattern_idents(pattern) {
                        ctx.party_bound.get_mut(party).unwrap().insert(ident.clone());
                        ctx.party_actions
                            .get_mut(party)
                            .unwrap()
                            .push(BiAction::New { var: ident });
                    }
                }
            }
            Stmt::Assign { pattern, value, .. } => {
                let bt = lower_oven_expr_to_biterm(&value.node, party, ctx);
                bind_oven_pattern_value(party, pattern, bt, ctx);
            }
            Stmt::Send { msg, to } => {
                ctx.ensure_party(to);
                let bt = lower_oven_expr_to_biterm(&msg.node, party, ctx);
                ctx.party_actions
                    .get_mut(party)
                    .unwrap()
                    .push(BiAction::Out {
                        channel: format!("{party}_to_{to}"),
                        msg: bt,
                    });
                let fields = oven_expr_field_names(&msg.node);
                ctx.pending_in
                    .entry(to.clone())
                    .or_default()
                    .push((party.to_string(), fields));
            }
            Stmt::Output(expr) => {
                let bt = lower_oven_expr_to_biterm(&expr.node, party, ctx);
                ctx.party_actions
                    .get_mut(party)
                    .unwrap()
                    .push(BiAction::Out {
                        channel: "pub".to_string(),
                        msg: bt,
                    });
            }
            Stmt::Leak(args) => {
                for a in args {
                    let bt = lower_oven_expr_to_biterm(&a.value.node, party, ctx);
                    ctx.party_actions
                        .get_mut(party)
                        .unwrap()
                        .push(BiAction::Out {
                            channel: "leak".to_string(),
                            msg: bt,
                        });
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                lower_oven_guard_stmt(&cond.node, party, ctx, 0);
            }
            Stmt::For { var, iter, body } => match eval_concrete_for_iter(&iter.node, ctx) {
                Ok(items) => {
                    for item in items {
                        let item_bt = lower_oven_expr_to_biterm(&item, party, ctx);
                        bind_oven_pattern_value(party, var, item_bt, ctx);
                        lower_oven_stmts(party, body, ctx);
                    }
                }
                Err(reason) => ctx.lowering_incomplete.push(reason),
            },
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let acts = lower_oven_if_stmt(
                    &cond.node,
                    then_branch,
                    else_branch.as_deref(),
                    party,
                    ctx,
                    0,
                );
                *ctx.party_actions.get_mut(party).unwrap() = acts;
            }
            Stmt::While { .. } => ctx
                .lowering_incomplete
                .push(format!("unsupported Stmt::While in `{party}`")),
            Stmt::Loop { .. } => ctx
                .lowering_incomplete
                .push(format!("unsupported Stmt::Loop in `{party}`")),
            Stmt::Match { .. } => ctx
                .lowering_incomplete
                .push(format!("unsupported Stmt::Match in `{party}`")),
            Stmt::Return(_) => ctx
                .lowering_incomplete
                .push(format!("unsupported Stmt::Return in `{party}`")),
            Stmt::Recv { .. } => ctx
                .lowering_incomplete
                .push(format!("unsupported Stmt::Recv in `{party}`")),
            Stmt::Deliver { .. } => ctx
                .lowering_incomplete
                .push(format!("unsupported Stmt::Deliver in `{party}`")),
            other => ctx
                .lowering_incomplete
                .push(format!("unsupported Stmt in `{party}`: {other:?}")),
        }
    }
}
