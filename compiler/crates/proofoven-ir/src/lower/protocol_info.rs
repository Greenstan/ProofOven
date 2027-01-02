use proofoven_syntax::*;

use crate::types::OnHealHookIr;

use super::ast_helpers::{
    callee_base_name_of_call, expr_contains_verify_call, format_expr, push_unique,
};

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_proto_info(
    stmts: &[Spanned<ProtoStmt>],
    parties: &mut Vec<String>,
    manual_rounds: &mut usize,
    loop_rounds: &mut Vec<String>,
    has_state: &mut bool,
    has_on: &mut bool,
    has_loop: &mut bool,
    has_send_arrow: &mut bool,
    has_verify: &mut bool,
    has_replay_guard: &mut bool,
    on_heal_hooks: &mut Vec<OnHealHookIr>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(_) => *has_state = true,
            ProtoStmt::ManualRound { body, .. } => {
                *manual_rounds += 1;
                collect_proto_info(
                    body,
                    parties,
                    manual_rounds,
                    loop_rounds,
                    has_state,
                    has_on,
                    has_loop,
                    has_send_arrow,
                    has_verify,
                    has_replay_guard,
                    on_heal_hooks,
                );
            }
            ProtoStmt::LoopRound { range, body, .. } => {
                loop_rounds.push(format_expr(&range.node));
                collect_proto_info(
                    body,
                    parties,
                    manual_rounds,
                    loop_rounds,
                    has_state,
                    has_on,
                    has_loop,
                    has_send_arrow,
                    has_verify,
                    has_replay_guard,
                    on_heal_hooks,
                );
            }
            ProtoStmt::Phase { body, .. } => {
                collect_proto_info(
                    body,
                    parties,
                    manual_rounds,
                    loop_rounds,
                    has_state,
                    has_on,
                    has_loop,
                    has_send_arrow,
                    has_verify,
                    has_replay_guard,
                    on_heal_hooks,
                );
            }
            ProtoStmt::PartyBlock { party, body } => {
                push_unique(parties, party);
                collect_stmt_proto_info(body, parties, has_loop, has_verify, has_replay_guard);
            }
            ProtoStmt::SendArrow { from, to, .. } => {
                *has_send_arrow = true;
                push_unique(parties, from);
                push_unique(parties, to);
            }
            ProtoStmt::OnHandler { trigger, args, body, .. } => {
                *has_on = true;
                if trigger == "heal" {
                    on_heal_hooks.push(OnHealHookIr {
                        args: args.iter().map(|a| format_expr(&a.node)).collect(),
                        refreshes_state: stmts_refresh_state(body),
                        span: item.span,
                    });
                }
                if matches!(trigger.as_str(), "input" | "recv" | "corrupt" | "heal") {
                    if let Some(first) = args.first() {
                        if let Expr::Ident(p) = &first.node {
                            push_unique(parties, p);
                        }
                    }
                }
                collect_stmt_proto_info(body, parties, has_loop, has_verify, has_replay_guard);
            }
            ProtoStmt::Stmt(s) => {
                collect_single_stmt_proto_info(s, parties, has_loop, has_verify, has_replay_guard);
            }
        }
    }
}

/// Returns `true` if a sequence of statements (e.g., an `on_heal` hook body)
/// samples fresh randomness (`<-$`) or performs a non-trivial state update / resharing.
pub fn stmts_refresh_state(stmts: &[Spanned<Stmt>]) -> bool {
    stmts.iter().any(|s| stmt_refreshes_state(&s.node))
}

fn stmt_refreshes_state(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Sample { .. } => true,
        Stmt::Assign { value, .. } => expr_has_fresh_randomness(&value.node),
        Stmt::Expr(e) | Stmt::Output(e) | Stmt::Yield(e) => {
            expr_has_fresh_randomness(&e.node)
        }
        Stmt::Return(Some(e)) => expr_has_fresh_randomness(&e.node),
        Stmt::Send { msg, .. } | Stmt::Deliver { msg, .. } => {
            expr_has_fresh_randomness(&msg.node)
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            stmts_refresh_state(body)
        }
        Stmt::If { then_branch, else_branch, .. } => {
            stmts_refresh_state(then_branch)
                || else_branch.as_deref().is_some_and(stmts_refresh_state)
        }
        Stmt::Match { arms, .. } => arms.iter().any(|(_, b)| stmts_refresh_state(b)),
        _ => false,
    }
}

fn expr_has_fresh_randomness(expr: &Expr) -> bool {
    match expr {
        Expr::InlineSample(_) => true,
        Expr::Call { args, .. } => args.iter().any(|a| expr_has_fresh_randomness(&a.value.node)),
        Expr::Unary { expr, .. } => expr_has_fresh_randomness(&expr.node),
        Expr::Binary { lhs, rhs, .. } => {
            expr_has_fresh_randomness(&lhs.node) || expr_has_fresh_randomness(&rhs.node)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| expr_has_fresh_randomness(&x.node))
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            expr_has_fresh_randomness(&cond.node)
                || expr_has_fresh_randomness(&then_expr.node)
                || expr_has_fresh_randomness(&else_expr.node)
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => expr_has_fresh_randomness(&e.node),
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => stmts_refresh_state(stmts),
        _ => false,
    }
}

fn collect_stmt_proto_info(
    stmts: &[Spanned<Stmt>],
    parties: &mut Vec<String>,
    has_loop: &mut bool,
    has_verify: &mut bool,
    has_replay_guard: &mut bool,
) {
    for s in stmts {
        collect_single_stmt_proto_info(&s.node, parties, has_loop, has_verify, has_replay_guard);
    }
}

fn collect_single_stmt_proto_info(
    stmt: &Stmt,
    parties: &mut Vec<String>,
    has_loop: &mut bool,
    has_verify: &mut bool,
    has_replay_guard: &mut bool,
) {
    match stmt {
        Stmt::Verify { cond, abort_msg } => {
            *has_verify = true;
            if is_replay_guard_cond(&cond.node, abort_msg.as_deref()) {
                *has_replay_guard = true;
            }
        }
        Stmt::Deliver { party, .. } => push_unique(parties, party),
        Stmt::Send { to, .. } => push_unique(parties, to),
        Stmt::Expr(e) => {
            if expr_contains_verify_call(&e.node) {
                *has_verify = true;
            }
        }
        Stmt::While { body, .. } | Stmt::Loop { body } => {
            *has_loop = true;
            collect_stmt_proto_info(body, parties, has_loop, has_verify, has_replay_guard);
        }
        Stmt::For { body, .. } => {
            collect_stmt_proto_info(body, parties, has_loop, has_verify, has_replay_guard);
        }
        Stmt::If { then_branch, else_branch, .. } => {
            collect_stmt_proto_info(then_branch, parties, has_loop, has_verify, has_replay_guard);
            if let Some(eb) = else_branch {
                collect_stmt_proto_info(eb, parties, has_loop, has_verify, has_replay_guard);
            }
        }
        Stmt::Match { arms, .. } => {
            for (_, body) in arms {
                collect_stmt_proto_info(body, parties, has_loop, has_verify, has_replay_guard);
            }
        }
        _ => {}
    }
}

fn is_replay_guard_cond(cond: &Expr, _msg: Option<&str>) -> bool {
    // Structural round-freshness guard: `round == counter + 1` or `counter == round - 1`
    // over distinct place expressions (rejects literal decoys like `a == 2 - 1` and `a == a - 1`).
    fn is_place(e: &Expr) -> bool {
        matches!(e, Expr::Ident(_) | Expr::Field { .. } | Expr::Index { .. })
    }
    fn place_plus_one<'a>(e: &'a Expr) -> Option<&'a Expr> {
        match e {
            Expr::Binary { op: BinOp::Add, lhs, rhs } => {
                if matches!(lhs.node, Expr::Int(1)) && is_place(&rhs.node) {
                    Some(&rhs.node)
                } else if matches!(rhs.node, Expr::Int(1)) && is_place(&lhs.node) {
                    Some(&lhs.node)
                } else {
                    None
                }
            }
            Expr::Binary { op: BinOp::Mod, lhs, .. } => place_plus_one(&lhs.node),
            _ => None,
        }
    }
    fn place_minus_one<'a>(e: &'a Expr) -> Option<&'a Expr> {
        match e {
            Expr::Binary { op: BinOp::Sub, lhs, rhs }
                if matches!(rhs.node, Expr::Int(1)) && is_place(&lhs.node) =>
            {
                Some(&lhs.node)
            }
            Expr::Binary { op: BinOp::Mod, lhs, .. } => place_minus_one(&lhs.node),
            _ => None,
        }
    }
    fn distinct_places(a: &Expr, b: &Expr) -> bool {
        is_place(a) && is_place(b) && format_expr(a) != format_expr(b)
    }
    fn matches_cond(e: &Expr) -> bool {
        match e {
            Expr::Binary { op: BinOp::And, lhs, rhs } => {
                matches_cond(&lhs.node) || matches_cond(&rhs.node)
            }
            Expr::Binary { op: BinOp::Eq, lhs, rhs } => {
                place_plus_one(&rhs.node).is_some_and(|p| distinct_places(&lhs.node, p))
                    || place_plus_one(&lhs.node).is_some_and(|p| distinct_places(&rhs.node, p))
                    || place_minus_one(&rhs.node).is_some_and(|p| distinct_places(&lhs.node, p))
                    || place_minus_one(&lhs.node).is_some_and(|p| distinct_places(&rhs.node, p))
            }
            _ => false,
        }
    }
    matches_cond(cond)
}

pub(super) fn count_constraints(stmts: &[Spanned<Stmt>]) -> usize {
    let mut n = 0;
    for s in stmts {
        match &s.node {
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                n += count_constraints(body);
            }
            Stmt::If { then_branch, else_branch, .. } => {
                n += count_constraints(then_branch);
                if let Some(eb) = else_branch {
                    n += count_constraints(eb);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    n += count_constraints(body);
                }
            }
            Stmt::Print(_) | Stmt::Log(_) | Stmt::Time { .. } | Stmt::BigO { .. } | Stmt::Plot { .. } => {}
            _ => n += 1,
        }
    }
    n
}

pub(super) fn count_hops_and_admits(proof: &[Spanned<ProofItem>]) -> (usize, usize) {
    let mut hops = 0usize;
    let mut admits = 0usize;
    for item in proof {
        match &item.node {
            ProofItem::Case { body, .. } => {
                let (h, a) = count_hops_and_admits(body);
                hops += h;
                admits += a;
            }
            ProofItem::HopChain { hops: chain, .. } => {
                hops += chain.len();
                for step in chain {
                    if step.strategy.kind == "admit" {
                        admits += 1;
                    }
                }
            }
            ProofItem::ByStrategy(strat) => {
                if strat.kind == "admit" {
                    admits += 1;
                }
            }
            ProofItem::Stmt(Stmt::Expr(e)) => {
                if callee_base_name_of_call(&e.node) == Some("admit") {
                    admits += 1;
                }
            }
            ProofItem::Game { .. } | ProofItem::CheckBound { .. } | ProofItem::Stmt(_) => {}
        }
    }
    (hops, admits)
}
