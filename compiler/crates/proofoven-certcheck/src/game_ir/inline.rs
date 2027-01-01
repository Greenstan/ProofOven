use super::types::{loop_bound_var, GameIr, GameStmt};
use super::vars::{
    collect_stmts_all_vars, expr_free_vars, game_all_vars, stmts_has_opaque_env_effect,
    stmts_reads, stmts_writes,
};
use crate::crypto_expr::CryptoExpr;
use std::collections::BTreeSet;

fn contains_return(stmts: &[GameStmt]) -> bool {
    for stmt in stmts {
        match stmt {
            GameStmt::Return { .. } => return true,
            GameStmt::If {
                then_stmts,
                else_stmts,
                ..
            } => {
                if contains_return(then_stmts) || contains_return(else_stmts) {
                    return true;
                }
            }
            GameStmt::Loop { body, .. } => {
                if contains_return(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn stmt_closed_under(stmt: &GameStmt, bound: &BTreeSet<String>) -> (bool, BTreeSet<String>) {
    match stmt {
        GameStmt::Assign { var, expr } => {
            if !expr_free_vars(expr).iter().all(|x| bound.contains(x)) {
                return (false, bound.clone());
            }
            let mut next = bound.clone();
            next.insert(var.clone());
            (true, next)
        }
        GameStmt::Sample { var, .. } => {
            let mut next = bound.clone();
            next.insert(var.clone());
            (true, next)
        }
        GameStmt::If {
            cond,
            then_stmts,
            else_stmts,
        } => {
            if !expr_free_vars(cond).iter().all(|x| bound.contains(x)) {
                return (false, bound.clone());
            }
            let (ok_t, bound_t) = stmts_closed_under(then_stmts, bound);
            let (ok_f, bound_f) = stmts_closed_under(else_stmts, bound);
            if !ok_t || !ok_f {
                return (false, bound.clone());
            }
            let mut next = bound.clone();
            for v in bound_t.intersection(&bound_f) {
                next.insert(v.clone());
            }
            (true, next)
        }
        GameStmt::Loop {
            bound_expr,
            idx_var,
            body,
            ..
        } => {
            if let Some(bv) = loop_bound_var(bound_expr) {
                if !bound.contains(bv) {
                    return (false, bound.clone());
                }
            }
            let mut loop_bound = bound.clone();
            loop_bound.insert(idx_var.clone());
            let (ok_b, _) = stmts_closed_under(body, &loop_bound);
            (ok_b, bound.clone())
        }
        GameStmt::OracleCall { dst, args, .. } => {
            if !args
                .iter()
                .all(|a| expr_free_vars(a).iter().all(|x| bound.contains(x)))
            {
                return (false, bound.clone());
            }
            let mut next = bound.clone();
            next.insert(dst.clone());
            (true, next)
        }
        GameStmt::AdvCall {
            dst,
            args,
            read_state,
            write_state,
            ..
        } => {
            if !args
                .iter()
                .all(|a| expr_free_vars(a).iter().all(|x| bound.contains(x)))
                || !read_state.iter().all(|r| bound.contains(r))
            {
                return (false, bound.clone());
            }
            let mut next = bound.clone();
            next.insert(dst.clone());
            for w in write_state {
                next.insert(w.clone());
            }
            (true, next)
        }
        GameStmt::SetFlag { bad_flag } => {
            let mut next = bound.clone();
            next.insert(bad_flag.clone());
            (true, next)
        }
        GameStmt::Return { expr } => {
            let ok = expr_free_vars(expr).iter().all(|x| bound.contains(x));
            (ok, bound.clone())
        }
    }
}

/// Forward path-sensitive closedness check mirroring `GameIr.stmtsClosedUnder` 1-to-1 (`G9`, `RT-2-2`).
fn stmts_closed_under(stmts: &[GameStmt], bound: &BTreeSet<String>) -> (bool, BTreeSet<String>) {
    let mut cur = bound.clone();
    for stmt in stmts {
        let (ok, next) = stmt_closed_under(stmt, &cur);
        if !ok {
            return (false, next);
        }
        cur = next;
    }
    (true, cur)
}

/// Check that every variable read before being written on any path in `callee.stmts`
/// belongs to `callee.params ∪ callee.private_state` (`G9`, `RT-2-2`).
pub fn callee_is_closed(callee: &GameIr) -> bool {
    let mut bound: BTreeSet<String> = callee.params.iter().cloned().collect();
    bound.extend(callee.private_state.iter().cloned());
    stmts_closed_under(&callee.stmts, &bound).0
}

fn validate_callee_for_inlining(callee: &GameIr) -> Result<(&[GameStmt], &CryptoExpr), String> {
    let Some((last, prefix)) = callee.stmts.split_last() else {
        return Err(format!("callee `{}` has empty statement list", callee.name));
    };
    let GameStmt::Return { expr: ret_expr } = last else {
        return Err(format!(
            "callee `{}` must end with a Return statement",
            callee.name
        ));
    };
    if contains_return(prefix) {
        return Err(format!(
            "callee `{}` contains an early Return before its final statement",
            callee.name
        ));
    }
    if !callee_is_closed(callee) {
        return Err(format!(
            "callee `{}` is not closed: reads free variable outside params ∪ private_state",
            callee.name
        ));
    }
    Ok((prefix, ret_expr))
}

fn splice_callee_call(
    dst: &str,
    args: &[CryptoExpr],
    callee: &GameIr,
    prefix: &[GameStmt],
    ret_expr: &CryptoExpr,
    caller_live_after: &BTreeSet<String>,
) -> Result<Vec<GameStmt>, String> {
    if args.len() != callee.params.len() {
        return Err(format!(
            "oracle call to `{}` arity mismatch: got {} args, expected {}",
            callee.name,
            args.len(),
            callee.params.len()
        ));
    }
    // R4-PRV-01: Reject duplicate callee parameters and sequential-assignment clobbering
    // (e.g. `O_CPA(m1, m0)` with `params = ["m0", "m1"]` where `m0 = m1` clobbers `m0`
    // before `m1 = m0` evaluates).
    let mut seen_params = BTreeSet::new();
    for (i, p) in callee.params.iter().enumerate() {
        if !seen_params.insert(p.as_str()) {
            return Err(format!(
                "callee `{}` has duplicate parameter `{p}`",
                callee.name
            ));
        }
        for later_arg in &args[i + 1..] {
            if expr_free_vars(later_arg).contains(p.as_str()) {
                return Err(format!(
                    "oracle call to `{}` clobbers parameter `{p}` referenced by a later argument",
                    callee.name
                ));
            }
        }
    }
    // R4-PRV-01: Callee params and local writes must not clobber any caller variable that
    // remains live after the call site (or caller params/private state).
    let mut callee_writes = stmts_writes(prefix);
    for p in &callee.params {
        callee_writes.insert(p.clone());
    }
    for w in &callee_writes {
        if w != dst && caller_live_after.contains(w.as_str()) {
            return Err(format!(
                "oracle call to `{}` clobbers live caller variable `{w}`",
                callee.name
            ));
        }
    }

    let mut spliced = Vec::with_capacity(callee.params.len() + prefix.len() + 1);
    for (p, a) in callee.params.iter().zip(args.iter()) {
        spliced.push(GameStmt::Assign {
            var: p.clone(),
            expr: a.clone(),
        });
    }
    spliced.extend_from_slice(prefix);
    spliced.push(GameStmt::Assign {
        var: dst.to_string(),
        expr: ret_expr.clone(),
    });
    Ok(spliced)
}

/// Inline a single `OracleCall` at `stmts[idx]` with `callee`, enforcing private-state isolation
/// against `ctx_private` and variables referenced in `stmts`, matching `oracle_name`, and
/// prohibiting caller-variable clobbering.
pub fn inline_oracle_at(
    stmts: &[GameStmt],
    idx: usize,
    callee: &GameIr,
    ctx_private: &[String],
) -> Result<Vec<GameStmt>, String> {
    let Some(stmt) = stmts.get(idx) else {
        return Err(format!(
            "InlineCall stmt_idx {} out of bounds (len {})",
            idx,
            stmts.len()
        ));
    };
    let GameStmt::OracleCall {
        dst,
        oracle_name,
        args,
    } = stmt
    else {
        return Err(format!(
            "InlineCall at stmt_idx {} requires an OracleCall statement",
            idx
        ));
    };
    if callee.name != *oracle_name {
        return Err(format!(
            "InlineCall oracle_name mismatch: call targets `{}`, but callee is `{}`",
            oracle_name, callee.name
        ));
    }

    let mut seen_callee_priv = BTreeSet::new();
    for priv_v in &callee.private_state {
        if !seen_callee_priv.insert(priv_v.as_str()) {
            return Err(format!(
                "callee `{}` has duplicate private_state `{}`",
                callee.name, priv_v
            ));
        }
    }

    let mut ctx_vars: BTreeSet<String> = ctx_private.iter().cloned().collect();
    collect_stmts_all_vars(stmts, &mut ctx_vars);
    for priv_v in &callee.private_state {
        if ctx_vars.contains(priv_v.as_str()) {
            return Err(format!(
                "private_state_leak: callee `{}` private variable `{}` collides with caller context",
                callee.name, priv_v
            ));
        }
    }

    // G9 (`RT-2-3`): 1-to-1 parity with Lean `GameIr.inlineOracleAt` — require the entire
    // callee footprint `(callee.params ∪ callee.private_state ∪ stmts_writes(callee.stmts))`
    // to be strictly disjoint from `(stmts_all_vars(stmts) ∪ ctx_private)`.
    let mut callee_footprint = stmts_writes(&callee.stmts);
    for p in &callee.params {
        callee_footprint.insert(p.clone());
    }
    for pv in &callee.private_state {
        callee_footprint.insert(pv.clone());
    }
    for w in &callee_footprint {
        if ctx_vars.contains(w.as_str()) {
            return Err(format!(
                "oracle call to `{}` footprint variable `{w}` collides with caller variables",
                callee.name
            ));
        }
    }

    let tail = &stmts[idx + 1..];
    let leaks_scope = stmts_has_opaque_env_effect(tail)
        && (!callee.params.is_empty() || stmts_writes(&callee.stmts).iter().any(|w| w != dst));
    if leaks_scope {
        return Err(format!(
            "InlineCall rejected: callee `{}` introduces params/locals that leak into full GameEnv before a later OracleCall/AdvCall",
            callee.name
        ));
    }

    let mut caller_live_after: BTreeSet<String> = ctx_private.iter().cloned().collect();
    caller_live_after.extend(stmts_reads(tail));

    let (prefix, ret_expr) = validate_callee_for_inlining(callee)?;
    let spliced = splice_callee_call(dst, args, callee, prefix, ret_expr, &caller_live_after)?;

    let mut out = Vec::with_capacity(stmts.len() + spliced.len());
    out.extend_from_slice(&stmts[..idx]);
    out.extend(spliced);
    out.extend_from_slice(tail);
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn inline_calls_recursive(
    stmts: &[GameStmt],
    oracle_name: &str,
    callee: &GameIr,
    prefix: &[GameStmt],
    ret_expr: &CryptoExpr,
    outer_live: &BTreeSet<String>,
    in_loop: bool,
    count: &mut usize,
) -> Result<Vec<GameStmt>, String> {
    let mut out = Vec::with_capacity(stmts.len());
    for (idx, stmt) in stmts.iter().enumerate() {
        let mut live_after = outer_live.clone();
        live_after.extend(stmts_reads(&stmts[idx + 1..]));
        match stmt {
            GameStmt::OracleCall {
                dst,
                oracle_name: call_name,
                args,
            } if call_name == oracle_name => {
                // R4-PRV-02: Forbid inlining a single-challenge / stateless oracle inside a loop
                // (prevents N-iteration amplification at 1*Adv cost).
                if in_loop {
                    return Err(format!(
                        "oracle `{oracle_name}` cannot be inlined inside a Loop without explicit multi-query accounting"
                    ));
                }
                let spliced = splice_callee_call(dst, args, callee, prefix, ret_expr, &live_after)?;
                *count += 1;
                // R4-PRV-02: Forbid uncharged multi-call amplification and stateless PRF two-time-pad.
                if *count > 1 {
                    return Err(format!(
                        "oracle `{oracle_name}` called {} times: multi-call / stateful oracle inlining is unsupported in ReductionV2",
                        *count
                    ));
                }
                out.extend(spliced);
            }
            GameStmt::If {
                cond,
                then_stmts,
                else_stmts,
            } => {
                let t = inline_calls_recursive(
                    then_stmts,
                    oracle_name,
                    callee,
                    prefix,
                    ret_expr,
                    &live_after,
                    in_loop,
                    count,
                )?;
                let e = inline_calls_recursive(
                    else_stmts,
                    oracle_name,
                    callee,
                    prefix,
                    ret_expr,
                    &live_after,
                    in_loop,
                    count,
                )?;
                out.push(GameStmt::If {
                    cond: cond.clone(),
                    then_stmts: t,
                    else_stmts: e,
                });
            }
            GameStmt::Loop {
                bound_expr,
                bound_val,
                idx_var,
                body,
            } => {
                let b = inline_calls_recursive(
                    body,
                    oracle_name,
                    callee,
                    prefix,
                    ret_expr,
                    &live_after,
                    true,
                    count,
                )?;
                out.push(GameStmt::Loop {
                    bound_expr: bound_expr.clone(),
                    bound_val: *bound_val,
                    idx_var: idx_var.clone(),
                    body: b,
                });
            }
            other => out.push(other.clone()),
        }
    }
    Ok(out)
}

/// Inline ALL `OracleCall`s to `oracle_name` inside `ctx` (recursively into `If`/`Loop`)
/// with `callee`, enforcing strict private-state isolation (`callee.private_state ∩ game_all_vars(ctx) == ∅`),
/// no caller-variable clobbering, single non-loop invocation, and at least one matching call site.
pub fn inline_all_oracle_calls(
    ctx: &GameIr,
    oracle_name: &str,
    callee: &GameIr,
) -> Result<GameIr, String> {
    if oracle_name.trim().is_empty() {
        return Err("oracle_name must be non-empty".to_string());
    }

    let mut seen_ctx_priv = BTreeSet::new();
    for pv in &ctx.private_state {
        if !seen_ctx_priv.insert(pv.as_str()) {
            return Err(format!(
                "reduction context `{}` has duplicate private_state `{pv}`",
                ctx.name
            ));
        }
    }
    let mut seen_callee_priv = BTreeSet::new();
    for pv in &callee.private_state {
        if !seen_callee_priv.insert(pv.as_str()) {
            return Err(format!(
                "callee `{}` has duplicate private_state `{pv}`",
                callee.name
            ));
        }
    }

    let ctx_vars = game_all_vars(ctx);
    for priv_v in &callee.private_state {
        if ctx_vars.contains(priv_v.as_str()) {
            return Err(format!(
                "private_state_leak: reduction context `{}` accesses assumption private variable `{}`",
                ctx.name, priv_v
            ));
        }
    }

    let mut outer_live: BTreeSet<String> = ctx.params.iter().cloned().collect();
    outer_live.extend(ctx.private_state.iter().cloned());

    let (prefix, ret_expr) = validate_callee_for_inlining(callee)?;
    let mut inlined_count = 0usize;
    let new_stmts = inline_calls_recursive(
        &ctx.stmts,
        oracle_name,
        callee,
        prefix,
        ret_expr,
        &outer_live,
        false,
        &mut inlined_count,
    )?;

    if inlined_count == 0 {
        return Err(format!(
            "reduction context `{}` contains no OracleCall to `{}`",
            ctx.name, oracle_name
        ));
    }

    let mut private_state = ctx.private_state.clone();
    private_state.extend(callee.private_state.iter().cloned());

    Ok(GameIr {
        name: ctx.name.clone(),
        params: ctx.params.clone(),
        private_state,
        stmts: new_stmts,
    })
}
