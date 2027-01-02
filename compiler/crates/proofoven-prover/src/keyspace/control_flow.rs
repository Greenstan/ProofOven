//! Helper function return-entropy evaluation and control-flow return collection.

use std::collections::BTreeSet;

use proofoven_syntax::{Expr, Spanned, Stmt};

use super::entropy_val::{
    canonical_expr_key, cutoff_entropy, merge_entropy_envs, merge_entropy_val, EntropyEnv,
    EntropyVal,
};
use super::expr_entropy::expr_entropy_val;
use super::pattern_bind::{
    bind_match_pattern_from_val, collect_pattern_idents, record_assign_pattern,
    record_sample_pattern, restore_pattern_scoped_vars,
};
use super::type_dist::callee_root_name;
use super::{FnDefs, NumericEnv, TypeAliasEnv, MAX_HELPER_DEPTH};

pub(super) fn eval_fn_return_entropy(
    callee_expr: &Expr,
    args: &[proofoven_syntax::CallArg],
    caller_entropy: &EntropyEnv,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
    depth: usize,
) -> Option<EntropyVal> {
    let full = callee_root_name(callee_expr)?;
    let (params, body) = fn_defs.get(&full).or_else(|| {
        if full.contains('.') {
            None
        } else {
            fn_defs.get(full.as_str())
        }
    })?;
    if depth >= MAX_HELPER_DEPTH {
        // DS:EXT-GW5-14 / Kimi:RT-7-3: fail closed at helper depth cutoff
        // instead of returning `None` (which fell back to nominal 128 bits).
        return Some(cutoff_entropy(Some(canonical_expr_key(callee_expr))));
    }
    let mut fn_env = EntropyEnv::new();
    let mut pos_idx = 0usize;
    for arg in args {
        let bound_name = if let Some(n) = &arg.name {
            params.iter().find(|p| &p.name == n).map(|p| p.name.clone())
        } else {
            let p = params.get(pos_idx).map(|p| p.name.clone());
            pos_idx += 1;
            p
        };
        if let Some(pname) = bound_name {
            if let Some(ev) = expr_entropy_val(
                &arg.value.node,
                caller_entropy,
                env,
                aliases,
                fn_defs,
                depth + 1,
            ) {
                fn_env.insert(pname, ev);
            }
        }
    }
    let mut returns = Vec::new();
    let mut next_id = 0usize;
    let ns = format!("fn#{depth}#");
    let mut dummy_keys = Vec::new();
    collect_fn_returns(
        body,
        &mut fn_env,
        env,
        aliases,
        fn_defs,
        depth + 1,
        &ns,
        &mut next_id,
        &mut dummy_keys,
        &mut returns,
    );
    let mut merged: Option<EntropyVal> = None;
    for r in returns {
        merged = Some(match merged {
            Some(prev) => merge_entropy_val(&prev, &r),
            None => r,
        });
    }
    merged
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_fn_returns(
    stmts: &[Spanned<Stmt>],
    entropy: &mut EntropyEnv,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
    depth: usize,
    ns: &str,
    next_sample_id: &mut usize,
    out_keys: &mut Vec<f64>,
    returns: &mut Vec<EntropyVal>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, ty, value } => {
                record_assign_pattern(
                    pattern,
                    ty.as_ref(),
                    &value.node,
                    entropy,
                    env,
                    aliases,
                    fn_defs,
                    depth,
                );
            }
            Stmt::Recv { pattern, source, .. } => {
                record_assign_pattern(
                    pattern,
                    None,
                    &source.node,
                    entropy,
                    env,
                    aliases,
                    fn_defs,
                    depth,
                );
            }
            Stmt::Sample { pattern, dist, .. } => {
                record_sample_pattern(pattern, &dist.node, env, ns, next_sample_id, entropy);
            }
            Stmt::Return(Some(e)) => {
                if let Some(ev) = expr_entropy_val(&e.node, entropy, env, aliases, fn_defs, depth) {
                    returns.push(ev);
                }
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                let mut then_env = entropy.clone();
                collect_fn_returns(
                    then_branch,
                    &mut then_env,
                    env,
                    aliases,
                    fn_defs,
                    depth,
                    ns,
                    next_sample_id,
                    out_keys,
                    returns,
                );
                let mut else_env = entropy.clone();
                if let Some(eb) = else_branch {
                    collect_fn_returns(
                        eb,
                        &mut else_env,
                        env,
                        aliases,
                        fn_defs,
                        depth,
                        ns,
                        next_sample_id,
                        out_keys,
                        returns,
                    );
                }
                *entropy = merge_entropy_envs(entropy, &[then_env, else_env]);
            }
            Stmt::Match { scrutinee, arms } => {
                if !arms.is_empty() {
                    let scrut_ev =
                        expr_entropy_val(&scrutinee.node, entropy, env, aliases, fn_defs, depth);
                    let mut branch_envs = Vec::with_capacity(arms.len());
                    for (pat, body) in arms {
                        let mut arm_env = entropy.clone();
                        let mut pat_vars = BTreeSet::new();
                        collect_pattern_idents(pat, &mut pat_vars);
                        bind_match_pattern_from_val(
                            pat,
                            &scrutinee.node,
                            scrut_ev.as_ref(),
                            &mut arm_env,
                            env,
                            aliases,
                            fn_defs,
                            depth,
                        );
                        collect_fn_returns(
                            body,
                            &mut arm_env,
                            env,
                            aliases,
                            fn_defs,
                            depth,
                            ns,
                            next_sample_id,
                            out_keys,
                            returns,
                        );
                        restore_pattern_scoped_vars(&mut arm_env, entropy, &pat_vars);
                        branch_envs.push(arm_env);
                    }
                    *entropy = merge_entropy_envs(entropy, &branch_envs);
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                let mut loop_env = entropy.clone();
                collect_fn_returns(
                    body,
                    &mut loop_env,
                    env,
                    aliases,
                    fn_defs,
                    depth,
                    ns,
                    next_sample_id,
                    out_keys,
                    returns,
                );
                *entropy = merge_entropy_envs(entropy, &[entropy.clone(), loop_env]);
            }
            _ => {}
        }
    }
}
