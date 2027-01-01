use super::guards::check_binder_freshness;
use super::rules::lookup_rule_ref;
use super::subst::{
    collect_all_vars, fresh_var, has_free_var, match_pat, rename_free_var, validate_expr_limits,
};
use super::types::{
    CryptoExpr, CryptoExprStep, ExprLimitError, ExprPath, ReplayError, RewriteDir, RewriteRule,
};
use std::collections::{BTreeMap, BTreeSet};

/// Collect all variable names bound by `LetBind` / `Sample` in a rule pattern.
fn collect_pattern_binders(pat: &CryptoExpr, out: &mut BTreeSet<String>) {
    match pat {
        CryptoExpr::Var(_) | CryptoExpr::Const(_) => {}
        CryptoExpr::UnOp(_, e) => collect_pattern_binders(e, out),
        CryptoExpr::BinOp(_, l, r) => {
            collect_pattern_binders(l, out);
            collect_pattern_binders(r, out);
        }
        CryptoExpr::LetBind(x, val, body) => {
            out.insert(x.clone());
            collect_pattern_binders(val, out);
            collect_pattern_binders(body, out);
        }
        CryptoExpr::Sample(x, _, body) => {
            out.insert(x.clone());
            collect_pattern_binders(body, out);
        }
        CryptoExpr::App(_, args) => {
            for a in args {
                collect_pattern_binders(a, out);
            }
        }
    }
}

/// Meta-level rule-schema instantiation (`R3-BRG-02`): preserves pattern-bound binders
/// (such as `x`, `y` in `rw_sample_commute`) instead of alpha-renaming them away from `body`,
/// while still avoiding accidental capture for any non-pattern binder.
fn subst_rule_expr(
    subst: &BTreeMap<String, CryptoExpr>,
    expr: &CryptoExpr,
    pat_binders: &BTreeSet<String>,
) -> CryptoExpr {
    match expr {
        CryptoExpr::Var(x) => subst.get(x).cloned().unwrap_or_else(|| expr.clone()),
        CryptoExpr::Const(_) => expr.clone(),
        CryptoExpr::UnOp(op, e) => {
            CryptoExpr::UnOp(*op, Box::new(subst_rule_expr(subst, e, pat_binders)))
        }
        CryptoExpr::BinOp(op, l, r) => CryptoExpr::BinOp(
            *op,
            Box::new(subst_rule_expr(subst, l, pat_binders)),
            Box::new(subst_rule_expr(subst, r, pat_binders)),
        ),
        CryptoExpr::LetBind(x, val, body) => {
            let val_s = subst_rule_expr(subst, val, pat_binders);
            let mut inner_subst: BTreeMap<String, CryptoExpr> = BTreeMap::new();
            let mut would_capture = false;
            for (k, v) in subst {
                if k != x && has_free_var(k, body) {
                    if !pat_binders.contains(x) && has_free_var(x, v) {
                        would_capture = true;
                    }
                    inner_subst.insert(k.clone(), v.clone());
                }
            }
            if would_capture {
                let mut avoid = BTreeSet::new();
                avoid.insert(x.clone());
                collect_all_vars(body, &mut avoid);
                for v in inner_subst.values() {
                    collect_all_vars(v, &mut avoid);
                }
                let x_fresh = fresh_var(x, &avoid);
                let renamed_body = rename_free_var(x, &x_fresh, body);
                CryptoExpr::LetBind(
                    x_fresh,
                    Box::new(val_s),
                    Box::new(subst_rule_expr(&inner_subst, &renamed_body, pat_binders)),
                )
            } else {
                CryptoExpr::LetBind(
                    x.clone(),
                    Box::new(val_s),
                    Box::new(subst_rule_expr(&inner_subst, body, pat_binders)),
                )
            }
        }
        CryptoExpr::Sample(x, dist, body) => {
            let mut inner_subst: BTreeMap<String, CryptoExpr> = BTreeMap::new();
            let mut would_capture = false;
            for (k, v) in subst {
                if k != x && has_free_var(k, body) {
                    if !pat_binders.contains(x) && has_free_var(x, v) {
                        would_capture = true;
                    }
                    inner_subst.insert(k.clone(), v.clone());
                }
            }
            if would_capture {
                let mut avoid = BTreeSet::new();
                avoid.insert(x.clone());
                collect_all_vars(body, &mut avoid);
                for v in inner_subst.values() {
                    collect_all_vars(v, &mut avoid);
                }
                let x_fresh = fresh_var(x, &avoid);
                let renamed_body = rename_free_var(x, &x_fresh, body);
                CryptoExpr::Sample(
                    x_fresh,
                    dist.clone(),
                    Box::new(subst_rule_expr(&inner_subst, &renamed_body, pat_binders)),
                )
            } else {
                CryptoExpr::Sample(
                    x.clone(),
                    dist.clone(),
                    Box::new(subst_rule_expr(&inner_subst, body, pat_binders)),
                )
            }
        }
        CryptoExpr::App(f, args) => CryptoExpr::App(
            f.clone(),
            args.iter()
                .map(|a| subst_rule_expr(subst, a, pat_binders))
                .collect(),
        ),
    }
}

/// General kernel-level metavariable closedness check (`G10`, `RT-2-4`):
/// verifies that EVERY free metavariable appearing in `repl` (excluding binders introduced by
/// `LetBind` / `Sample` inside `repl`) is present in `subst`. Prevents any erasing rule from
/// being applied backward to synthesize an arbitrary variable or capture caller bindings.
fn all_free_metas_bound<'a>(
    subst: &BTreeMap<String, CryptoExpr>,
    bound: &mut BTreeSet<&'a str>,
    expr: &'a CryptoExpr,
) -> bool {
    match expr {
        CryptoExpr::Var(x) => bound.contains(x.as_str()) || subst.contains_key(x),
        CryptoExpr::Const(_) => true,
        CryptoExpr::UnOp(_, e) => all_free_metas_bound(subst, bound, e),
        CryptoExpr::BinOp(_, l, r) => {
            all_free_metas_bound(subst, bound, l) && all_free_metas_bound(subst, bound, r)
        }
        CryptoExpr::LetBind(x, val, body) => {
            if !all_free_metas_bound(subst, bound, val) {
                return false;
            }
            let inserted = bound.insert(x.as_str());
            let ok = all_free_metas_bound(subst, bound, body);
            if inserted {
                bound.remove(x.as_str());
            }
            ok
        }
        CryptoExpr::Sample(x, _, body) => {
            let inserted = bound.insert(x.as_str());
            let ok = all_free_metas_bound(subst, bound, body);
            if inserted {
                bound.remove(x.as_str());
            }
            ok
        }
        CryptoExpr::App(_, args) => args
            .iter()
            .all(|a| all_free_metas_bound(subst, bound, a)),
    }
}

/// Apply `rule` in direction `dir` at the root of `target`.
pub fn apply_rule_root(
    rule: &RewriteRule,
    dir: RewriteDir,
    target: &CryptoExpr,
) -> Option<CryptoExpr> {
    let (pat, repl) = match dir {
        RewriteDir::Forward => (&rule.lhs, &rule.rhs),
        RewriteDir::Backward => (&rule.rhs, &rule.lhs),
    };
    let mut subst = BTreeMap::new();
    if !match_pat(pat, target, &mut subst) {
        return None;
    }
    let mut repl_bound = BTreeSet::new();
    if !all_free_metas_bound(&subst, &mut repl_bound, repl) {
        return None;
    }
    if !check_binder_freshness(rule.rule_id, &subst) {
        return None;
    }
    let mut pat_binders = BTreeSet::new();
    collect_pattern_binders(pat, &mut pat_binders);
    Some(subst_rule_expr(&subst, repl, &pat_binders))
}

/// Apply `rule` in direction `dir` at subexpression addressed by `path`.
pub fn apply_rule_at(
    rule: &RewriteRule,
    dir: RewriteDir,
    path: &ExprPath,
    target: &CryptoExpr,
) -> Option<CryptoExpr> {
    match (path, target) {
        (ExprPath::Here, _) => apply_rule_root(rule, dir, target),
        (ExprPath::UnArg(rest), CryptoExpr::UnOp(op, e)) => {
            let e_new = apply_rule_at(rule, dir, rest, e)?;
            Some(CryptoExpr::UnOp(*op, Box::new(e_new)))
        }
        (ExprPath::BinL(rest), CryptoExpr::BinOp(op, l, r)) => {
            let l_new = apply_rule_at(rule, dir, rest, l)?;
            Some(CryptoExpr::BinOp(*op, Box::new(l_new), r.clone()))
        }
        (ExprPath::BinR(rest), CryptoExpr::BinOp(op, l, r)) => {
            let r_new = apply_rule_at(rule, dir, rest, r)?;
            Some(CryptoExpr::BinOp(*op, l.clone(), Box::new(r_new)))
        }
        (ExprPath::LetVal(rest), CryptoExpr::LetBind(x, val, body)) => {
            let val_new = apply_rule_at(rule, dir, rest, val)?;
            Some(CryptoExpr::LetBind(
                x.clone(),
                Box::new(val_new),
                body.clone(),
            ))
        }
        (ExprPath::LetBody(rest), CryptoExpr::LetBind(x, val, body)) => {
            let body_new = apply_rule_at(rule, dir, rest, body)?;
            Some(CryptoExpr::LetBind(
                x.clone(),
                val.clone(),
                Box::new(body_new),
            ))
        }
        (ExprPath::SampleDist(_), CryptoExpr::Sample(_, _, _)) => None,
        (ExprPath::SampleBody(rest), CryptoExpr::Sample(x, dist, body)) => {
            let body_new = apply_rule_at(rule, dir, rest, body)?;
            Some(CryptoExpr::Sample(
                x.clone(),
                dist.clone(),
                Box::new(body_new),
            ))
        }
        (ExprPath::AppArg(idx, rest), CryptoExpr::App(fn_name, args)) => {
            let arg = args.get(*idx)?;
            let arg_new = apply_rule_at(rule, dir, rest, arg)?;
            let mut args_new = args.clone();
            args_new[*idx] = arg_new;
            Some(CryptoExpr::App(fn_name.clone(), args_new))
        }
        _ => None,
    }
}

/// Replay a sequence of `CryptoExprStep`s from `lhs` to `rhs`, enforcing AST resource limits
/// at every step to prevent exponential-blowup DoS.
pub fn replay_crypto_expr_steps(
    lhs: &CryptoExpr,
    rhs: &CryptoExpr,
    steps: &[CryptoExprStep],
    max_depth: usize,
    max_nodes: usize,
) -> Result<(), ReplayError> {
    validate_expr_limits(lhs, max_depth, max_nodes).map_err(ReplayError::LimitExceeded)?;
    validate_expr_limits(rhs, max_depth, max_nodes).map_err(ReplayError::LimitExceeded)?;

    let mut cur = lhs.clone();

    for (step_index, step) in steps.iter().enumerate() {
        if step.path.depth() > max_depth {
            return Err(ReplayError::LimitExceeded(ExprLimitError::DepthExceeded {
                depth: step.path.depth(),
                max_depth,
            }));
        }
        let rule = lookup_rule_ref(&step.rule_id).ok_or_else(|| ReplayError::UnknownRule {
            step_index,
            rule_id: step.rule_id.clone(),
        })?;
        let next = apply_rule_at(rule, step.dir, &step.path, &cur).ok_or_else(|| {
            ReplayError::RuleApplicationFailed {
                step_index,
                rule_id: step.rule_id.clone(),
            }
        })?;
        validate_expr_limits(&next, max_depth, max_nodes).map_err(ReplayError::LimitExceeded)?;
        cur = next;
    }

    if cur == *rhs {
        Ok(())
    } else {
        Err(ReplayError::FinalExprMismatch)
    }
}
