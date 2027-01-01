//! Sound pRHL step synthesis over concrete `GameIr`s.

use super::convert::convert_deep_expr;
use crate::crypto_expr::{
    find_rewrite_path, sexp_to_deep_crypto_expr, RewriteDir as BridgeRewriteDir,
};
use proofoven_certcheck::{
    apply_prhl_step, apply_rule_at, lookup_rule_ref, replay_prhl_steps, CheckLimits, CryptoExpr,
    CryptoExprStep, ExprPath, GameIr, GameStmt, PrhlStep, RewriteDir,
};

fn convert_rewrite_steps_to_prhl(
    trace: &proofoven_rewrite::RewriteProofTrace,
) -> Option<(CryptoExpr, CryptoExpr, Vec<CryptoExprStep>)> {
    if trace.lhs.trim().is_empty() || trace.rhs.trim().is_empty() {
        return None;
    }
    let lhs_deep = sexp_to_deep_crypto_expr(&trace.lhs);
    let rhs_deep = sexp_to_deep_crypto_expr(&trace.rhs);
    let lhs = convert_deep_expr(&lhs_deep);
    let rhs = convert_deep_expr(&rhs_deep);

    let mut steps = Vec::with_capacity(trace.steps.len());
    for st in &trace.steps {
        let bridge_dir = BridgeRewriteDir::from_str(&st.direction);
        let dir = match bridge_dir {
            BridgeRewriteDir::Forward => RewriteDir::Forward,
            BridgeRewriteDir::Backward => RewriteDir::Backward,
        };
        let before_deep = sexp_to_deep_crypto_expr(&st.before);
        let after_deep = sexp_to_deep_crypto_expr(&st.after);
        let before_ce = convert_deep_expr(&before_deep);
        let indices =
            find_rewrite_path(&st.rule_id, bridge_dir, &before_deep, &after_deep).unwrap_or_default();
        let path = ExprPath::from_indices(&indices, &before_ce).unwrap_or(ExprPath::Here);
        steps.push(CryptoExprStep {
            rule_id: st.rule_id.clone(),
            dir,
            path,
        });
    }
    Some((lhs, rhs, steps))
}

/// Collect all valid sub-expression `ExprPath`s inside `expr` (bounded by `max_paths`).
fn collect_expr_paths(expr: &CryptoExpr, out: &mut Vec<ExprPath>, max_paths: usize) {
    if out.len() >= max_paths {
        return;
    }
    out.push(ExprPath::Here);
    match expr {
        CryptoExpr::UnOp(_, inner) => {
            let mut sub = Vec::new();
            collect_expr_paths(inner, &mut sub, max_paths.saturating_sub(out.len()));
            for p in sub {
                if out.len() >= max_paths {
                    break;
                }
                out.push(ExprPath::UnArg(Box::new(p)));
            }
        }
        CryptoExpr::BinOp(_, l, r) => {
            let mut sub_l = Vec::new();
            collect_expr_paths(l, &mut sub_l, max_paths.saturating_sub(out.len()));
            for p in sub_l {
                if out.len() >= max_paths {
                    break;
                }
                out.push(ExprPath::BinL(Box::new(p)));
            }
            let mut sub_r = Vec::new();
            collect_expr_paths(r, &mut sub_r, max_paths.saturating_sub(out.len()));
            for p in sub_r {
                if out.len() >= max_paths {
                    break;
                }
                out.push(ExprPath::BinR(Box::new(p)));
            }
        }
        CryptoExpr::App(_, args) => {
            for (idx, arg) in args.iter().enumerate() {
                if out.len() >= max_paths {
                    break;
                }
                let mut sub = Vec::new();
                collect_expr_paths(arg, &mut sub, max_paths.saturating_sub(out.len()));
                for p in sub {
                    if out.len() >= max_paths {
                        break;
                    }
                    out.push(ExprPath::AppArg(idx, Box::new(p)));
                }
            }
        }
        _ => {}
    }
}

/// Strip leading `SampleBody` / `LetBody` path wrappers when adapting a whole-game rewrite
/// trace path to an inner statement expression.
fn strip_binder_path_prefix(mut p: ExprPath) -> ExprPath {
    loop {
        match p {
            ExprPath::SampleBody(inner) | ExprPath::LetBody(inner) => p = *inner,
            other => return other,
        }
    }
}

/// Sound algebraic rules commonly needed for statement-level `ExprRewriteAt` synthesis
/// (e.g., `(g^a)^b === g^(a * b)`, XOR/Mod/Group commutativity/associativity/cancellation).
const ALGEBRAIC_V2_RULES: &[&str] = &[
    "rw_gexp_mul",
    "rw_gexp_add",
    "rw_gexp_zero",
    "rw_grp_exp_one",
    "rw_grp_exp_mul_dist",
    "rw_grp_exp_neg",
    "rw_gmul_comm",
    "rw_gmul_assoc",
    "rw_gmul_id_right",
    "rw_grp_mul_id_left",
    "rw_gmul_inv_right",
    "rw_grp_mul_inv_self",
    "rw_grp_inv_inv",
    "rw_xor_comm",
    "rw_xor_assoc",
    "rw_xor_zero_right",
    "rw_xor_zero_left",
    "rw_xor_self",
    "rw_xor_cancel_right",
    "rw_bv_xor_cancel_left",
    "rw_add_comm",
    "rw_add_assoc",
    "rw_add_zero_right",
    "rw_mod_add_zero",
    "rw_mod_sub_self",
    "rw_mod_sub_cancel",
    "rw_mod_sub_zero",
    "rw_mul_comm",
    "rw_mul_assoc",
    "rw_mul_one_right",
    "rw_mod_mul_one",
    "rw_mod_mul_zero",
    "rw_mod_mul_zero_left",
    "rw_mod_dist_left",
    "rw_mod_dist_right",
    "rw_pairing_bilin_left",
    "rw_pairing_bilin_right",
];

/// Synthesize a sound `Vec<CryptoExprStep>` rewriting `from_expr` to `to_expr` using
/// `apply_rule_at` (verified by `replay_prhl_steps` at the caller).
fn find_expr_rewrite_steps(
    from_expr: &CryptoExpr,
    to_expr: &CryptoExpr,
    trace: Option<&proofoven_rewrite::RewriteProofTrace>,
) -> Option<Vec<CryptoExprStep>> {
    if from_expr == to_expr {
        return Some(Vec::new());
    }

    // 1. Try converting the prover's rewrite trace directly, or with binder path wrappers stripped.
    if let Some(tr) = trace {
        if let Some((_lhs, _rhs, ce_steps)) = convert_rewrite_steps_to_prhl(tr) {
            for stripped in [false, true] {
                let mut cur = from_expr.clone();
                let mut out_steps = Vec::with_capacity(ce_steps.len());
                let mut ok = !ce_steps.is_empty();
                for st in &ce_steps {
                    let path = if stripped {
                        strip_binder_path_prefix(st.path.clone())
                    } else {
                        st.path.clone()
                    };
                    let Some(rule) = lookup_rule_ref(&st.rule_id) else {
                        ok = false;
                        break;
                    };
                    match apply_rule_at(rule, st.dir, &path, &cur) {
                        Some(next) => {
                            cur = next;
                            out_steps.push(CryptoExprStep {
                                rule_id: st.rule_id.clone(),
                                dir: st.dir,
                                path,
                            });
                        }
                        None => {
                            // Try locating any matching sub-path in `cur` for this trace rule.
                            let mut paths = Vec::new();
                            collect_expr_paths(&cur, &mut paths, 64);
                            let mut matched = None;
                            for p in paths {
                                if let Some(next) = apply_rule_at(rule, st.dir, &p, &cur) {
                                    matched = Some((next, p));
                                    break;
                                }
                            }
                            if let Some((next, p)) = matched {
                                cur = next;
                                out_steps.push(CryptoExprStep {
                                    rule_id: st.rule_id.clone(),
                                    dir: st.dir,
                                    path: p,
                                });
                            } else {
                                ok = false;
                                break;
                            }
                        }
                    }
                }
                if ok && &cur == to_expr {
                    return Some(out_steps);
                }
            }
        }
    }

    // 2. Direct 1-step algebraic rewrite over all sub-paths of `from_expr` (e.g. `(g^a)^b -> g^(a*b)`).
    let mut paths = Vec::new();
    collect_expr_paths(from_expr, &mut paths, 64);
    let mut frontier: Vec<(CryptoExpr, CryptoExprStep)> = Vec::new();
    for rule_id in ALGEBRAIC_V2_RULES {
        let Some(rule) = lookup_rule_ref(rule_id) else {
            continue;
        };
        for dir in [RewriteDir::Forward, RewriteDir::Backward] {
            for p in &paths {
                if let Some(next) = apply_rule_at(rule, dir, p, from_expr) {
                    let step = CryptoExprStep {
                        rule_id: (*rule_id).to_string(),
                        dir,
                        path: p.clone(),
                    };
                    if &next == to_expr {
                        return Some(vec![step]);
                    }
                    if frontier.len() < 48 && &next != from_expr {
                        frontier.push((next, step));
                    }
                }
            }
        }
    }

    // 3. Direct 2-step algebraic rewrite (e.g. `rw_gexp_mul` + `rw_mul_comm`).
    for (mid, step1) in &frontier {
        let mut mid_paths = Vec::new();
        collect_expr_paths(mid, &mut mid_paths, 48);
        for rule_id in ALGEBRAIC_V2_RULES {
            let Some(rule) = lookup_rule_ref(rule_id) else {
                continue;
            };
            for dir in [RewriteDir::Forward, RewriteDir::Backward] {
                for p in &mid_paths {
                    if let Some(next) = apply_rule_at(rule, dir, p, mid) {
                        if &next == to_expr {
                            return Some(vec![
                                step1.clone(),
                                CryptoExprStep {
                                    rule_id: (*rule_id).to_string(),
                                    dir,
                                    path: p.clone(),
                                },
                            ]);
                        }
                    }
                }
            }
        }
    }

    None
}

/// Attempt to synthesize a genuine, replayable `Vec<PrhlStep>` equating two concrete
/// `GameIr`s (`from` -> `to`) using ONLY sound pRHL transformations verified by `replay_prhl_steps`.
pub(super) fn find_real_prhl_steps(
    from: &GameIr,
    to: &GameIr,
    trace: Option<&proofoven_rewrite::RewriteProofTrace>,
    limits: &CheckLimits,
) -> Option<Vec<PrhlStep>> {
    // 1. Direct structural equality (0 steps).
    if replay_prhl_steps(from, to, &[], limits).is_ok() {
        return Some(Vec::new());
    }

    // 2. Single adjacent independent swap (e.g., `Sample k; Sample r` <-> `Sample r; Sample k`).
    for idx in 0..from.stmts.len().saturating_sub(1) {
        let step = vec![PrhlStep::SwapIndependent { stmt_idx: idx }];
        if replay_prhl_steps(from, to, &step, limits).is_ok() {
            return Some(step);
        }
    }

    // 2b. Single dead assignment/sample elimination (`from` has 1 extra dead statement).
    if from.stmts.len() == to.stmts.len() + 1 {
        for idx in 0..from.stmts.len() {
            let step = vec![PrhlStep::DeadAssignElim { stmt_idx: idx }];
            if replay_prhl_steps(from, to, &step, limits).is_ok() {
                return Some(step);
            }
        }
    }

    // 3. Greedy AlphaRename + SwapIndependent + ExprRewriteAt alignment for matching statement counts.
    if from.stmts.len() == to.stmts.len() {
        let mut cur = from.clone();
        let mut steps = Vec::new();
        let mut progressed = true;
        while progressed && cur.stmts != to.stmts && steps.len() < 32 {
            progressed = false;
            for i in 0..cur.stmts.len() {
                if cur.stmts[i] == to.stmts[i] {
                    continue;
                }
                // Try swapping adjacent independent statements if `cur[i+1]` matches `to[i]`
                if i + 1 < cur.stmts.len() && cur.stmts[i + 1] == to.stmts[i] {
                    let st = PrhlStep::SwapIndependent { stmt_idx: i };
                    if let Ok(next) = apply_prhl_step(&cur, &st, limits) {
                        cur = next;
                        steps.push(st);
                        progressed = true;
                        break;
                    }
                }
                // Try alpha-renaming binder at `i`
                let binder_pair = match (&cur.stmts[i], &to.stmts[i]) {
                    (
                        GameStmt::Sample {
                            var: v1,
                            domain: d1,
                        },
                        GameStmt::Sample {
                            var: v2,
                            domain: d2,
                        },
                    ) if d1 == d2 && v1 != v2 => Some((v1.clone(), v2.clone())),
                    (
                        GameStmt::Assign { var: v1, .. },
                        GameStmt::Assign { var: v2, .. },
                    ) if v1 != v2 => Some((v1.clone(), v2.clone())),
                    _ => None,
                };
                if let Some((old_var, new_var)) = binder_pair {
                    let st = PrhlStep::AlphaRename { old_var, new_var };
                    if let Ok(next) = apply_prhl_step(&cur, &st, limits) {
                        cur = next;
                        steps.push(st);
                        progressed = true;
                        break;
                    }
                }
                // W1-P2-30: Try sound algebraic `ExprRewriteAt` on `Return`, `Assign`, or `If` cond
                // (e.g., `(g^a)^b === g^(a * b)`).
                let expr_pair = match (&cur.stmts[i], &to.stmts[i]) {
                    (GameStmt::Return { expr: e1 }, GameStmt::Return { expr: e2 }) if e1 != e2 => {
                        Some((e1, e2))
                    }
                    (
                        GameStmt::Assign { var: v1, expr: e1 },
                        GameStmt::Assign { var: v2, expr: e2 },
                    ) if v1 == v2 && e1 != e2 => Some((e1, e2)),
                    (
                        GameStmt::If {
                            cond: c1,
                            then_stmts: t1,
                            else_stmts: el1,
                        },
                        GameStmt::If {
                            cond: c2,
                            then_stmts: t2,
                            else_stmts: el2,
                        },
                    ) if c1 != c2 && t1 == t2 && el1 == el2 => Some((c1, c2)),
                    _ => None,
                };
                if let Some((from_e, to_e)) = expr_pair {
                    if let Some(ce_steps) = find_expr_rewrite_steps(from_e, to_e, trace) {
                        let st = PrhlStep::ExprRewriteAt {
                            stmt_idx: i,
                            expected_rhs: to_e.clone(),
                            steps: ce_steps,
                        };
                        if let Ok(next) = apply_prhl_step(&cur, &st, limits) {
                            cur = next;
                            steps.push(st);
                            progressed = true;
                            break;
                        }
                    }
                }
            }
        }
        if replay_prhl_steps(from, to, &steps, limits).is_ok() {
            return Some(steps);
        }
    }

    // 4. Single expression rewrite at a differing statement backed by a real rewrite trace.
    if let Some(tr) = trace {
        if let Some((_lhs, rhs, ce_steps)) = convert_rewrite_steps_to_prhl(tr) {
            if from.stmts.len() == to.stmts.len() {
                let mut diff_indices = Vec::new();
                for i in 0..from.stmts.len() {
                    if from.stmts[i] != to.stmts[i] {
                        diff_indices.push(i);
                    }
                }
                if diff_indices.len() == 1 {
                    let idx = diff_indices[0];
                    let expected_rhs = match &to.stmts[idx] {
                        GameStmt::Assign { expr, .. }
                        | GameStmt::Return { expr }
                        | GameStmt::If { cond: expr, .. } => expr.clone(),
                        _ => rhs,
                    };
                    let step = vec![PrhlStep::ExprRewriteAt {
                        stmt_idx: idx,
                        expected_rhs,
                        steps: ce_steps,
                    }];
                    if replay_prhl_steps(from, to, &step, limits).is_ok() {
                        return Some(step);
                    }
                }
            }
        }
    }

    None
}
