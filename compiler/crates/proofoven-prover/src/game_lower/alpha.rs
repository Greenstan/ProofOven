use std::collections::{BTreeMap, BTreeSet};

use super::canon_ir::{CanonExpr, CanonStmt};
use super::lift_impure::canonicalize_canon_stmts_with_params;
use super::liveness::{collect_canon_expr_vars, collect_free_vars_stmts};
use super::purity::is_pure_expr_with_params;

struct AlphaState {
    next_id: usize,
    forbidden: BTreeSet<String>,
}

impl AlphaState {
    fn fresh(&mut self) -> String {
        loop {
            let cand = format!("_v{}", self.next_id);
            self.next_id += 1;
            if !self.forbidden.contains(&cand) {
                return cand;
            }
        }
    }
}

fn alpha_rename_expr(
    expr: &CanonExpr,
    env: &BTreeMap<String, String>,
    st: &mut AlphaState,
) -> CanonExpr {
    match expr {
        CanonExpr::Var(v) => CanonExpr::Var(env.get(v).cloned().unwrap_or_else(|| v.clone())),
        CanonExpr::Unary { op, expr } => CanonExpr::Unary {
            op: *op,
            expr: Box::new(alpha_rename_expr(expr, env, st)),
        },
        CanonExpr::Binary { op, lhs, rhs } => CanonExpr::Binary {
            op: *op,
            lhs: Box::new(alpha_rename_expr(lhs, env, st)),
            rhs: Box::new(alpha_rename_expr(rhs, env, st)),
        },
        CanonExpr::Call { callee, args } => {
            let new_callee = if let Some(renamed) = env.get(callee) {
                renamed.clone()
            } else if let Some((root, rest)) = callee.split_once('.') {
                if let Some(renamed_root) = env.get(root) {
                    format!("{renamed_root}.{rest}")
                } else {
                    callee.clone()
                }
            } else {
                callee.clone()
            };
            CanonExpr::Call {
                callee: new_callee,
                args: args.iter().map(|a| alpha_rename_expr(a, env, st)).collect(),
            }
        }
        CanonExpr::Tuple(xs) => {
            CanonExpr::Tuple(xs.iter().map(|x| alpha_rename_expr(x, env, st)).collect())
        }
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => CanonExpr::IfExpr {
            cond: Box::new(alpha_rename_expr(cond, env, st)),
            then_expr: Box::new(alpha_rename_expr(then_expr, env, st)),
            else_expr: Box::new(alpha_rename_expr(else_expr, env, st)),
        },
        CanonExpr::Lambda { params, body } => {
            let mut inner_env = env.clone();
            let mut new_params = Vec::with_capacity(params.len());
            for p in params {
                let fresh = st.fresh();
                inner_env.insert(p.clone(), fresh.clone());
                new_params.push(fresh);
            }
            CanonExpr::Lambda {
                params: new_params,
                body: Box::new(alpha_rename_expr(body, &inner_env, st)),
            }
        }
        CanonExpr::MatchArmAssign { target, value } => {
            // RT4-W1-03: Keep `MatchArmAssign.target` synchronized with alpha-renaming so
            // `stmts_mutates_var` still sees the `match`-arm write to the renamed variable!
            CanonExpr::MatchArmAssign {
                target: env.get(target).cloned().unwrap_or_else(|| target.clone()),
                value: Box::new(alpha_rename_expr(value, env, st)),
            }
        }
        CanonExpr::StmtMatch { scrutinee, arms } => CanonExpr::StmtMatch {
            scrutinee: Box::new(alpha_rename_expr(scrutinee, env, st)),
            arms: arms
                .iter()
                .map(|arm| alpha_rename_expr(arm, env, st))
                .collect(),
        },
        CanonExpr::BranchDepthCutoff { depth, captured } => CanonExpr::BranchDepthCutoff {
            depth: *depth,
            captured: captured
                .iter()
                .map(|c| alpha_rename_expr(c, env, st))
                .collect(),
        },
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) => expr.clone(),
    }
}

/// Capture-avoiding alpha-renaming of all local binders in a statement block.
/// Free variables are preserved unchanged and never captured by fresh `_v{k}` binders.
fn alpha_rename_stmts(
    stmts: &[CanonStmt],
    env: &mut BTreeMap<String, String>,
    st: &mut AlphaState,
) -> Vec<CanonStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        match s {
            CanonStmt::Assign { var, rhs } => {
                let nrhs = alpha_rename_expr(rhs, env, st);
                let fresh = st.fresh();
                env.insert(var.clone(), fresh.clone());
                out.push(CanonStmt::Assign {
                    var: fresh,
                    rhs: nrhs,
                });
            }
            CanonStmt::Sample { var, dist } => {
                let ndist = alpha_rename_expr(dist, env, st);
                let fresh = st.fresh();
                env.insert(var.clone(), fresh.clone());
                out.push(CanonStmt::Sample {
                    var: fresh,
                    dist: ndist,
                });
            }
            CanonStmt::Recv { var, source } => {
                let nsrc = alpha_rename_expr(source, env, st);
                let fresh = st.fresh();
                env.insert(var.clone(), fresh.clone());
                out.push(CanonStmt::Recv {
                    var: fresh,
                    source: nsrc,
                });
            }
            CanonStmt::Return(e) => {
                out.push(CanonStmt::Return(
                    e.as_ref().map(|ex| alpha_rename_expr(ex, env, st)),
                ));
            }
            CanonStmt::Verify { cond, abort_msg } => {
                out.push(CanonStmt::Verify {
                    cond: alpha_rename_expr(cond, env, st),
                    abort_msg: abort_msg.clone(),
                });
            }
            CanonStmt::Send { to, msg } => {
                out.push(CanonStmt::Send {
                    to: to.clone(),
                    msg: alpha_rename_expr(msg, env, st),
                });
            }
            CanonStmt::LoopBarrier {
                var,
                prev_var,
                indexed,
                dep,
            } => {
                let nprev = env
                    .get(prev_var)
                    .cloned()
                    .unwrap_or_else(|| prev_var.clone());
                let ndep = alpha_rename_expr(dep, env, st);
                let fresh = st.fresh();
                env.insert(var.clone(), fresh.clone());
                out.push(CanonStmt::LoopBarrier {
                    var: fresh,
                    prev_var: nprev,
                    indexed: *indexed,
                    dep: ndep,
                });
            }
            CanonStmt::EffectExpr(e) => {
                out.push(CanonStmt::EffectExpr(alpha_rename_expr(e, env, st)));
            }
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let nc = alpha_rename_expr(cond, env, st);
                let mut t_env = env.clone();
                let tb = alpha_rename_stmts(then_branch, &mut t_env, st);
                let mut e_env = env.clone();
                let eb = alpha_rename_stmts(else_branch, &mut e_env, st);
                out.push(CanonStmt::If {
                    cond: nc,
                    then_branch: tb,
                    else_branch: eb,
                });
            }
            CanonStmt::For { var, iter, body } => {
                let ni = alpha_rename_expr(iter, env, st);
                let mut loop_env = env.clone();
                let fresh = st.fresh();
                loop_env.insert(var.clone(), fresh.clone());
                let nb = alpha_rename_stmts(body, &mut loop_env, st);
                out.push(CanonStmt::For {
                    var: fresh,
                    iter: ni,
                    body: nb,
                });
            }
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => {
                let nc = alpha_rename_expr(cond, env, st);
                let nei = expected_iters
                    .as_ref()
                    .map(|ex| alpha_rename_expr(ex, env, st));
                let mut loop_env = env.clone();
                let nb = alpha_rename_stmts(body, &mut loop_env, st);
                out.push(CanonStmt::While {
                    cond: nc,
                    expected_iters: nei,
                    body: nb,
                });
            }
        }
    }
    out
}

pub(super) fn alpha_rename_block(stmts: &[CanonStmt]) -> Vec<CanonStmt> {
    let mut free = BTreeSet::new();
    collect_free_vars_stmts(stmts, &BTreeSet::new(), &mut free);
    let mut st = AlphaState {
        next_id: 0,
        forbidden: free,
    };
    let mut env = BTreeMap::new();
    alpha_rename_stmts(stmts, &mut env, &mut st)
}

/// Structural sort key for a commutable pure statement (`Sample` or pure `Assign`), ignoring binder name.
/// Effectful calls (`Recv` or `Assign` with effectful RHS) return `None` and NEVER commute!
fn commutable_stmt_key<'a>(
    stmt: &'a CanonStmt,
    effect_params: &BTreeSet<String>,
) -> Option<(u8, &'a CanonExpr, &'a str)> {
    match stmt {
        CanonStmt::Sample { var, dist } if is_pure_expr_with_params(dist, effect_params) => {
            Some((0, dist, var.as_str()))
        }
        CanonStmt::Assign { var, rhs } if is_pure_expr_with_params(rhs, effect_params) => {
            Some((1, rhs, var.as_str()))
        }
        _ => None,
    }
}

fn stmt_reads(stmt: &CanonStmt) -> BTreeSet<String> {
    let mut reads = BTreeSet::new();
    match stmt {
        CanonStmt::Assign { rhs, .. } => collect_canon_expr_vars(rhs, &mut reads),
        CanonStmt::Sample { dist, .. } => collect_canon_expr_vars(dist, &mut reads),
        CanonStmt::Recv { source, .. } => collect_canon_expr_vars(source, &mut reads),
        CanonStmt::LoopBarrier { prev_var, dep, .. } => {
            reads.insert(prev_var.clone());
            collect_canon_expr_vars(dep, &mut reads);
        }
        _ => {}
    }
    reads
}

fn can_commute_adjacent(a: &CanonStmt, b: &CanonStmt, effect_params: &BTreeSet<String>) -> bool {
    let (Some((_, _, wa)), Some((_, _, wb))) = (
        commutable_stmt_key(a, effect_params),
        commutable_stmt_key(b, effect_params),
    ) else {
        return false;
    };
    if wa == wb {
        return false;
    }
    let ra = stmt_reads(a);
    let rb = stmt_reads(b);
    !rb.contains(wa) && !ra.contains(wb)
}

/// Independent-statement commuting pass: insertion-sorts adjacent independent pure
/// `Sample` / `Assign` statements by `(kind, rhs_expr)` while preserving all data dependencies
/// and NEVER reordering any effectful statement.
pub(super) fn commute_independent_stmts(
    stmts: &[CanonStmt],
    effect_params: &BTreeSet<String>,
) -> Vec<CanonStmt> {
    let mut out: Vec<CanonStmt> = stmts
        .iter()
        .map(|s| match s {
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => CanonStmt::If {
                cond: cond.clone(),
                then_branch: commute_independent_stmts(then_branch, effect_params),
                else_branch: commute_independent_stmts(else_branch, effect_params),
            },
            CanonStmt::For { var, iter, body } => CanonStmt::For {
                var: var.clone(),
                iter: iter.clone(),
                body: commute_independent_stmts(body, effect_params),
            },
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => CanonStmt::While {
                cond: cond.clone(),
                expected_iters: expected_iters.clone(),
                body: commute_independent_stmts(body, effect_params),
            },
            other => other.clone(),
        })
        .collect();

    for i in 1..out.len() {
        let mut j = i;
        while j > 0 && can_commute_adjacent(&out[j - 1], &out[j], effect_params) {
            let (Some((k1, e1, _)), Some((k2, e2, _))) = (
                commutable_stmt_key(&out[j - 1], effect_params),
                commutable_stmt_key(&out[j], effect_params),
            ) else {
                break;
            };
            if (k2, e2) < (k1, e1) {
                out.swap(j - 1, j);
                j -= 1;
            } else {
                break;
            }
        }
    }
    out
}

/// Fixed-point ProofFrog-style canonicalizer over `CanonStmt` lists.
/// Guaranteed idempotent: `canonicalize_canon_stmts(&canonicalize_canon_stmts(s)) == canonicalize_canon_stmts(s)`.
pub fn canonicalize_canon_stmts(stmts: &[CanonStmt]) -> Vec<CanonStmt> {
    let empty = BTreeSet::new();
    canonicalize_canon_stmts_with_params(stmts, &empty)
}

