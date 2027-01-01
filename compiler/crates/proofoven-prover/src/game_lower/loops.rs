use std::collections::BTreeSet;

use super::canon_ir::{CanonExpr, CanonStmt, LowerBudget};
use super::liveness::collect_stmt_list_reads;
use super::lower_patterns::lower_match_arm_stmts;
use super::mutation_check::collect_expr_arm_assigns;

/// R3-PRV-04: Preserve variable reassignments inside `if`, `for`, and `while` blocks
/// before dead-assignment elimination and alpha-renaming:
/// - For `If { cond, then_branch, else_branch }` followed by `rest` when either branch
///   assigns/samples/recvs a variable live in `rest` (or previously defined): thread `rest`
///   into both branches so branch mutations reach the continuation (`ite(b, sk, 0)`).
/// - For `For`/`While` mutating a variable live in `rest` (or previously defined): append a
///   trailing `Return(mutated)` inside the loop body AND emit an effectful post-loop state
///   barrier `CanonStmt::LoopBarrier` rebinding each mutated variable so `rest` never reads the stale
///   pre-loop value!
pub(super) fn collect_stmts_assigned_vars(stmts: &[CanonStmt], out: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            CanonStmt::Assign { var, rhs } => {
                out.insert(var.clone());
                collect_expr_arm_assigns(rhs, out);
            }
            CanonStmt::Sample { var, dist } => {
                out.insert(var.clone());
                collect_expr_arm_assigns(dist, out);
            }
            CanonStmt::Recv { var, source } => {
                out.insert(var.clone());
                collect_expr_arm_assigns(source, out);
            }
            CanonStmt::Return(e) => {
                if let Some(ex) = e {
                    collect_expr_arm_assigns(ex, out);
                }
            }
            CanonStmt::Verify { cond, .. } => collect_expr_arm_assigns(cond, out),
            CanonStmt::Send { msg, .. } => collect_expr_arm_assigns(msg, out),
            CanonStmt::LoopBarrier { var, dep, .. } => {
                out.insert(var.clone());
                collect_expr_arm_assigns(dep, out);
            }
            CanonStmt::EffectExpr(e) => collect_expr_arm_assigns(e, out),
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_expr_arm_assigns(cond, out);
                collect_stmts_assigned_vars(then_branch, out);
                collect_stmts_assigned_vars(else_branch, out);
            }
            CanonStmt::For { iter, body, .. } => {
                collect_expr_arm_assigns(iter, out);
                collect_stmts_assigned_vars(body, out);
            }
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => {
                collect_expr_arm_assigns(cond, out);
                if let Some(ei) = expected_iters {
                    collect_expr_arm_assigns(ei, out);
                }
                collect_stmts_assigned_vars(body, out);
            }
        }
    }
}

/// True if every control-flow path through `stmts` terminates in an explicit `Return`.
pub(super) fn branch_definitely_returns(stmts: &[CanonStmt]) -> bool {
    for s in stmts {
        match s {
            CanonStmt::Return(_) => return true,
            CanonStmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                if branch_definitely_returns(then_branch)
                    && branch_definitely_returns(else_branch)
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// True if any control-flow path through `stmts` executes an explicit `Return`.
pub(super) fn branch_may_return(stmts: &[CanonStmt]) -> bool {
    stmts.iter().any(|s| match s {
        CanonStmt::Return(_) => true,
        CanonStmt::If {
            then_branch,
            else_branch,
            ..
        } => branch_may_return(then_branch) || branch_may_return(else_branch),
        _ => false,
    })
}

/// Return mutated loop variables that are absent from the contiguous post-loop
/// `CanonStmt::LoopBarrier` prefix, keeping barrier emission idempotent for any
/// subset of `mutated`.
fn missing_loop_barriers(
    mutated: &[String],
    loop_var: Option<&str>,
    rest: &[CanonStmt],
) -> Vec<String> {
    if mutated.is_empty() {
        return Vec::new();
    }
    let barrier_prefix_len = rest
        .iter()
        .take_while(|s| matches!(s, CanonStmt::LoopBarrier { .. }))
        .count();
    let existing = &rest[..barrier_prefix_len];
    mutated
        .iter()
        .filter(|mv| {
            let expected_indexed = loop_var == Some(mv.as_str());
            !existing.iter().any(|s| {
                // Match on `indexed` and `prev_var` rather than the LHS `var`, because
                // `alpha_rename_stmts` renames each barrier's LHS to a fresh `_vN` while
                // `prev_var` tracks the pre-barrier input variable.
                matches!(
                    s,
                    CanonStmt::LoopBarrier {
                        prev_var,
                        indexed,
                        ..
                    } if *indexed == expected_indexed && prev_var == *mv
                )
            })
        })
        .cloned()
        .collect()
}

pub(super) fn preserve_branch_and_loop_mutations(
    stmts: &[CanonStmt],
    outer_defined: &BTreeSet<String>,
    depth: usize,
    budget: &mut LowerBudget,
) -> Vec<CanonStmt> {
    let mut defined = outer_defined.clone();
    let mut out = Vec::with_capacity(stmts.len());
    let mut idx = 0usize;
    while idx < stmts.len() {
        match &stmts[idx] {
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let mut assigned = BTreeSet::new();
                collect_stmts_assigned_vars(then_branch, &mut assigned);
                collect_stmts_assigned_vars(else_branch, &mut assigned);
                let rest = &stmts[idx + 1..];
                let mut rest_reads = BTreeSet::new();
                collect_stmt_list_reads(rest, &mut rest_reads);
                let mutates_live = assigned
                    .iter()
                    .any(|v| rest_reads.contains(v) || defined.contains(v));
                // W1-P2-23: Always thread `rest` into fall-through branches whenever either
                // branch can return early OR mutates a live variable, so `if c: return 0; return 1`
                // NEVER collapses with `if c: dead = 1 else: return 0; return 1`!
                let has_early_return =
                    branch_may_return(then_branch) || branch_may_return(else_branch);
                if !rest.is_empty() && (mutates_live || has_early_return) {
                    if depth >= 16 {
                        // RT3-W1-04: Never silently drop live branch mutations at the nesting
                        // depth cutoff — emit a typed `BranchDepthCutoff` preserving all
                        // sub-expressions from both branches and `rest`, and record observable
                        // budget exhaustion.
                        budget.record_branch_depth_cutoff(depth);
                        let captured = vec![
                            cond.clone(),
                            lower_match_arm_stmts(then_branch),
                            lower_match_arm_stmts(else_branch),
                            lower_match_arm_stmts(rest),
                        ];
                        out.push(CanonStmt::Return(Some(CanonExpr::BranchDepthCutoff {
                            depth,
                            captured,
                        })));
                        return out;
                    }
                    let mut tb = then_branch.clone();
                    if !branch_definitely_returns(&tb) {
                        tb.extend_from_slice(rest);
                    }
                    let mut eb = else_branch.clone();
                    if !branch_definitely_returns(&eb) {
                        eb.extend_from_slice(rest);
                    }
                    let tb = preserve_branch_and_loop_mutations(&tb, &defined, depth + 1, budget);
                    let eb = preserve_branch_and_loop_mutations(&eb, &defined, depth + 1, budget);
                    out.push(CanonStmt::If {
                        cond: cond.clone(),
                        then_branch: tb,
                        else_branch: eb,
                    });
                    return out;
                }
                let tb =
                    preserve_branch_and_loop_mutations(then_branch, &defined, depth + 1, budget);
                let eb =
                    preserve_branch_and_loop_mutations(else_branch, &defined, depth + 1, budget);
                defined.extend(assigned);
                out.push(CanonStmt::If {
                    cond: cond.clone(),
                    then_branch: tb,
                    else_branch: eb,
                });
            }
            CanonStmt::For { var, iter, body } => {
                // Kimi:RT-1-46: Flat-frame `for` writes `var` on every iteration and may mutate
                // body variables; NEVER carve `var` out of `assigned`!
                let mut assigned = BTreeSet::new();
                collect_stmts_assigned_vars(body, &mut assigned);
                assigned.insert(var.clone());
                let rest = &stmts[idx + 1..];
                let mut rest_reads = BTreeSet::new();
                collect_stmt_list_reads(rest, &mut rest_reads);
                let mutated: Vec<String> = assigned
                    .into_iter()
                    .filter(|v| rest_reads.contains(v) || defined.contains(v))
                    .collect();
                let missing = missing_loop_barriers(&mutated, Some(var), rest);
                let mut loop_def = defined.clone();
                loop_def.insert(var.clone());
                let nb = preserve_branch_and_loop_mutations(body, &loop_def, depth + 1, budget);
                out.push(CanonStmt::For {
                    var: var.clone(),
                    iter: iter.clone(),
                    body: nb,
                });
                for mv in &missing {
                    out.push(CanonStmt::LoopBarrier {
                        var: mv.clone(),
                        prev_var: mv.clone(),
                        indexed: mv == var,
                        dep: iter.clone(),
                    });
                }
            }
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => {
                let mut assigned = BTreeSet::new();
                collect_stmts_assigned_vars(body, &mut assigned);
                let rest = &stmts[idx + 1..];
                let mut rest_reads = BTreeSet::new();
                collect_stmt_list_reads(rest, &mut rest_reads);
                let mutated: Vec<String> = assigned
                    .into_iter()
                    .filter(|v| rest_reads.contains(v) || defined.contains(v))
                    .collect();
                let missing = missing_loop_barriers(&mutated, None, rest);
                let nb = preserve_branch_and_loop_mutations(body, &defined, depth + 1, budget);
                out.push(CanonStmt::While {
                    cond: cond.clone(),
                    expected_iters: expected_iters.clone(),
                    body: nb,
                });
                for mv in &missing {
                    out.push(CanonStmt::LoopBarrier {
                        var: mv.clone(),
                        prev_var: mv.clone(),
                        indexed: false,
                        dep: cond.clone(),
                    });
                }
            }
            other => {
                match other {
                    CanonStmt::Assign { var, .. }
                    | CanonStmt::Sample { var, .. }
                    | CanonStmt::Recv { var, .. }
                    | CanonStmt::LoopBarrier { var, .. } => {
                        defined.insert(var.clone());
                    }
                    _ => {}
                }
                out.push(other.clone());
            }
        }
        idx += 1;
    }
    out
}

