//! Statement-level constraint, dependency, and arithmetic/range collector for ZK circuits.

use super::ast_utils::{collect_expr_refs, collect_pattern_names};
use super::circuit_branches::{collect_if_stmt, collect_match_stmt};
use super::circuit_exprs::{collect_arith_and_range, is_constraint_expr};
use super::range_helpers::{eval_loop_trips, LoopTrips};
use num_bigint::BigInt;
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_circuit_info<'a>(
    stmts: &'a [Spanned<Stmt>],
    priv_set: &BTreeSet<&str>,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    is_bool_return: bool,
    prime: &BigInt,
    explicit_prime: bool,
    local_deps: &mut BTreeMap<String, BTreeSet<String>>,
    local_exprs: &mut BTreeMap<String, Expr>,
    constraint_exprs: &mut Vec<&'a Expr>,
    arith_vars: &mut BTreeSet<String>,
    add_sub_vars: &mut BTreeSet<String>,
    range_checked_vars: &mut BTreeSet<String>,
    branch_constrained_vars: &mut BTreeSet<String>,
    has_branching: &mut bool,
    branch_constraint_groups: &mut Vec<Vec<&'a Expr>>,
    guaranteed_branch_eqs: &mut usize,
) {
    for stmt in stmts {
        match &stmt.node {
            Stmt::Assign { pattern, value, .. } => {
                let mut rhs_refs = BTreeSet::new();
                collect_expr_refs(&value.node, &mut rhs_refs);
                let mut ignored_range = BTreeSet::new();
                collect_arith_and_range(
                    &value.node,
                    user_fns,
                    prime,
                    explicit_prime,
                    false,
                    arith_vars,
                    add_sub_vars,
                    &mut ignored_range,
                );
                if let Pattern::Ident(name) = pattern {
                    local_exprs.insert(name.clone(), value.node.clone());
                }
                let mut lhs_names = Vec::new();
                collect_pattern_names(pattern, &mut lhs_names);
                for name in lhs_names {
                    local_deps
                        .entry(name)
                        .or_default()
                        .extend(rhs_refs.iter().cloned());
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                constraint_exprs.push(&cond.node);
                collect_arith_and_range(
                    &cond.node,
                    user_fns,
                    prime,
                    explicit_prime,
                    true,
                    arith_vars,
                    add_sub_vars,
                    range_checked_vars,
                );
            }
            Stmt::Expr(e) => {
                if is_constraint_expr(&e.node) {
                    constraint_exprs.push(&e.node);
                }
                collect_arith_and_range(
                    &e.node,
                    user_fns,
                    prime,
                    explicit_prime,
                    is_constraint_expr(&e.node),
                    arith_vars,
                    add_sub_vars,
                    range_checked_vars,
                );
            }
            Stmt::Return(Some(e)) => {
                // Boolean `@circuit fn` return expressions act as circuit constraints
                // (`DS:EXT-GW5-128`, `Kimi:RT-3-4`). Statements after `return` are unreachable.
                if is_bool_return && is_constraint_expr(&e.node) && !matches!(e.node, Expr::Bool(true))
                {
                    constraint_exprs.push(&e.node);
                    collect_arith_and_range(
                        &e.node,
                        user_fns,
                        prime,
                        explicit_prime,
                        true,
                        arith_vars,
                        add_sub_vars,
                        range_checked_vars,
                    );
                } else {
                    let mut ignored_range = BTreeSet::new();
                    collect_arith_and_range(
                        &e.node,
                        user_fns,
                        prime,
                        explicit_prime,
                        false,
                        arith_vars,
                        add_sub_vars,
                        &mut ignored_range,
                    );
                }
                break;
            }
            Stmt::Return(None) | Stmt::Break(_) | Stmt::Continue | Stmt::Abort(_) => {
                break;
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_if_stmt(
                    cond,
                    then_branch,
                    else_branch,
                    priv_set,
                    user_fns,
                    is_bool_return,
                    prime,
                    explicit_prime,
                    local_deps,
                    local_exprs,
                    constraint_exprs,
                    arith_vars,
                    add_sub_vars,
                    range_checked_vars,
                    branch_constrained_vars,
                    has_branching,
                    branch_constraint_groups,
                    guaranteed_branch_eqs,
                );
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                // Respect constant trip counts: skip zero-iteration loops (`for i in 0..0:`,
                // `while false:`), enforce guaranteed non-empty loops, and isolate unknown
                // dynamic loops so they cannot mask unconstrained witnesses or fabricate UNSAT
                // (`DS:EXT-GW5-111`, `DS:EXT-GW5-124`).
                match eval_loop_trips(&stmt.node, local_exprs, prime) {
                    LoopTrips::Zero => continue,
                    LoopTrips::AtLeastOne => {
                        collect_circuit_info(
                            body,
                            priv_set,
                            user_fns,
                            is_bool_return,
                            prime,
                            explicit_prime,
                            local_deps,
                            local_exprs,
                            constraint_exprs,
                            arith_vars,
                            add_sub_vars,
                            range_checked_vars,
                            branch_constrained_vars,
                            has_branching,
                            branch_constraint_groups,
                            guaranteed_branch_eqs,
                        );
                    }
                    LoopTrips::Unknown => {
                        *has_branching = true;
                        let mut loop_deps = local_deps.clone();
                        let mut loop_exprs = local_exprs.clone();
                        let mut loop_constraints = Vec::new();
                        let mut loop_range = range_checked_vars.clone();
                        let mut loop_bvars = BTreeSet::new();
                        let mut loop_groups = Vec::new();
                        let mut loop_br = false;
                        let mut loop_guaranteed = 0usize;
                        collect_circuit_info(
                            body,
                            priv_set,
                            user_fns,
                            is_bool_return,
                            prime,
                            explicit_prime,
                            &mut loop_deps,
                            &mut loop_exprs,
                            &mut loop_constraints,
                            arith_vars,
                            add_sub_vars,
                            &mut loop_range,
                            &mut loop_bvars,
                            &mut loop_br,
                            &mut loop_groups,
                            &mut loop_guaranteed,
                        );
                        branch_constraint_groups.push(loop_constraints);
                    }
                }
            }
            Stmt::Match { scrutinee, arms } => {
                collect_match_stmt(
                    scrutinee,
                    arms,
                    priv_set,
                    user_fns,
                    is_bool_return,
                    prime,
                    explicit_prime,
                    local_deps,
                    local_exprs,
                    constraint_exprs,
                    arith_vars,
                    add_sub_vars,
                    range_checked_vars,
                    branch_constrained_vars,
                    has_branching,
                    branch_constraint_groups,
                    guaranteed_branch_eqs,
                );
            }
            _ => {}
        }
    }
}
