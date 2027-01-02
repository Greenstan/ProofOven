use proofoven_syntax::{Expr, Pattern};

use super::canon_ir::{CanonExpr, CanonStmt};
use super::lower_expr::{lower_syntax_expr, lower_syntax_expr_with_counter, pattern_primary_name};

pub(super) fn lower_lambda_block_stmts(stmts: &[CanonStmt]) -> CanonExpr {
    let Some((head, tail)) = stmts.split_first() else {
        return CanonExpr::Int(0);
    };
    if tail.is_empty() {
        return match head {
            CanonStmt::Return(Some(e)) | CanonStmt::EffectExpr(e) => e.clone(),
            CanonStmt::Return(None) => CanonExpr::Call {
                callee: "$unit".to_string(),
                args: Vec::new(),
            },
            other => lower_lambda_block_seq_head(other, CanonExpr::Call {
                callee: "$unit".to_string(),
                args: Vec::new(),
            }),
        };
    }
    let rest = lower_lambda_block_stmts(tail);
    lower_lambda_block_seq_head(head, rest)
}

fn lower_lambda_block_seq_head(head: &CanonStmt, rest: CanonExpr) -> CanonExpr {
    match head {
        CanonStmt::Assign { var, rhs } => CanonExpr::Call {
            callee: "__lambda_let".to_string(),
            args: vec![CanonExpr::Var(var.clone()), rhs.clone(), rest],
        },
        CanonStmt::Sample { var, dist } => CanonExpr::Call {
            callee: "__lambda_sample".to_string(),
            args: vec![CanonExpr::Var(var.clone()), dist.clone(), rest],
        },
        CanonStmt::Recv { var, source } => CanonExpr::Call {
            callee: "__lambda_recv".to_string(),
            args: vec![CanonExpr::Var(var.clone()), source.clone(), rest],
        },
        CanonStmt::Return(Some(e)) => CanonExpr::Call {
            callee: "__lambda_ret_seq".to_string(),
            args: vec![e.clone(), rest],
        },
        CanonStmt::Return(None) => CanonExpr::Call {
            callee: "__lambda_ret_seq".to_string(),
            args: vec![
                CanonExpr::Call {
                    callee: "$unit".to_string(),
                    args: Vec::new(),
                },
                rest,
            ],
        },
        CanonStmt::Verify { cond, abort_msg } => {
            let mut args = vec![cond.clone()];
            if let Some(msg) = abort_msg {
                args.push(CanonExpr::Str(msg.clone()));
            }
            args.push(rest);
            CanonExpr::Call {
                callee: "__lambda_verify".to_string(),
                args,
            }
        }
        CanonStmt::If {
            cond,
            then_branch,
            else_branch,
        } => CanonExpr::Call {
            callee: "__lambda_if_seq".to_string(),
            args: vec![
                cond.clone(),
                lower_lambda_block_stmts(then_branch),
                lower_lambda_block_stmts(else_branch),
                rest,
            ],
        },
        CanonStmt::For { var, iter, body } => CanonExpr::Call {
            callee: "__lambda_for".to_string(),
            args: vec![
                CanonExpr::Var(var.clone()),
                iter.clone(),
                lower_lambda_block_stmts(body),
                rest,
            ],
        },
        CanonStmt::While {
            cond,
            expected_iters,
            body,
        } => {
            let mut args = vec![cond.clone()];
            if let Some(exp) = expected_iters {
                args.push(exp.clone());
            }
            args.push(lower_lambda_block_stmts(body));
            args.push(rest);
            CanonExpr::Call {
                callee: "__lambda_while".to_string(),
                args,
            }
        }
        CanonStmt::Send { to, msg } => CanonExpr::Call {
            callee: "__lambda_send".to_string(),
            args: vec![CanonExpr::Str(to.clone()), msg.clone(), rest],
        },
        CanonStmt::LoopBarrier {
            var,
            prev_var,
            indexed,
            dep,
        } => CanonExpr::Call {
            callee: "__lambda_loop_barrier".to_string(),
            args: vec![
                CanonExpr::Var(var.clone()),
                CanonExpr::Var(prev_var.clone()),
                CanonExpr::Bool(*indexed),
                dep.clone(),
                rest,
            ],
        },
        CanonStmt::EffectExpr(e) => CanonExpr::Call {
            callee: "__lambda_seq".to_string(),
            args: vec![e.clone(), rest],
        },
    }
}

pub(super) fn is_simple_path_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(_) => true,
        Expr::Field { base, .. } => is_simple_path_expr(&base.node),
        _ => false,
    }
}

pub(super) fn expr_flat_name(expr: &Expr) -> String {
    match expr {
        Expr::Ident(s) => s.clone(),
        Expr::Field { base, field } => format!("{}.{field}", expr_flat_name(&base.node)),
        _ => "fn".to_string(),
    }
}

pub(super) fn lower_pattern_tag(pat: &Pattern) -> CanonExpr {
    match pat {
        Pattern::Ident(s) => CanonExpr::Str(format!("$pat_id${s}")),
        Pattern::Wildcard => CanonExpr::Str("$pat_wild$".to_string()),
        Pattern::Literal(e) => lower_syntax_expr(&e.node),
        Pattern::Tuple(ps) => CanonExpr::Tuple(ps.iter().map(lower_pattern_tag).collect()),
        Pattern::Constructor { name, args } => CanonExpr::Call {
            callee: format!("__pat_ctor_{name}"),
            args: args.iter().map(lower_pattern_tag).collect(),
        },
        Pattern::Index { base, index } => CanonExpr::Call {
            callee: "__pat_index".to_string(),
            args: vec![CanonExpr::Var(base.clone()), lower_syntax_expr(&index.node)],
        },
        Pattern::Field { base, field } => CanonExpr::Call {
            callee: format!("__pat_field_{field}"),
            args: vec![CanonExpr::Var(base.clone())],
        },
        Pattern::Place { root, steps } => {
            let mut acc = CanonExpr::Var(root.clone());
            for step in steps {
                acc = match step {
                    proofoven_syntax::PlaceStep::Index(index) => CanonExpr::Call {
                        callee: "__pat_index".to_string(),
                        args: vec![acc, lower_syntax_expr(&index.node)],
                    },
                    proofoven_syntax::PlaceStep::Field(field) => CanonExpr::Call {
                        callee: format!("__pat_field_{field}"),
                        args: vec![acc],
                    },
                };
            }
            acc
        }
    }
}

/// Lower a pattern assignment into `CanonStmt`s without collapsing index/field writes (`W1-P2-24`)
/// and performing true parallel evaluation on tuple destructuring (`Kimi:RT-1-33`).
/// - `T[idx] = val` -> `T = $tbl_upd(T, idx, val)`
/// - `obj.f = val` -> `obj = $field_upd(obj, "$field$f", val)`
/// - `(x, y) = (y, x)` -> `$pat_tmp$0 = y; $pat_tmp$1 = x; x = $pat_tmp$0; y = $pat_tmp$1`
pub(super) fn emit_pattern_assign(
    pattern: &Pattern,
    rhs: CanonExpr,
    out: &mut Vec<CanonStmt>,
    tmp_counter: &mut usize,
) {
    match pattern {
        Pattern::Wildcard => {
            // Preserve side effects of RHS even when discarding its value (`normalize_branches`
            // drops pure `EffectExpr`s automatically).
            out.push(CanonStmt::EffectExpr(rhs));
        }
        Pattern::Ident(name) => {
            out.push(CanonStmt::Assign {
                var: name.clone(),
                rhs,
            });
        }
        Pattern::Index { base, index } => {
            out.push(CanonStmt::Assign {
                var: base.clone(),
                rhs: CanonExpr::Call {
                    callee: "$tbl_upd".to_string(),
                    args: vec![
                        CanonExpr::Var(base.clone()),
                        lower_syntax_expr_with_counter(&index.node, tmp_counter),
                        rhs,
                    ],
                },
            });
        }
        Pattern::Field { base, field } => {
            out.push(CanonStmt::Assign {
                var: base.clone(),
                rhs: CanonExpr::Call {
                    callee: "$field_upd".to_string(),
                    args: vec![
                        CanonExpr::Var(base.clone()),
                        CanonExpr::Str(format!("$field${field}")),
                        rhs,
                    ],
                },
            });
        }
        Pattern::Place { root, steps } => {
            let mut containers = Vec::with_capacity(steps.len());
            let mut lowered_steps = Vec::with_capacity(steps.len());
            let mut cur = CanonExpr::Var(root.clone());
            for step in steps {
                containers.push(cur.clone());
                match step {
                    proofoven_syntax::PlaceStep::Index(index) => {
                        let idx_expr = lower_syntax_expr_with_counter(&index.node, tmp_counter);
                        cur = CanonExpr::Call {
                            callee: "$index".to_string(),
                            args: vec![cur, idx_expr.clone()],
                        };
                        lowered_steps.push(Err(idx_expr));
                    }
                    proofoven_syntax::PlaceStep::Field(field) => {
                        cur = CanonExpr::Call {
                            callee: format!("$field${field}"),
                            args: vec![cur],
                        };
                        lowered_steps.push(Ok(field.clone()));
                    }
                }
            }
            let mut updated = rhs;
            for (container, step) in containers.into_iter().zip(lowered_steps.into_iter()).rev() {
                updated = match step {
                    Err(idx_expr) => CanonExpr::Call {
                        callee: "$tbl_upd".to_string(),
                        args: vec![container, idx_expr, updated],
                    },
                    Ok(field) => CanonExpr::Call {
                        callee: "$field_upd".to_string(),
                        args: vec![container, CanonExpr::Str(format!("$field${field}")), updated],
                    },
                };
            }
            out.push(CanonStmt::Assign {
                var: root.clone(),
                rhs: updated,
            });
        }
        Pattern::Tuple(pats) => {
            if let CanonExpr::Tuple(elems) = rhs {
                if elems.len() == pats.len() {
                    if pats.len() <= 1 {
                        for (p, el) in pats.iter().zip(elems.into_iter()) {
                            emit_pattern_assign(p, el, out, tmp_counter);
                        }
                        return;
                    }
                    // Kimi:RT-1-33: Evaluate ALL tuple RHS components into fresh `$pat_tmp$<n>`
                    // temporaries BEFORE binding ANY pattern element so `(x, y) = (y, x)` is a
                    // true parallel swap instead of sequential overwrite.
                    let mut tmps = Vec::with_capacity(elems.len());
                    for el in elems {
                        let tmp = format!("$pat_tmp${}", *tmp_counter);
                        *tmp_counter += 1;
                        out.push(CanonStmt::Assign {
                            var: tmp.clone(),
                            rhs: el,
                        });
                        tmps.push(tmp);
                    }
                    for (p, tmp) in pats.iter().zip(tmps.into_iter()) {
                        emit_pattern_assign(p, CanonExpr::Var(tmp), out, tmp_counter);
                    }
                    return;
                }
                let tmp = format!("$pat_tmp${}", *tmp_counter);
                *tmp_counter += 1;
                out.push(CanonStmt::Assign {
                    var: tmp.clone(),
                    rhs: CanonExpr::Tuple(elems),
                });
                for (idx, p) in pats.iter().enumerate() {
                    if !matches!(p, Pattern::Wildcard) {
                        emit_pattern_assign(
                            p,
                            CanonExpr::Call {
                                callee: format!("$proj${idx}"),
                                args: vec![CanonExpr::Var(tmp.clone())],
                            },
                            out,
                            tmp_counter,
                        );
                    }
                }
                return;
            }
            let tmp = format!("$pat_tmp${}", *tmp_counter);
            *tmp_counter += 1;
            out.push(CanonStmt::Assign {
                var: tmp.clone(),
                rhs,
            });
            for (idx, p) in pats.iter().enumerate() {
                if !matches!(p, Pattern::Wildcard) {
                    emit_pattern_assign(
                        p,
                        CanonExpr::Call {
                            callee: format!("$proj${idx}"),
                            args: vec![CanonExpr::Var(tmp.clone())],
                        },
                        out,
                        tmp_counter,
                    );
                }
            }
        }
        other => {
            out.push(CanonStmt::Assign {
                var: pattern_primary_name(other),
                rhs,
            });
        }
    }
}

/// Exhaustive structured lowering for statements inside `Stmt::Match` arms and depth-cutoff
/// fallbacks (`DS:EXT-GW5-131`): ZERO Debug stringification, retaining all variable references
/// and observable effects!
pub(super) fn lower_match_arm_stmts(stmts: &[CanonStmt]) -> CanonExpr {
    let items: Vec<CanonExpr> = stmts
        .iter()
        .map(|bs| match bs {
            CanonStmt::Return(Some(e)) => CanonExpr::Call {
                callee: "$arm_ret".to_string(),
                args: vec![e.clone()],
            },
            CanonStmt::Return(None) => CanonExpr::Call {
                callee: "$arm_ret".to_string(),
                args: vec![CanonExpr::Call {
                    callee: "$unit".to_string(),
                    args: Vec::new(),
                }],
            },
            CanonStmt::EffectExpr(e) => e.clone(),
            CanonStmt::Assign { var, rhs } => CanonExpr::MatchArmAssign {
                target: var.clone(),
                value: Box::new(rhs.clone()),
            },
            CanonStmt::Sample { var, dist } => CanonExpr::Call {
                callee: "$arm_sample".to_string(),
                args: vec![CanonExpr::Var(var.clone()), dist.clone()],
            },
            CanonStmt::Recv { var, source } => CanonExpr::Call {
                callee: "$arm_recv".to_string(),
                args: vec![CanonExpr::Var(var.clone()), source.clone()],
            },
            CanonStmt::Verify { cond, abort_msg } => CanonExpr::Call {
                callee: "$arm_verify".to_string(),
                args: vec![
                    cond.clone(),
                    CanonExpr::Str(abort_msg.clone().unwrap_or_default()),
                ],
            },
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => CanonExpr::Call {
                callee: "$arm_if".to_string(),
                args: vec![
                    cond.clone(),
                    lower_match_arm_stmts(then_branch),
                    lower_match_arm_stmts(else_branch),
                ],
            },
            CanonStmt::For { var, iter, body } => CanonExpr::Call {
                callee: "$arm_for".to_string(),
                args: vec![
                    CanonExpr::Var(var.clone()),
                    iter.clone(),
                    lower_match_arm_stmts(body),
                ],
            },
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => CanonExpr::Call {
                callee: "$arm_while".to_string(),
                args: vec![
                    cond.clone(),
                    expected_iters.clone().unwrap_or_else(|| CanonExpr::Call {
                        callee: "$none".to_string(),
                        args: Vec::new(),
                    }),
                    lower_match_arm_stmts(body),
                ],
            },
            CanonStmt::Send { to, msg } => CanonExpr::Call {
                callee: "$arm_send".to_string(),
                args: vec![CanonExpr::Str(format!("$party${to}")), msg.clone()],
            },
            CanonStmt::LoopBarrier {
                var,
                prev_var,
                indexed,
                dep,
            } => CanonExpr::Call {
                callee: "$arm_loop_barrier".to_string(),
                args: vec![
                    CanonExpr::Var(var.clone()),
                    CanonExpr::Var(prev_var.clone()),
                    CanonExpr::Bool(*indexed),
                    dep.clone(),
                ],
            },
        })
        .collect();
    CanonExpr::Tuple(items)
}

