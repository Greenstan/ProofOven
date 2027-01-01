use super::milp_exact::{exact_obj_f64, solve_continuous_lp_exact, verify_milp_solution};
use super::milp_model::{MilpCmp, MilpModel, MilpSense, MilpSolution, MilpStatus, MilpVarKind};

/// Pure-Rust branch-and-bound + feasibility-based bound-tightening (FBBT) MILP fallback.
///
/// Always compiled in (zero C/C++ dependencies) so `--no-default-features` and
/// `proofoven-wasm` can solve small/medium bounded integer & binary MILPs cleanly.
pub fn solve_milp_fallback(model: &MilpModel) -> Result<MilpSolution, String> {
    const EPS: f64 = 1e-9;
    const MAX_NODES: usize = 500_000;

    let n = model.vars.len();
    let sign = match model.sense {
        MilpSense::Minimize => 1.0,
        MilpSense::Maximize => -1.0,
    };
    let obj: Vec<f64> = model.vars.iter().map(|v| sign * v.obj_coeff).collect();
    let is_int: Vec<bool> = model
        .vars
        .iter()
        .map(|v| matches!(v.kind, MilpVarKind::Binary | MilpVarKind::Integer))
        .collect();

    let mut init_lb = Vec::with_capacity(n);
    let mut init_ub = Vec::with_capacity(n);
    let mut has_unbounded = false;
    for v in &model.vars {
        if v.lower.is_nan() || v.upper.is_nan() {
            return Err(format!("NaN bound on variable `{}`", v.name));
        }
        if !v.obj_coeff.is_finite() {
            return Err(format!("non-finite objective coefficient on `{}`", v.name));
        }
        let (lo, hi) = match v.kind {
            MilpVarKind::Binary => (v.lower.max(0.0).ceil(), v.upper.min(1.0).floor()),
            MilpVarKind::Integer => (v.lower.ceil(), v.upper.floor()),
            MilpVarKind::Continuous => (v.lower, v.upper),
        };
        if !lo.is_finite() || !hi.is_finite() {
            has_unbounded = true;
            init_lb.push(lo);
            init_ub.push(hi);
            continue;
        }
        if lo > hi + EPS {
            return Ok(MilpSolution {
                status: MilpStatus::Infeasible,
                objective_value: f64::NAN,
                values: Vec::new(),
                backend: "pure-Rust branch-and-bound".to_string(),
            });
        }
        init_lb.push(lo);
        init_ub.push(hi);
    }

    if has_unbounded {
        // Never silently clamp unbounded variables to [-1e6, 1e6] and report Optimal/Infeasible.
        return Ok(MilpSolution {
            status: MilpStatus::Unknown,
            objective_value: f64::NAN,
            values: Vec::new(),
            backend: "pure-Rust branch-and-bound".to_string(),
        });
    }

    // Pure bounded continuous LP: solve directly with exact rational simplex + binary search.
    if n > 0 && is_int.iter().all(|&b| !b) {
        return solve_continuous_lp_exact(model, &init_lb, &init_ub);
    }

    // Normalize all constraints into `<=` form: `sum a_j x_j <= rhs`,
    // merging duplicate terms in exact rational arithmetic to avoid cancellation.
    let mut le_rows: Vec<(Vec<(usize, f64)>, f64)> = Vec::new();
    for con in &model.constraints {
        if !con.rhs.is_finite() {
            return Err(format!("non-finite RHS on constraint `{}`", con.name));
        }
        let norm = model.normalized_terms(&con.terms)?;
        match con.cmp {
            MilpCmp::Le => le_rows.push((norm, con.rhs)),
            MilpCmp::Ge => {
                let neg = norm.into_iter().map(|(i, c)| (i, -c)).collect();
                le_rows.push((neg, -con.rhs));
            }
            MilpCmp::Eq => {
                let neg = norm.iter().map(|&(i, c)| (i, -c)).collect();
                le_rows.push((norm, con.rhs));
                le_rows.push((neg, -con.rhs));
            }
        }
    }

    // Precompute constraint degree per variable for branching heuristic.
    let mut var_degree = vec![0usize; n];
    for (row, _) in &le_rows {
        for &(j, _) in row {
            var_degree[j] += 1;
        }
    }

    let all_int_obj = model
        .vars
        .iter()
        .all(|v| matches!(v.kind, MilpVarKind::Binary | MilpVarKind::Integer))
        && obj.iter().all(|&c| (c - c.round()).abs() <= 1e-9);

    // Feasibility-based bound tightening (FBBT) on `<=` constraints.
    // Rows with high dynamic range are skipped so floating cancellation can never
    // prune a feasible point or accept an infeasible tightening.
    let propagate = |lb: &mut [f64], ub: &mut [f64]| -> bool {
        let mut changed = true;
        let mut iters = 0usize;
        while changed && iters < 64 {
            changed = false;
            iters += 1;
            for (row, rhs) in &le_rows {
                let mut min_act = 0.0;
                let mut sum_abs = 0.0;
                let mut max_term_abs = rhs.abs();
                for &(j, a) in row {
                    let prod = if a > 0.0 { a * lb[j] } else { a * ub[j] };
                    let pa = prod.abs();
                    sum_abs += pa;
                    if pa > max_term_abs {
                        max_term_abs = pa;
                    }
                    min_act += prod;
                }
                let scale = rhs.abs().max(1.0);
                if !min_act.is_finite()
                    || !sum_abs.is_finite()
                    || max_term_abs > 1e8 * scale
                    || sum_abs > 1e8 * scale
                {
                    continue;
                }
                let err_bound = (row.len() as f64 + 4.0) * 1e-14 * (sum_abs + rhs.abs());
                if min_act > *rhs + 1e-7_f64.max(err_bound) {
                    return false;
                }
                for &(j, a) in row {
                    let contrib = if a > 0.0 { a * lb[j] } else { a * ub[j] };
                    let rest_min = min_act - contrib;
                    let max_slack = *rhs - rest_min + err_bound;
                    if a > 0.0 {
                        let mut new_ub = max_slack / a;
                        new_ub += 1e-12 * new_ub.abs();
                        if is_int[j] {
                            new_ub = (new_ub + 1e-9).floor();
                        }
                        if new_ub < ub[j] - EPS {
                            ub[j] = new_ub;
                            if lb[j] > ub[j] + EPS {
                                return false;
                            }
                            changed = true;
                        }
                    } else if a < 0.0 {
                        let mut new_lb = max_slack / a;
                        new_lb -= 1e-12 * new_lb.abs();
                        if is_int[j] {
                            new_lb = (new_lb - 1e-9).ceil();
                        }
                        if new_lb > lb[j] + EPS {
                            lb[j] = new_lb;
                            if lb[j] > ub[j] + EPS {
                                return false;
                            }
                            changed = true;
                        }
                    }
                }
            }
        }
        true
    };

    if !propagate(&mut init_lb, &mut init_ub) {
        return Ok(MilpSolution {
            status: MilpStatus::Infeasible,
            objective_value: f64::NAN,
            values: Vec::new(),
            backend: "pure-Rust branch-and-bound".to_string(),
        });
    }

    // Iterative DFS stack for branch-and-bound.
    let mut stack: Vec<(Vec<f64>, Vec<f64>)> = vec![(init_lb, init_ub)];
    let mut best_obj = f64::INFINITY;
    let mut best_vals: Option<Vec<f64>> = None;
    let mut nodes = 0usize;
    let mut hit_budget = false;

    while let Some((mut lb, mut ub)) = stack.pop() {
        nodes += 1;
        if nodes > MAX_NODES {
            hit_budget = true;
            break;
        }
        if !propagate(&mut lb, &mut ub) {
            continue;
        }

        // Compute interval lower bound on minimized objective, skipping pruning when
        // objective terms have high dynamic range that could suffer f64 cancellation.
        let mut obj_lb = 0.0;
        let mut obj_sum_abs = 0.0;
        for j in 0..n {
            let term = if obj[j] >= 0.0 {
                obj[j] * lb[j]
            } else {
                obj[j] * ub[j]
            };
            obj_sum_abs += term.abs();
            obj_lb += term;
        }
        let cutoff = if all_int_obj && best_obj.is_finite() {
            best_obj - 1.0 + 1e-7
        } else {
            best_obj - 1e-7
        };
        if best_obj.is_finite()
            && obj_lb.is_finite()
            && obj_sum_abs.is_finite()
            && obj_sum_abs <= 1e8 * best_obj.abs().max(1.0)
            && obj_lb > cutoff
        {
            continue;
        }

        // Pick an unfixed variable to branch on (prioritize integer/binary; once all
        // integer/binary variables are fixed, fall through to exact LP solve instead
        // of bisecting continuous boxes).
        let mut branch_var: Option<usize> = None;
        let mut best_score = f64::NEG_INFINITY;
        for j in 0..n {
            if !is_int[j] {
                continue;
            }
            let span = ub[j] - lb[j];
            if span > 1e-7 {
                let score = 1000.0
                    + obj[j].abs() * 10.0
                    + (var_degree[j] as f64)
                    - span.min(100.0) * 0.01;
                if score > best_score {
                    best_score = score;
                    branch_var = Some(j);
                }
            }
        }

        let Some(v) = branch_var else {
            // Check whether any continuous variable still spans a non-degenerate interval.
            let has_open_continuous = (0..n).any(|j| !is_int[j] && (ub[j] - lb[j]) > 1e-9);
            if has_open_continuous {
                // Use exact rational LP solve on the fixed-integer leaf box so we never
                // discard a feasible interior point or falsely declare Infeasible.
                match solve_continuous_lp_exact(model, &lb, &ub) {
                    Ok(lp_sol) => match lp_sol.status {
                        MilpStatus::Optimal => {
                            let val_obj = sign * lp_sol.objective_value;
                            if val_obj < best_obj - 1e-9 {
                                best_obj = val_obj;
                                best_vals = Some(lp_sol.values);
                            }
                        }
                        MilpStatus::Infeasible => {}
                        MilpStatus::Unbounded | MilpStatus::Unknown => {
                            hit_budget = true;
                        }
                    },
                    Err(_) => {
                        hit_budget = true;
                    }
                }
                continue;
            }

            // All variables fixed: evaluate candidate point and independently verify.
            let mut pt = vec![0.0; n];
            for j in 0..n {
                pt[j] = if is_int[j] {
                    lb[j].round()
                } else {
                    0.5 * (lb[j] + ub[j])
                };
            }
            if let Some(exact_obj) = exact_obj_f64(model, &pt) {
                let val_obj = sign * exact_obj;
                if verify_milp_solution(model, &pt, exact_obj) && val_obj < best_obj - 1e-9 {
                    best_obj = val_obj;
                    best_vals = Some(pt);
                }
            }
            continue;
        };

        // Branch variable `v`: push less-promising branch first so more-promising branch pops first.
        if is_int[v] {
            let mid = ((lb[v] + ub[v]) * 0.5).floor();
            let left_lb = lb.clone();
            let mut left_ub = ub.clone();
            left_ub[v] = mid;

            let mut right_lb = lb;
            let right_ub = ub;
            right_lb[v] = mid + 1.0;

            if obj[v] >= 0.0 {
                // Smaller values of v preferred -> push right first, left second.
                stack.push((right_lb, right_ub));
                stack.push((left_lb, left_ub));
            } else {
                stack.push((left_lb, left_ub));
                stack.push((right_lb, right_ub));
            }
        } else {
            let mid = 0.5 * (lb[v] + ub[v]);
            let left_lb = lb.clone();
            let mut left_ub = ub.clone();
            left_ub[v] = mid;

            let mut right_lb = lb;
            let right_ub = ub;
            right_lb[v] = mid;

            if obj[v] >= 0.0 {
                stack.push((right_lb, right_ub));
                stack.push((left_lb, left_ub));
            } else {
                stack.push((left_lb, left_ub));
                stack.push((right_lb, right_ub));
            }
        }
    }

    match best_vals {
        Some(vals) if !hit_budget && verify_milp_solution(model, &vals, sign * best_obj) => {
            Ok(MilpSolution {
                status: MilpStatus::Optimal,
                objective_value: sign * best_obj,
                values: vals,
                backend: "pure-Rust branch-and-bound".to_string(),
            })
        }
        Some(vals) => Ok(MilpSolution {
            status: MilpStatus::Unknown,
            objective_value: sign * best_obj,
            values: vals,
            backend: "pure-Rust branch-and-bound".to_string(),
        }),
        None if !hit_budget => Ok(MilpSolution {
            status: MilpStatus::Infeasible,
            objective_value: f64::NAN,
            values: Vec::new(),
            backend: "pure-Rust branch-and-bound".to_string(),
        }),
        None => Ok(MilpSolution {
            status: MilpStatus::Unknown,
            objective_value: f64::NAN,
            values: Vec::new(),
            backend: "pure-Rust branch-and-bound".to_string(),
        }),
    }
}

/// Solve a [`MilpModel`] using bundled `HiGHS` when feature `bundled-highs` is
/// enabled, or the pure-Rust branch-and-bound fallback otherwise.
pub fn solve_milp(model: &MilpModel) -> Result<MilpSolution, String> {
    #[cfg(feature = "bundled-highs")]
    {
        match super::milp_highs::solve_milp_highs(model) {
            Ok(sol) => Ok(sol),
            // HiGHS rejects valid finite matrix values > 1e15 (`large_matrix_value`).
            // Fall back to the exact-rational-verified pure-Rust solver; invalid models
            // (NaN bounds, non-finite coeffs/RHS, bad var indices) still return Err.
            Err(highs_err) => {
                if highs_err.starts_with("HiGHS failed to build model:") {
                    solve_milp_fallback(model)
                } else {
                    Err(highs_err)
                }
            }
        }
    }
    #[cfg(not(feature = "bundled-highs"))]
    {
        solve_milp_fallback(model)
    }
}
