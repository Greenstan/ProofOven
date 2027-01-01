use super::milp_exact::{exact_obj_f64, verify_milp_solution};
use super::milp_model::{MilpCmp, MilpModel, MilpSense, MilpSolution, MilpStatus, MilpVarKind};

/// Build a HiGHS model from a [`MilpModel`] with optional zeroed objective (for
/// feasibility disambiguation when presolve returns `UnboundedOrInfeasible`).
#[cfg(feature = "bundled-highs")]
fn build_and_solve_highs(
    model: &MilpModel,
    zero_objective: bool,
    disable_presolve: bool,
) -> Result<(highs::HighsModelStatus, Vec<f64>, f64), String> {
    use highs::{HighsModelStatus, RowProblem, Sense};

    let mut pb = RowProblem::new();
    let mut cols = Vec::with_capacity(model.vars.len());
    for var in &model.vars {
        if var.lower.is_nan() || var.upper.is_nan() {
            return Err(format!("NaN bound on variable `{}`", var.name));
        }
        if !var.obj_coeff.is_finite() {
            return Err(format!("non-finite objective coefficient on `{}`", var.name));
        }
        let obj = if zero_objective { 0.0 } else { var.obj_coeff };
        let col = match var.kind {
            MilpVarKind::Binary => {
                let lo = var.lower.max(0.0);
                let hi = var.upper.min(1.0);
                if lo > hi + 1e-9 {
                    return Ok((HighsModelStatus::Infeasible, Vec::new(), f64::NAN));
                }
                pb.add_integer_column(obj, lo..=hi)
            }
            MilpVarKind::Integer | MilpVarKind::Continuous => {
                if var.lower > var.upper + 1e-9 {
                    return Ok((HighsModelStatus::Infeasible, Vec::new(), f64::NAN));
                }
                if matches!(var.kind, MilpVarKind::Integer) {
                    pb.add_integer_column(obj, var.lower..=var.upper)
                } else {
                    pb.add_column(obj, var.lower..=var.upper)
                }
            }
        };
        cols.push(col);
    }

    for con in &model.constraints {
        if !con.rhs.is_finite() {
            return Err(format!("non-finite RHS on constraint `{}`", con.name));
        }
        let norm = model.normalized_terms(&con.terms)?;
        let factors: Vec<(highs::Col, f64)> = norm.into_iter().map(|(i, c)| (cols[i], c)).collect();
        match con.cmp {
            MilpCmp::Le => pb.add_row(..=con.rhs, factors),
            MilpCmp::Ge => pb.add_row(con.rhs.., factors),
            MilpCmp::Eq => pb.add_row(con.rhs..=con.rhs, factors),
        }
    }

    let sense = match model.sense {
        MilpSense::Minimize => Sense::Minimise,
        MilpSense::Maximize => Sense::Maximise,
    };

    let mut highs_model = pb
        .try_optimise(sense)
        .map_err(|st| format!("HiGHS failed to build model: {st:?}"))?;
    highs_model.make_quiet();
    highs_model.set_option("mip_rel_gap", 0.0_f64);
    highs_model.set_option("mip_abs_gap", 0.0_f64);
    highs_model.set_option("primal_feasibility_tolerance", 1e-9_f64);
    highs_model.set_option("mip_feasibility_tolerance", 1e-9_f64);
    if disable_presolve {
        highs_model.set_option("presolve", "off");
    }

    let solved = highs_model.solve();
    let status = solved.status();
    if status == HighsModelStatus::Optimal {
        let values = solved.get_solution().columns().to_vec();
        let objective_value = solved.objective_value();
        Ok((status, values, objective_value))
    } else {
        Ok((status, Vec::new(), f64::NAN))
    }
}

/// Solve a [`MilpModel`] using bundled `HiGHS` (`#[cfg(feature = "bundled-highs")]`).
#[cfg(feature = "bundled-highs")]
pub fn solve_milp_highs(model: &MilpModel) -> Result<MilpSolution, String> {
    use highs::HighsModelStatus;

    let (status, values, objective_value) = build_and_solve_highs(model, false, false)?;
    match status {
        HighsModelStatus::Optimal => {
            if verify_milp_solution(model, &values, objective_value) {
                Ok(MilpSolution {
                    status: MilpStatus::Optimal,
                    objective_value,
                    values,
                    backend: "HiGHS".to_string(),
                })
            } else {
                Ok(MilpSolution {
                    status: MilpStatus::Unknown,
                    objective_value: f64::NAN,
                    values: Vec::new(),
                    backend: "HiGHS".to_string(),
                })
            }
        }
        HighsModelStatus::Infeasible => Ok(MilpSolution {
            status: MilpStatus::Infeasible,
            objective_value: f64::NAN,
            values: Vec::new(),
            backend: "HiGHS".to_string(),
        }),
        HighsModelStatus::Unbounded | HighsModelStatus::UnboundedOrInfeasible => {
            // Distinguish genuinely unbounded vs infeasible with a zero-objective
            // feasibility solve (presolve disabled).
            let (feas_status, feas_vals, _) = build_and_solve_highs(model, true, true)?;
            let resolved = match feas_status {
                HighsModelStatus::Optimal
                    if exact_obj_f64(model, &feas_vals)
                        .is_some_and(|o| verify_milp_solution(model, &feas_vals, o)) =>
                {
                    MilpStatus::Unbounded
                }
                HighsModelStatus::Infeasible => MilpStatus::Infeasible,
                _ => MilpStatus::Unknown,
            };
            Ok(MilpSolution {
                status: resolved,
                objective_value: f64::NAN,
                values: Vec::new(),
                backend: "HiGHS".to_string(),
            })
        }
        _ => Ok(MilpSolution {
            status: MilpStatus::Unknown,
            objective_value: f64::NAN,
            values: Vec::new(),
            backend: "HiGHS".to_string(),
        }),
    }
}
