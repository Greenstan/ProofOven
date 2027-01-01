use std::collections::BTreeMap;

use num_bigint::BigInt;

use super::milp_model::{MilpCmp, MilpModel, MilpSense, MilpSolution, MilpStatus, MilpVarKind};
use crate::uf_lia::{ArithConstraint, LinExpr, LraResult, Rat, solve_lra};

impl MilpModel {
    /// Merge duplicate variable references inside a constraint's linear expression
    /// using exact rational arithmetic so cancelling duplicates are never lost in `f64`.
    pub(super) fn normalized_terms(&self, terms: &[(usize, f64)]) -> Result<Vec<(usize, f64)>, String> {
        let mut merged_rat: BTreeMap<usize, Rat> = BTreeMap::new();
        for &(var_idx, coeff) in terms {
            if var_idx >= self.vars.len() {
                return Err(format!(
                    "variable index {var_idx} out of bounds (num_vars = {})",
                    self.vars.len()
                ));
            }
            let cr = f64_to_rat(coeff)
                .ok_or_else(|| format!("non-finite coefficient for variable {var_idx}"))?;
            let entry = merged_rat.entry(var_idx).or_insert_with(Rat::zero);
            *entry = &*entry + &cr;
        }
        Ok(merged_rat
            .into_iter()
            .filter(|(_, r)| !r.is_zero())
            .map(|(i, r)| (i, rat_to_f64(&r)))
            .collect())
    }
}

/// Independently verify a candidate MILP solution against all original variable
/// bounds, integrality requirements, linear constraints, and objective value.
///
/// All constraint LHS and objective evaluations use exact rational arithmetic
/// (`f64_to_rat`) on the raw (unmerged) term lists, so catastrophic `f64` term
/// cancellation cannot mask infeasible solutions or objective errors.
pub(super) fn verify_milp_solution(model: &MilpModel, values: &[f64], claimed_obj: f64) -> bool {
    if values.len() != model.vars.len() || !claimed_obj.is_finite() {
        return false;
    }
    let mut eval_rats: Vec<Rat> = Vec::with_capacity(model.vars.len());
    let mut is_int_var: Vec<bool> = Vec::with_capacity(model.vars.len());
    for (v, &val) in model.vars.iter().zip(values.iter()) {
        if !val.is_finite() || v.lower.is_nan() || v.upper.is_nan() || !v.obj_coeff.is_finite() {
            return false;
        }
        let (lo, hi) = match v.kind {
            MilpVarKind::Binary => (v.lower.max(0.0), v.upper.min(1.0)),
            MilpVarKind::Integer | MilpVarKind::Continuous => (v.lower, v.upper),
        };
        match v.kind {
            MilpVarKind::Binary | MilpVarKind::Integer => {
                if (val - val.round()).abs() > 1e-6 {
                    return false;
                }
                let Some(val_r) = f64_to_rat(val.round()) else {
                    return false;
                };
                if lo.is_finite() {
                    let Some(lo_r) = f64_to_rat(lo) else {
                        return false;
                    };
                    if val_r < lo_r {
                        return false;
                    }
                } else if lo > 0.0 {
                    return false;
                }
                if hi.is_finite() {
                    let Some(hi_r) = f64_to_rat(hi) else {
                        return false;
                    };
                    if val_r > hi_r {
                        return false;
                    }
                } else if hi < 0.0 {
                    return false;
                }
                eval_rats.push(val_r);
                is_int_var.push(true);
            }
            MilpVarKind::Continuous => {
                let Some(val_r) = f64_to_rat(val) else {
                    return false;
                };
                if lo.is_finite() {
                    let Some(lo_r) = f64_to_rat(lo) else {
                        return false;
                    };
                    let Some(tol_r) = f64_to_rat(1e-6_f64 * lo.abs().max(1.0)) else {
                        return false;
                    };
                    if &val_r + &tol_r < lo_r {
                        return false;
                    }
                } else if lo > 0.0 {
                    return false;
                }
                if hi.is_finite() {
                    let Some(hi_r) = f64_to_rat(hi) else {
                        return false;
                    };
                    let Some(tol_r) = f64_to_rat(1e-6_f64 * hi.abs().max(1.0)) else {
                        return false;
                    };
                    if val_r > &hi_r + &tol_r {
                        return false;
                    }
                } else if hi < 0.0 {
                    return false;
                }
                eval_rats.push(val_r);
                is_int_var.push(false);
            }
        }
    }
    for con in &model.constraints {
        if !con.rhs.is_finite() {
            return false;
        }
        let mut lhs_rat = Rat::zero();
        let mut all_int_con = true;
        for &(i, c) in &con.terms {
            if i >= model.vars.len() || !c.is_finite() {
                return false;
            }
            if c == 0.0 {
                continue;
            }
            if !is_int_var[i] {
                all_int_con = false;
            }
            let Some(cr) = f64_to_rat(c) else {
                return false;
            };
            lhs_rat = &lhs_rat + &(&cr * &eval_rats[i]);
        }
        let Some(rhs_rat) = f64_to_rat(con.rhs) else {
            return false;
        };
        let ok = if all_int_con {
            // Exact comparison on integer/binary rows: zero floating tolerance.
            match con.cmp {
                MilpCmp::Le => lhs_rat <= rhs_rat,
                MilpCmp::Ge => lhs_rat >= rhs_rat,
                MilpCmp::Eq => lhs_rat == rhs_rat,
            }
        } else {
            // Tight tolerance scaled only by max(1.0, |rhs|), NEVER by sum(|c_i * x_i|).
            let Some(tol_r) = f64_to_rat(1e-6_f64 * con.rhs.abs().max(1.0)) else {
                return false;
            };
            match con.cmp {
                MilpCmp::Le => lhs_rat <= &rhs_rat + &tol_r,
                MilpCmp::Ge => &lhs_rat + &tol_r >= rhs_rat,
                MilpCmp::Eq => (&lhs_rat - &rhs_rat).abs() <= tol_r,
            }
        };
        if !ok {
            return false;
        }
    }
    let mut obj_rat = Rat::zero();
    for (v, val_r) in model.vars.iter().zip(eval_rats.iter()) {
        let Some(cr) = f64_to_rat(v.obj_coeff) else {
            return false;
        };
        obj_rat = &obj_rat + &(&cr * val_r);
    }
    let Some(claimed_obj_rat) = f64_to_rat(claimed_obj) else {
        return false;
    };
    let Some(obj_tol_r) = f64_to_rat(1e-6_f64 * claimed_obj.abs().max(1.0)) else {
        return false;
    };
    (&obj_rat - &claimed_obj_rat).abs() <= obj_tol_r
}

/// Evaluate a model's objective value in exact rational arithmetic before converting to `f64`.
pub(super) fn exact_obj_f64(model: &MilpModel, values: &[f64]) -> Option<f64> {
    if values.len() != model.vars.len() {
        return None;
    }
    let mut obj_rat = Rat::zero();
    for (v, &val) in model.vars.iter().zip(values.iter()) {
        let cr = f64_to_rat(v.obj_coeff)?;
        let vr = match v.kind {
            MilpVarKind::Binary | MilpVarKind::Integer if val.is_finite() => {
                f64_to_rat(val.round())?
            }
            _ => f64_to_rat(val)?,
        };
        obj_rat = &obj_rat + &(&cr * &vr);
    }
    let out = rat_to_f64(&obj_rat);
    out.is_finite().then_some(out)
}

/// Convert a finite IEEE-754 `f64` into its exact rational representation.
fn f64_to_rat(x: f64) -> Option<Rat> {
    if !x.is_finite() {
        return None;
    }
    if x == 0.0 {
        return Some(Rat::zero());
    }
    let bits = x.to_bits();
    let neg = (bits >> 63) != 0;
    let exp_bits = ((bits >> 52) & 0x7ff) as i32;
    let frac_bits = bits & ((1u64 << 52) - 1);
    let (mut mant, exp2) = if exp_bits == 0 {
        (frac_bits, -1074i32)
    } else {
        ((1u64 << 52) | frac_bits, exp_bits - 1023 - 52)
    };
    let mut shift = exp2;
    while mant != 0 && (mant & 1) == 0 {
        mant >>= 1;
        shift += 1;
    }
    let mut num = BigInt::from(mant);
    if neg {
        num = -num;
    }
    if shift >= 0 {
        num <<= shift as usize;
        Some(Rat::from_bigint(num))
    } else {
        let den = BigInt::from(1u8) << ((-shift) as usize);
        Some(Rat::new(num, den))
    }
}

/// Approximate a `Rat` as `f64` (using exact mantissa/exponent via `BigInt` strings).
fn rat_to_f64(r: &Rat) -> f64 {
    let n_str = r.numer().to_string();
    let d_str = r.denom().to_string();
    if let (Ok(nf), Ok(df)) = (n_str.parse::<f64>(), d_str.parse::<f64>())
        && nf.is_finite()
        && df.is_finite()
        && df != 0.0
    {
        return nf / df;
    }
    // Scale numerator and denominator down by matching bit shifts.
    let nb = r.numer().bits() as i64;
    let db = r.denom().bits() as i64;
    let shift = (nb.max(db) - 100).max(0) as usize;
    let sn = (r.numer() >> shift).to_string().parse::<f64>().unwrap_or(0.0);
    let sd = (r.denom() >> shift).to_string().parse::<f64>().unwrap_or(1.0);
    sn / sd
}

/// Solve a bounded continuous LP box via exact rational simplex (`solve_lra`) and
/// binary search on the objective value.
pub(super) fn solve_continuous_lp_exact(
    model: &MilpModel,
    lb: &[f64],
    ub: &[f64],
) -> Result<MilpSolution, String> {
    let n = model.vars.len();
    let budget = crate::SolverBudget::new(20_000, 4_096, 16, 256);
    let mut base_constraints: Vec<ArithConstraint> = Vec::with_capacity(model.constraints.len() + 2 * n);

    for j in 0..n {
        let vname = format!("x{j}");
        let lo_r = f64_to_rat(lb[j]).ok_or_else(|| "non-finite LP lower bound".to_string())?;
        let hi_r = f64_to_rat(ub[j]).ok_or_else(|| "non-finite LP upper bound".to_string())?;
        if lo_r > hi_r {
            return Ok(MilpSolution {
                status: MilpStatus::Infeasible,
                objective_value: f64::NAN,
                values: Vec::new(),
                backend: "pure-Rust exact LRA".to_string(),
            });
        }
        base_constraints.push(ArithConstraint::ge(
            LinExpr::var(vname.clone()),
            LinExpr::constant(lo_r),
        ));
        base_constraints.push(ArithConstraint::le(
            LinExpr::var(vname),
            LinExpr::constant(hi_r),
        ));
    }

    for con in &model.constraints {
        if !con.rhs.is_finite() {
            return Err(format!("non-finite RHS on constraint `{}`", con.name));
        }
        // Merge duplicate terms inside exact rational `LinExpr` so cancelling
        // floating-point duplicates never drop terms.
        let mut lhs = LinExpr::zero();
        for &(j, c) in &con.terms {
            if j >= n {
                return Err(format!(
                    "variable index {j} out of bounds (num_vars = {n})"
                ));
            }
            let cr = f64_to_rat(c).ok_or_else(|| "non-finite LP coeff".to_string())?;
            lhs = lhs.add(&LinExpr::term(format!("x{j}"), cr));
        }
        let rhs_r = f64_to_rat(con.rhs).ok_or_else(|| "non-finite LP rhs".to_string())?;
        let ac = match con.cmp {
            MilpCmp::Le => ArithConstraint::le(lhs, LinExpr::constant(rhs_r)),
            MilpCmp::Ge => ArithConstraint::ge(lhs, LinExpr::constant(rhs_r)),
            MilpCmp::Eq => ArithConstraint::eq(lhs, LinExpr::constant(rhs_r)),
        };
        base_constraints.push(ac);
    }

    let feas_model = match solve_lra(&base_constraints, budget) {
        LraResult::Sat(m) => m,
        LraResult::Unsat(_) => {
            return Ok(MilpSolution {
                status: MilpStatus::Infeasible,
                objective_value: f64::NAN,
                values: Vec::new(),
                backend: "pure-Rust exact LRA".to_string(),
            });
        }
        LraResult::Unknown => {
            return Ok(MilpSolution {
                status: MilpStatus::Unknown,
                objective_value: f64::NAN,
                values: Vec::new(),
                backend: "pure-Rust exact LRA".to_string(),
            });
        }
    };

    let sign = match model.sense {
        MilpSense::Minimize => 1.0,
        MilpSense::Maximize => -1.0,
    };
    let mut obj_expr = LinExpr::zero();
    let mut lo_rat = Rat::zero();
    let mut hi_rat = Rat::zero();
    for j in 0..n {
        let coeff = sign * model.vars[j].obj_coeff;
        let cr = f64_to_rat(coeff).ok_or_else(|| "non-finite LP objective coeff".to_string())?;
        let lo_r = f64_to_rat(lb[j]).ok_or_else(|| "non-finite LP bound".to_string())?;
        let hi_r = f64_to_rat(ub[j]).ok_or_else(|| "non-finite LP bound".to_string())?;
        lo_rat = &lo_rat + &(if cr.is_negative() { &cr * &hi_r } else { &cr * &lo_r });
        let mv = feas_model.get(&format!("x{j}")).cloned().unwrap_or_else(Rat::zero);
        hi_rat = &hi_rat + &(&cr * &mv);
        obj_expr = obj_expr.add(&LinExpr::term(format!("x{j}"), cr));
    }

    let mut best_model = feas_model;
    let two = Rat::from_int(2);
    let mut exact_opt = lo_rat == hi_rat;
    if !exact_opt {
        let mut lo = lo_rat;
        let mut hi = hi_rat.clone();
        for _ in 0..64 {
            let hi_f = rat_to_f64(&hi);
            let lo_f = rat_to_f64(&lo);
            if (hi_f - lo_f).abs() <= 1e-9 * (1.0 + hi_f.abs().max(lo_f.abs())) {
                exact_opt = true;
                break;
            }
            let mid = &(&lo + &hi) / &two;
            let mut probe = base_constraints.clone();
            probe.push(ArithConstraint::le(obj_expr.clone(), LinExpr::constant(mid.clone())));
            match solve_lra(&probe, budget) {
                LraResult::Sat(m) => {
                    hi = obj_expr.eval(&m);
                    best_model = m;
                }
                LraResult::Unsat(_) => {
                    lo = mid;
                }
                LraResult::Unknown => {
                    break;
                }
            }
        }
    }

    let vals: Vec<f64> = (0..n)
        .map(|j| {
            best_model
                .get(&format!("x{j}"))
                .map(rat_to_f64)
                .unwrap_or(lb[j])
        })
        .collect();
    let obj_val = exact_obj_f64(model, &vals).unwrap_or(f64::NAN);
    let verified = obj_val.is_finite() && verify_milp_solution(model, &vals, obj_val);
    Ok(MilpSolution {
        status: if exact_opt && verified {
            MilpStatus::Optimal
        } else {
            MilpStatus::Unknown
        },
        objective_value: obj_val,
        values: vals,
        backend: "pure-Rust exact LRA".to_string(),
    })
}
