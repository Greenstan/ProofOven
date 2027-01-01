use std::collections::{BTreeMap, BTreeSet};

use super::linexpr::{ArithConstraint, ArithOp, LraResult};
use super::rat::Rat;
use crate::SolverBudget;

// ============================================================================
// Infinitesimal Delta-Rational for Strict Inequalities (`r + k * delta`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
struct DeltaRat {
    real: Rat,
    delta: Rat,
}

impl DeltaRat {
    fn zero() -> Self {
        Self {
            real: Rat::zero(),
            delta: Rat::zero(),
        }
    }

    fn from_rat(r: Rat) -> Self {
        Self {
            real: r,
            delta: Rat::zero(),
        }
    }

    fn new(real: Rat, delta: Rat) -> Self {
        Self { real, delta }
    }

    fn add(&self, other: &Self) -> Self {
        Self {
            real: &self.real + &other.real,
            delta: &self.delta + &other.delta,
        }
    }

    fn sub(&self, other: &Self) -> Self {
        Self {
            real: &self.real - &other.real,
            delta: &self.delta - &other.delta,
        }
    }

    fn mul_rat(&self, s: &Rat) -> Self {
        Self {
            real: &self.real * s,
            delta: &self.delta * s,
        }
    }

    fn div_rat(&self, s: &Rat) -> Self {
        Self {
            real: &self.real / s,
            delta: &self.delta / s,
        }
    }
}

impl PartialOrd for DeltaRat {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for DeltaRat {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.real
            .cmp(&other.real)
            .then_with(|| self.delta.cmp(&other.delta))
    }
}

// ============================================================================
// Exact General Simplex (`QF_LRA`)
// ============================================================================

/// Solve a conjunction of linear rational arithmetic constraints (`QF_LRA`)
/// using exact Dutertre-de Moura General Simplex with Bland's rule and
/// infinitesimal delta-perturbation for strict inequalities.
///
/// Every returned `Sat(model)` is independently verified against all input
/// constraints before returning.
pub fn solve_lra(constraints: &[ArithConstraint], budget: SolverBudget) -> LraResult {
    // 1. Collect all original variable names in deterministic sorted order (ignoring zero coeffs).
    let mut var_names_set = BTreeSet::new();
    for c in constraints {
        for (v, coeff) in &c.lhs.coeffs {
            if !coeff.is_zero() {
                var_names_set.insert(v.clone());
            }
        }
        for (v, coeff) in &c.rhs.coeffs {
            if !coeff.is_zero() {
                var_names_set.insert(v.clone());
            }
        }
    }
    let orig_vars: Vec<String> = var_names_set.into_iter().collect();
    let mut var_to_id: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, name) in orig_vars.iter().enumerate() {
        var_to_id.insert(name.clone(), idx);
    }
    let num_orig = orig_vars.len();

    // Bounds for every variable (original + slack).
    let mut lower: Vec<Option<DeltaRat>> = vec![None; num_orig];
    let mut upper: Vec<Option<DeltaRat>> = vec![None; num_orig];

    // Sparse tableau: maps basic variable ID -> map of (non-basic var ID -> coeff).
    let mut tableau: BTreeMap<usize, BTreeMap<usize, Rat>> = BTreeMap::new();

    let tighten_lower = |bounds: &mut [Option<DeltaRat>], vid: usize, b: DeltaRat| {
        match &bounds[vid] {
            Some(cur) if cur >= &b => {}
            _ => bounds[vid] = Some(b),
        }
    };
    let tighten_upper = |bounds: &mut [Option<DeltaRat>], vid: usize, b: DeltaRat| {
        match &bounds[vid] {
            Some(cur) if cur <= &b => {}
            _ => bounds[vid] = Some(b),
        }
    };

    // 2. Normalize each constraint to `expr <op> rhs_const` and build tableau rows.
    for (c_idx, c) in constraints.iter().enumerate() {
        let mut diff = c.lhs.sub(&c.rhs);
        diff.normalize();
        let rhs_const = -&diff.constant;

        // Constant-only constraint (0 <op> rhs_const).
        if diff.coeffs.is_empty() {
            let z = Rat::zero();
            let ok = match c.op {
                ArithOp::Le => z <= rhs_const,
                ArithOp::Lt => z < rhs_const,
                ArithOp::Ge => z >= rhs_const,
                ArithOp::Gt => z > rhs_const,
                ArithOp::Eq => z == rhs_const,
            };
            if !ok {
                return LraResult::Unsat(format!(
                    "constant arithmetic contradiction at constraint {c_idx}"
                ));
            }
            continue;
        }

        // Single-variable constraint: directly tighten variable bounds.
        if diff.coeffs.len() == 1 {
            let Some((vname, coeff)) = diff.coeffs.iter().next() else {
                continue;
            };
            if coeff.is_zero() {
                continue;
            }
            let vid = var_to_id[vname];
            let bound_val = &rhs_const / coeff;
            let op = if coeff.is_negative() {
                match c.op {
                    ArithOp::Le => ArithOp::Ge,
                    ArithOp::Lt => ArithOp::Gt,
                    ArithOp::Ge => ArithOp::Le,
                    ArithOp::Gt => ArithOp::Lt,
                    ArithOp::Eq => ArithOp::Eq,
                }
            } else {
                c.op
            };
            match op {
                ArithOp::Le => tighten_upper(&mut upper, vid, DeltaRat::from_rat(bound_val)),
                ArithOp::Lt => {
                    tighten_upper(&mut upper, vid, DeltaRat::new(bound_val, Rat::from_int(-1)))
                }
                ArithOp::Ge => tighten_lower(&mut lower, vid, DeltaRat::from_rat(bound_val)),
                ArithOp::Gt => {
                    tighten_lower(&mut lower, vid, DeltaRat::new(bound_val, Rat::from_int(1)))
                }
                ArithOp::Eq => {
                    tighten_lower(&mut lower, vid, DeltaRat::from_rat(bound_val.clone()));
                    tighten_upper(&mut upper, vid, DeltaRat::from_rat(bound_val));
                }
            }
            continue;
        }

        // Multi-variable constraint: introduce a slack variable `s = sum a_i x_i`.
        let slack_id = lower.len();
        lower.push(None);
        upper.push(None);

        let mut row = BTreeMap::new();
        for (vname, coeff) in &diff.coeffs {
            row.insert(var_to_id[vname], coeff.clone());
        }
        tableau.insert(slack_id, row);

        match c.op {
            ArithOp::Le => tighten_upper(&mut upper, slack_id, DeltaRat::from_rat(rhs_const)),
            ArithOp::Lt => {
                tighten_upper(
                    &mut upper,
                    slack_id,
                    DeltaRat::new(rhs_const, Rat::from_int(-1)),
                );
            }
            ArithOp::Ge => tighten_lower(&mut lower, slack_id, DeltaRat::from_rat(rhs_const)),
            ArithOp::Gt => {
                tighten_lower(
                    &mut lower,
                    slack_id,
                    DeltaRat::new(rhs_const, Rat::from_int(1)),
                );
            }
            ArithOp::Eq => {
                tighten_lower(&mut lower, slack_id, DeltaRat::from_rat(rhs_const.clone()));
                tighten_upper(&mut upper, slack_id, DeltaRat::from_rat(rhs_const));
            }
        }
    }

    let total_vars = lower.len();

    // 3. Check immediate bound conflicts `lower > upper`.
    for vid in 0..total_vars {
        if let (Some(l), Some(u)) = (&lower[vid], &upper[vid])
            && l > u
        {
            return LraResult::Unsat(format!("inconsistent bounds on variable id {vid}"));
        }
    }

    // 4. Initialize non-basic variables within their bounds and compute basic values.
    let mut vals: Vec<DeltaRat> = vec![DeltaRat::zero(); total_vars];
    for vid in 0..num_orig {
        if let Some(l) = &lower[vid]
            && vals[vid] < *l
        {
            vals[vid] = l.clone();
        }
        if let Some(u) = &upper[vid]
            && vals[vid] > *u
        {
            vals[vid] = u.clone();
        }
    }
    for (&basic_id, row) in &tableau {
        let mut acc = DeltaRat::zero();
        for (&nb_id, coeff) in row {
            acc = acc.add(&vals[nb_id].mul_rat(coeff));
        }
        vals[basic_id] = acc;
    }

    // 5. General Simplex pivot loop with Bland's rule.
    let mut steps = 0usize;
    loop {
        // Bland's rule: find smallest-index basic variable violating its bounds.
        let mut violating: Option<(usize, bool)> = None; // (basic_id, is_below_lower)
        for &basic_id in tableau.keys() {
            if let Some(l) = &lower[basic_id]
                && vals[basic_id] < *l
            {
                violating = Some((basic_id, true));
                break;
            }
            if let Some(u) = &upper[basic_id]
                && vals[basic_id] > *u
            {
                violating = Some((basic_id, false));
                break;
            }
        }

        let Some((basic_id, is_below_lower)) = violating else {
            // All basic and non-basic variables satisfy their bounds!
            break;
        };

        if steps >= budget.max_steps {
            return LraResult::Unknown;
        }
        steps += 1;

        // Find smallest-index suitable non-basic variable in `basic_id`'s row.
        let row = &tableau[&basic_id];
        let mut entering: Option<(usize, Rat)> = None;
        for (&nb_id, coeff) in row {
            let can_inc_nb = match &upper[nb_id] {
                Some(u) => vals[nb_id] < *u,
                None => true,
            };
            let can_dec_nb = match &lower[nb_id] {
                Some(l) => vals[nb_id] > *l,
                None => true,
            };
            let suitable = if is_below_lower {
                // Need to increase `basic_id`.
                (coeff.is_positive() && can_inc_nb) || (coeff.is_negative() && can_dec_nb)
            } else {
                // Need to decrease `basic_id`.
                (coeff.is_negative() && can_inc_nb) || (coeff.is_positive() && can_dec_nb)
            };
            if suitable {
                entering = Some((nb_id, coeff.clone()));
                break;
            }
        }

        let Some((nb_id, pivot_coeff)) = entering else {
            return LraResult::Unsat(format!(
                "simplex infeasibility certificate at basic variable {basic_id}"
            ));
        };

        let Some(target_val) = (if is_below_lower {
            lower[basic_id].clone()
        } else {
            upper[basic_id].clone()
        }) else {
            return LraResult::Unknown;
        };

        // theta = (target_val - vals[basic_id]) / pivot_coeff
        let theta = target_val.sub(&vals[basic_id]).div_rat(&pivot_coeff);

        // Update variable values before rewriting the tableau.
        vals[basic_id] = target_val;
        vals[nb_id] = vals[nb_id].add(&theta);
        for (&other_basic, other_row) in &tableau {
            if other_basic != basic_id
                && let Some(c) = other_row.get(&nb_id)
            {
                vals[other_basic] = vals[other_basic].add(&theta.mul_rat(c));
            }
        }

        // Pivot `(basic_id, nb_id)` in the tableau.
        let Some(mut leaving_row) = tableau.remove(&basic_id) else {
            return LraResult::Unknown;
        };
        leaving_row.remove(&nb_id);

        let inv_pivot = pivot_coeff.recip();
        let mut new_row = BTreeMap::new();
        new_row.insert(basic_id, inv_pivot.clone());
        for (k, c) in &leaving_row {
            let nc = -(&(c * &inv_pivot));
            if !nc.is_zero() {
                new_row.insert(*k, nc);
            }
        }

        // Substitute `nb_id` in all other rows.
        for other_row in tableau.values_mut() {
            if let Some(c_mj) = other_row.remove(&nb_id) {
                for (&k, c_new) in &new_row {
                    let delta_c = &c_mj * c_new;
                    let updated = match other_row.get(&k) {
                        Some(prev) => prev + &delta_c,
                        None => delta_c,
                    };
                    if updated.is_zero() {
                        other_row.remove(&k);
                    } else {
                        other_row.insert(k, updated);
                    }
                }
            }
        }

        tableau.insert(nb_id, new_row);
    }

    // 6. Compute a concrete positive rational `delta0` to eliminate infinitesimals.
    let mut delta0 = Rat::one();
    let two = Rat::from_int(2);
    for vid in 0..total_vars {
        let v = &vals[vid];
        if let Some(u) = &upper[vid]
            && v.real < u.real
            && v.delta.is_positive()
        {
            let cand = &(&u.real - &v.real) / &(&two * &v.delta);
            if cand < delta0 {
                delta0 = cand;
            }
        }
        if let Some(l) = &lower[vid]
            && v.real > l.real
            && v.delta.is_negative()
        {
            let cand = &(&v.real - &l.real) / &(&two * &(-&v.delta));
            if cand < delta0 {
                delta0 = cand;
            }
        }
    }

    let mut model = BTreeMap::new();
    for (idx, name) in orig_vars.iter().enumerate() {
        let concrete = &vals[idx].real + &(&vals[idx].delta * &delta0);
        model.insert(name.clone(), concrete);
    }

    // 7. Independently verify every input constraint before returning `Sat`.
    if constraints.iter().all(|c| c.is_satisfied(&model)) {
        LraResult::Sat(model)
    } else {
        LraResult::Unknown
    }
}
