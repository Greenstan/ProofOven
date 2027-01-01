//! Pure-Rust exact rational `QF_LRA` (General Simplex with Bland's rule and
//! infinitesimal delta-perturbation) and `QF_UFLIA` (Congruence Closure EUF
//! coupled with integer Branch-and-Bound via Nelson-Oppen equality sharing).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

use crate::SolverBudget;

// ============================================================================
// Exact Arbitrary-Precision Rational (`Rat`)
// ============================================================================

/// Exact arbitrary-precision rational number `num / den` with `den > 0`
/// and `gcd(|num|, den) == 1`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Rat {
    num: BigInt,
    den: BigInt,
}

impl Rat {
    /// Construct a normalized rational `num / den`.
    ///
    /// # Panics
    /// Panics if `den == 0`.
    pub fn new(mut num: BigInt, mut den: BigInt) -> Self {
        assert!(!den.is_zero(), "Rat denominator must not be zero");
        if num.is_zero() {
            return Self {
                num: BigInt::zero(),
                den: BigInt::one(),
            };
        }
        if den.is_negative() {
            num = -num;
            den = -den;
        }
        let g = num.gcd(&den);
        if !g.is_one() {
            num /= &g;
            den /= &g;
        }
        Self { num, den }
    }

    pub fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigInt::one(),
        }
    }

    pub fn one() -> Self {
        Self {
            num: BigInt::one(),
            den: BigInt::one(),
        }
    }

    pub fn from_int(v: i64) -> Self {
        Self {
            num: BigInt::from(v),
            den: BigInt::one(),
        }
    }

    pub fn from_bigint(v: BigInt) -> Self {
        Self {
            num: v,
            den: BigInt::one(),
        }
    }

    pub fn from_ratio(num: i64, den: i64) -> Self {
        Self::new(BigInt::from(num), BigInt::from(den))
    }

    pub fn numer(&self) -> &BigInt {
        &self.num
    }

    pub fn denom(&self) -> &BigInt {
        &self.den
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn is_positive(&self) -> bool {
        self.num.is_positive()
    }

    pub fn is_negative(&self) -> bool {
        self.num.is_negative()
    }

    pub fn is_integer(&self) -> bool {
        self.den.is_one()
    }

    pub fn to_bigint_if_int(&self) -> Option<BigInt> {
        if self.is_integer() {
            Some(self.num.clone())
        } else {
            None
        }
    }

    /// Mathematical floor: largest integer `<= self`.
    pub fn floor(&self) -> BigInt {
        self.num.div_floor(&self.den)
    }

    /// Mathematical ceiling: smallest integer `>= self`.
    pub fn ceil(&self) -> BigInt {
        (&self.num + &self.den - BigInt::one()).div_floor(&self.den)
    }

    pub fn abs(&self) -> Self {
        Self {
            num: self.num.abs(),
            den: self.den.clone(),
        }
    }

    /// Exact reciprocal `den / num`.
    ///
    /// # Panics
    /// Panics if `self == 0`.
    pub fn recip(&self) -> Self {
        assert!(!self.is_zero(), "Cannot take reciprocal of zero Rat");
        Self::new(self.den.clone(), self.num.clone())
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den.is_one() {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Rat {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl Neg for &Rat {
    type Output = Rat;
    fn neg(self) -> Rat {
        Rat {
            num: -&self.num,
            den: self.den.clone(),
        }
    }
}

impl Neg for Rat {
    type Output = Rat;
    fn neg(self) -> Rat {
        Rat {
            num: -self.num,
            den: self.den,
        }
    }
}

impl Add for &Rat {
    type Output = Rat;
    fn add(self, rhs: &Rat) -> Rat {
        if self.is_zero() {
            return rhs.clone();
        }
        if rhs.is_zero() {
            return self.clone();
        }
        Rat::new(
            &self.num * &rhs.den + &rhs.num * &self.den,
            &self.den * &rhs.den,
        )
    }
}

impl Add for Rat {
    type Output = Rat;
    fn add(self, rhs: Rat) -> Rat {
        &self + &rhs
    }
}

impl Sub for &Rat {
    type Output = Rat;
    fn sub(self, rhs: &Rat) -> Rat {
        if rhs.is_zero() {
            return self.clone();
        }
        if self.is_zero() {
            return -rhs;
        }
        Rat::new(
            &self.num * &rhs.den - &rhs.num * &self.den,
            &self.den * &rhs.den,
        )
    }
}

impl Sub for Rat {
    type Output = Rat;
    fn sub(self, rhs: Rat) -> Rat {
        &self - &rhs
    }
}

impl Mul for &Rat {
    type Output = Rat;
    fn mul(self, rhs: &Rat) -> Rat {
        if self.is_zero() || rhs.is_zero() {
            return Rat::zero();
        }
        Rat::new(&self.num * &rhs.num, &self.den * &rhs.den)
    }
}

impl Mul for Rat {
    type Output = Rat;
    fn mul(self, rhs: Rat) -> Rat {
        &self * &rhs
    }
}

impl Div for &Rat {
    type Output = Rat;
    fn div(self, rhs: &Rat) -> Rat {
        assert!(!rhs.is_zero(), "Division by zero Rat");
        if self.is_zero() {
            return Rat::zero();
        }
        Rat::new(&self.num * &rhs.den, &self.den * &rhs.num)
    }
}

impl Div for Rat {
    type Output = Rat;
    fn div(self, rhs: Rat) -> Rat {
        &self / &rhs
    }
}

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
// Linear Expressions & Constraints (`QF_LRA`)
// ============================================================================

/// A linear expression `sum_i (coeff_i * var_i) + constant`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinExpr {
    pub coeffs: BTreeMap<String, Rat>,
    pub constant: Rat,
}

impl LinExpr {
    pub fn zero() -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: Rat::zero(),
        }
    }

    pub fn constant(c: Rat) -> Self {
        Self {
            coeffs: BTreeMap::new(),
            constant: c,
        }
    }

    pub fn from_int(c: i64) -> Self {
        Self::constant(Rat::from_int(c))
    }

    pub fn var(name: impl Into<String>) -> Self {
        let mut coeffs = BTreeMap::new();
        coeffs.insert(name.into(), Rat::one());
        Self {
            coeffs,
            constant: Rat::zero(),
        }
    }

    pub fn term(name: impl Into<String>, coeff: Rat) -> Self {
        let mut coeffs = BTreeMap::new();
        if !coeff.is_zero() {
            coeffs.insert(name.into(), coeff);
        }
        Self {
            coeffs,
            constant: Rat::zero(),
        }
    }

    /// Remove zero-coefficient entries so canonical keys and arithmetic remain normalized.
    pub fn normalize(&mut self) {
        self.coeffs.retain(|_, c| !c.is_zero());
    }

    pub fn add(&self, other: &Self) -> Self {
        let mut coeffs: BTreeMap<String, Rat> = self
            .coeffs
            .iter()
            .filter(|(_, c)| !c.is_zero())
            .map(|(v, c)| (v.clone(), c.clone()))
            .collect();
        for (v, c) in &other.coeffs {
            if c.is_zero() {
                continue;
            }
            let new_c = match coeffs.get(v) {
                Some(prev) => prev + c,
                None => c.clone(),
            };
            if new_c.is_zero() {
                coeffs.remove(v);
            } else {
                coeffs.insert(v.clone(), new_c);
            }
        }
        Self {
            coeffs,
            constant: &self.constant + &other.constant,
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.scale(&Rat::from_int(-1)))
    }

    pub fn scale(&self, factor: &Rat) -> Self {
        if factor.is_zero() {
            return Self::zero();
        }
        let mut coeffs = BTreeMap::new();
        for (v, c) in &self.coeffs {
            let nc = c * factor;
            if !nc.is_zero() {
                coeffs.insert(v.clone(), nc);
            }
        }
        Self {
            coeffs,
            constant: &self.constant * factor,
        }
    }

    pub fn eval(&self, model: &BTreeMap<String, Rat>) -> Rat {
        let mut acc = self.constant.clone();
        for (v, c) in &self.coeffs {
            if let Some(val) = model.get(v) {
                acc = &acc + &(c * val);
            }
        }
        acc
    }

    pub fn vars(&self) -> BTreeSet<String> {
        self.coeffs.keys().cloned().collect()
    }
}

/// Comparison operator for linear arithmetic constraints.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArithOp {
    Le,
    Lt,
    Ge,
    Gt,
    Eq,
}

/// Linear arithmetic constraint `lhs <op> rhs`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArithConstraint {
    pub lhs: LinExpr,
    pub op: ArithOp,
    pub rhs: LinExpr,
}

impl ArithConstraint {
    pub fn new(lhs: LinExpr, op: ArithOp, rhs: LinExpr) -> Self {
        Self { lhs, op, rhs }
    }

    pub fn le(lhs: LinExpr, rhs: LinExpr) -> Self {
        Self::new(lhs, ArithOp::Le, rhs)
    }

    pub fn lt(lhs: LinExpr, rhs: LinExpr) -> Self {
        Self::new(lhs, ArithOp::Lt, rhs)
    }

    pub fn ge(lhs: LinExpr, rhs: LinExpr) -> Self {
        Self::new(lhs, ArithOp::Ge, rhs)
    }

    pub fn gt(lhs: LinExpr, rhs: LinExpr) -> Self {
        Self::new(lhs, ArithOp::Gt, rhs)
    }

    pub fn eq(lhs: LinExpr, rhs: LinExpr) -> Self {
        Self::new(lhs, ArithOp::Eq, rhs)
    }

    pub fn is_satisfied(&self, model: &BTreeMap<String, Rat>) -> bool {
        let l = self.lhs.eval(model);
        let r = self.rhs.eval(model);
        match self.op {
            ArithOp::Le => l <= r,
            ArithOp::Lt => l < r,
            ArithOp::Ge => l >= r,
            ArithOp::Gt => l > r,
            ArithOp::Eq => l == r,
        }
    }
}

/// Result of `solve_lra`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LraResult {
    Sat(BTreeMap<String, Rat>),
    Unsat(String),
    Unknown,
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

// ============================================================================
// Uninterpreted Functions (`EUF`) + Combined `QF_UFLIA`
// ============================================================================

/// A term in the theory of uninterpreted functions and arithmetic.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UfTerm {
    Var(String),
    Const(BigInt),
    App(String, Vec<UfTerm>),
}

impl UfTerm {
    pub fn var(name: impl Into<String>) -> Self {
        Self::Var(name.into())
    }

    pub fn constant(v: i64) -> Self {
        Self::Const(BigInt::from(v))
    }

    pub fn app(func: impl Into<String>, args: Vec<UfTerm>) -> Self {
        Self::App(func.into(), args)
    }
}

/// An equality or disequality constraint between `UfTerm`s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UfConstraint {
    Eq(UfTerm, UfTerm),
    Ne(UfTerm, UfTerm),
}

/// Concrete, independently verifiable model for `QF_UFLIA`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UfliaModel {
    /// Assignment for arithmetic and UF variables.
    pub arith: BTreeMap<String, Rat>,
    /// Concrete finite lookup table for uninterpreted function applications:
    /// `(func_name, evaluated_args) -> value`.
    pub uf_table: BTreeMap<(String, Vec<Rat>), Rat>,
}

impl UfliaModel {
    /// Evaluate a `UfTerm` under this model.
    pub fn eval_term(&self, term: &UfTerm) -> Option<Rat> {
        match term {
            UfTerm::Var(name) => self.arith.get(name).cloned(),
            UfTerm::Const(c) => Some(Rat::from_bigint(c.clone())),
            UfTerm::App(func, args) => {
                let mut eval_args = Vec::with_capacity(args.len());
                for a in args {
                    eval_args.push(self.eval_term(a)?);
                }
                self.uf_table.get(&(func.clone(), eval_args)).cloned()
            }
        }
    }

    /// Independently verify that this model satisfies all arithmetic constraints,
    /// integrality requirements, and EUF equalities/disequalities.
    pub fn verify(
        &self,
        arith: &[ArithConstraint],
        uf: &[UfConstraint],
        int_vars: &[String],
    ) -> bool {
        for c in arith {
            if !c.is_satisfied(&self.arith) {
                return false;
            }
        }
        for v in int_vars {
            if let Some(val) = self.arith.get(v)
                && !val.is_integer()
            {
                return false;
            }
        }
        for c in uf {
            match c {
                UfConstraint::Eq(a, b) => {
                    let Some(va) = self.eval_term(a) else {
                        return false;
                    };
                    let Some(vb) = self.eval_term(b) else {
                        return false;
                    };
                    if va != vb {
                        return false;
                    }
                }
                UfConstraint::Ne(a, b) => {
                    let Some(va) = self.eval_term(a) else {
                        return false;
                    };
                    let Some(vb) = self.eval_term(b) else {
                        return false;
                    };
                    if va == vb {
                        return false;
                    }
                }
            }
        }
        true
    }
}

/// Result of `solve_uflia`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UfliaResult {
    Sat(UfliaModel),
    Unsat(String),
    Unknown,
}

// ============================================================================
// Congruence Closure (Union-Find + Congruence Propagation)
// ============================================================================

#[derive(Debug, Clone)]
enum InternedNode {
    Var(String),
    Const(BigInt),
    App(String, Vec<usize>),
}

#[derive(Debug, Clone)]
struct CongruenceClosure {
    term_to_id: BTreeMap<UfTerm, usize>,
    nodes: Vec<InternedNode>,
    parent: Vec<usize>,
    diseqs: Vec<(usize, usize)>,
}

impl CongruenceClosure {
    fn new() -> Self {
        Self {
            term_to_id: BTreeMap::new(),
            nodes: Vec::new(),
            parent: Vec::new(),
            diseqs: Vec::new(),
        }
    }

    fn intern(&mut self, term: &UfTerm) -> usize {
        if let Some(&id) = self.term_to_id.get(term) {
            return id;
        }
        let node = match term {
            UfTerm::Var(name) => InternedNode::Var(name.clone()),
            UfTerm::Const(c) => InternedNode::Const(c.clone()),
            UfTerm::App(func, args) => {
                let arg_ids = args.iter().map(|a| self.intern(a)).collect();
                InternedNode::App(func.clone(), arg_ids)
            }
        };
        let id = self.nodes.len();
        self.nodes.push(node);
        self.parent.push(id);
        self.term_to_id.insert(term.clone(), id);
        id
    }

    fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            let p = self.parent[x];
            self.parent[x] = self.parent[p];
            x = p;
        }
        x
    }

    fn union(&mut self, a: usize, b: usize) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return false;
        }
        if ra < rb {
            self.parent[rb] = ra;
        } else {
            self.parent[ra] = rb;
        }
        true
    }

    fn add_eq(&mut self, a: usize, b: usize) {
        self.union(a, b);
    }

    fn add_ne(&mut self, a: usize, b: usize) {
        self.diseqs.push((a, b));
    }

    /// Propagate congruence `a == b => f(a) == f(b)` to fixed point and check
    /// for disequality or distinct-constant conflicts.
    fn propagate_and_check(&mut self) -> Result<(), String> {
        loop {
            let mut merged = false;
            let mut sig_table: BTreeMap<(String, Vec<usize>), usize> = BTreeMap::new();
            let n = self.nodes.len();
            for id in 0..n {
                if let InternedNode::App(func, args) = self.nodes[id].clone() {
                    let rep_args: Vec<usize> = args.into_iter().map(|a| self.find(a)).collect();
                    let key = (func, rep_args);
                    if let Some(&prev_id) = sig_table.get(&key) {
                        if self.union(id, prev_id) {
                            merged = true;
                        }
                    } else {
                        sig_table.insert(key, id);
                    }
                }
            }
            if !merged {
                break;
            }
        }

        // Check distinct constants in the same equivalence class.
        let mut class_const: BTreeMap<usize, BigInt> = BTreeMap::new();
        for id in 0..self.nodes.len() {
            if let InternedNode::Const(c) = self.nodes[id].clone() {
                let r = self.find(id);
                if let Some(prev) = class_const.get(&r) {
                    if prev != &c {
                        return Err(format!(
                            "EUF conflict: distinct constants {prev} and {c} equated"
                        ));
                    }
                } else {
                    class_const.insert(r, c);
                }
            }
        }

        // Check all disequalities.
        let diseqs = self.diseqs.clone();
        for (a, b) in diseqs {
            if self.find(a) == self.find(b) {
                return Err(format!(
                    "EUF congruence conflict: terms {a} and {b} are both equal and disequal"
                ));
            }
        }

        Ok(())
    }

    fn build_model(
        &mut self,
        arith_model: &BTreeMap<String, Rat>,
        int_var_set: &BTreeSet<String>,
    ) -> UfliaModel {
        let mut full_arith = arith_model.clone();
        let mut class_val: BTreeMap<usize, Rat> = BTreeMap::new();
        let mut used_vals: BTreeSet<Rat> = arith_model.values().cloned().collect();

        // First bind classes containing constants or already-assigned arithmetic variables.
        for id in 0..self.nodes.len() {
            let r = self.find(id);
            match self.nodes[id].clone() {
                InternedNode::Const(c) => {
                    let v = Rat::from_bigint(c);
                    used_vals.insert(v.clone());
                    class_val.insert(r, v);
                }
                InternedNode::Var(name) => {
                    if let Some(v) = full_arith.get(&name) {
                        used_vals.insert(v.clone());
                        class_val.insert(r, v.clone());
                    }
                }
                InternedNode::App(_, _) => {}
            }
        }

        // Assign fresh distinct integer values to any remaining equivalence classes.
        let mut next_fresh: i64 = 0;
        for id in 0..self.nodes.len() {
            let r = self.find(id);
            if !class_val.contains_key(&r) {
                while used_vals.contains(&Rat::from_int(next_fresh)) {
                    next_fresh += 1;
                }
                let fresh = Rat::from_int(next_fresh);
                used_vals.insert(fresh.clone());
                class_val.insert(r, fresh);
            }
        }

        // Fill in any UF-only variables into `full_arith` (and ensure int_vars are integer).
        for id in 0..self.nodes.len() {
            if let InternedNode::Var(name) = self.nodes[id].clone() {
                let r = self.find(id);
                let v = class_val[&r].clone();
                full_arith.entry(name).or_insert(v);
            }
        }
        for v in int_var_set {
            full_arith.entry(v.clone()).or_insert_with(Rat::zero);
        }

        // Build concrete `uf_table`.
        let mut uf_table = BTreeMap::new();
        for id in 0..self.nodes.len() {
            if let InternedNode::App(func, args) = self.nodes[id].clone() {
                let arg_vals: Vec<Rat> = args
                    .into_iter()
                    .map(|a| {
                        let ra = self.find(a);
                        class_val[&ra].clone()
                    })
                    .collect();
                let res_val = class_val[&self.find(id)].clone();
                uf_table.insert((func, arg_vals), res_val);
            }
        }

        UfliaModel {
            arith: full_arith,
            uf_table,
        }
    }
}

/// Convert a shared `UfTerm` (`Var` or `Const`) into a `LinExpr`.
fn shared_term_to_linexpr(node: &InternedNode) -> Option<LinExpr> {
    match node {
        InternedNode::Var(name) => Some(LinExpr::var(name.clone())),
        InternedNode::Const(c) => Some(LinExpr::constant(Rat::from_bigint(c.clone()))),
        InternedNode::App(_, _) => None,
    }
}

fn shared_term_is_int(node: &InternedNode, int_var_set: &BTreeSet<String>) -> bool {
    match node {
        InternedNode::Var(name) => int_var_set.contains(name),
        InternedNode::Const(_) => true,
        InternedNode::App(_, _) => false,
    }
}

/// Solve a combined `QF_UFLIA` problem (Linear Integer/Real Arithmetic +
/// Uninterpreted Functions with equality/disequality) via Congruence Closure
/// coupled with integer Branch-and-Bound and Nelson-Oppen equality sharing.
///
/// Every returned `Sat(model)` is independently verified against all arithmetic
/// constraints, integrality constraints, and EUF equalities/disequalities.
pub fn solve_uflia(
    arith: &[ArithConstraint],
    uf: &[UfConstraint],
    int_vars: &[String],
    budget: SolverBudget,
) -> UfliaResult {
    let int_var_set: BTreeSet<String> = int_vars.iter().cloned().collect();

    // 1. Build base Congruence Closure from `uf`.
    let mut base_cc = CongruenceClosure::new();
    for c in uf {
        match c {
            UfConstraint::Eq(a, b) => {
                let ia = base_cc.intern(a);
                let ib = base_cc.intern(b);
                base_cc.add_eq(ia, ib);
            }
            UfConstraint::Ne(a, b) => {
                let ia = base_cc.intern(a);
                let ib = base_cc.intern(b);
                base_cc.add_ne(ia, ib);
            }
        }
    }

    if let Err(msg) = base_cc.propagate_and_check() {
        return UfliaResult::Unsat(msg);
    }

    // 2. Collect shared arithmetic terms (Var/Const in `base_cc`) and propagate
    //    EUF-entailed equalities into the arithmetic constraint set.
    let mut base_arith = arith.to_vec();
    let mut class_shared: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut shared_ids: Vec<usize> = Vec::new();
    for id in 0..base_cc.nodes.len() {
        if shared_term_to_linexpr(&base_cc.nodes[id]).is_some() {
            shared_ids.push(id);
            let r = base_cc.find(id);
            class_shared.entry(r).or_default().push(id);
        }
    }
    for members in class_shared.values() {
        if members.len() >= 2 {
            let Some(first_expr) = shared_term_to_linexpr(&base_cc.nodes[members[0]]) else {
                return UfliaResult::Unknown;
            };
            for &m in &members[1..] {
                let Some(m_expr) = shared_term_to_linexpr(&base_cc.nodes[m]) else {
                    return UfliaResult::Unknown;
                };
                base_arith.push(ArithConstraint::eq(first_expr.clone(), m_expr));
            }
        }
    }

    // 3. Branch-and-Bound + Nelson-Oppen splitting DFS.
    let mut stack: Vec<Vec<ArithConstraint>> = vec![base_arith];
    let mut nodes_visited = 0usize;
    let mut hit_budget = false;

    while let Some(node_arith) = stack.pop() {
        if nodes_visited >= budget.max_nodes {
            hit_budget = true;
            break;
        }
        nodes_visited += 1;

        let lra_model = match solve_lra(&node_arith, budget) {
            LraResult::Sat(m) => m,
            LraResult::Unsat(_) => continue,
            LraResult::Unknown => {
                hit_budget = true;
                continue;
            }
        };

        // 3a. Check integrality of all `int_vars`.
        let mut frac_var: Option<(String, Rat)> = None;
        for v in &int_var_set {
            if let Some(val) = lra_model.get(v)
                && !val.is_integer()
            {
                frac_var = Some((v.clone(), val.clone()));
                break;
            }
        }

        if let Some((v, val)) = frac_var {
            let fl = val.floor();
            let cl = val.ceil();

            let mut right = node_arith.clone();
            right.push(ArithConstraint::ge(
                LinExpr::var(v.clone()),
                LinExpr::constant(Rat::from_bigint(cl)),
            ));
            stack.push(right);

            let mut left = node_arith;
            left.push(ArithConstraint::le(
                LinExpr::var(v),
                LinExpr::constant(Rat::from_bigint(fl)),
            ));
            stack.push(left);
            continue;
        }

        // 3b. Check EUF consistency under the arithmetic model's equality partition.
        let mut val_groups: BTreeMap<Rat, Vec<usize>> = BTreeMap::new();
        for &sid in &shared_ids {
            let val = match &base_cc.nodes[sid] {
                InternedNode::Var(name) => lra_model.get(name).cloned(),
                InternedNode::Const(c) => Some(Rat::from_bigint(c.clone())),
                InternedNode::App(_, _) => None,
            };
            if let Some(v) = val {
                val_groups.entry(v).or_default().push(sid);
            }
        }

        let mut cc = base_cc.clone();
        let mut model_merges: Vec<(usize, usize)> = Vec::new();
        for group in val_groups.values() {
            if group.len() >= 2 {
                let head = group[0];
                for &other in &group[1..] {
                    if cc.find(head) != cc.find(other) {
                        cc.add_eq(head, other);
                        model_merges.push((head, other));
                    }
                }
            }
        }

        // Complete Nelson-Oppen arrangement: assert disequalities between
        // representatives of distinct LRA value groups so EUF congruence merges
        // between distinct arithmetic values are caught instead of failing verify().
        let group_reps: Vec<usize> = val_groups
            .values()
            .filter_map(|g| g.first().copied())
            .collect();
        let mut arrangement_diseqs: Vec<(usize, usize)> = Vec::new();
        for i in 0..group_reps.len() {
            for j in (i + 1)..group_reps.len() {
                let pair = (group_reps[i], group_reps[j]);
                cc.add_ne(pair.0, pair.1);
                arrangement_diseqs.push(pair);
            }
        }

        match cc.propagate_and_check() {
            Ok(()) => {
                let model = cc.build_model(&lra_model, &int_var_set);
                if model.verify(arith, uf, int_vars) {
                    return UfliaResult::Sat(model);
                }
                hit_budget = true;
            }
            Err(_) => {
                // Sound Nelson-Oppen conflict lemma: extract a minimal conflicting
                // subset of (eq_lits ++ ne_lits) and branch over ALL its negated disjuncts.
                #[derive(Clone, Copy)]
                enum ArrLit {
                    Eq(usize, usize),
                    Ne(usize, usize),
                }

                let is_unsat = |lits: &[ArrLit]| -> bool {
                    let mut p = base_cc.clone();
                    for &lit in lits {
                        match lit {
                            ArrLit::Eq(a, b) => p.add_eq(a, b),
                            ArrLit::Ne(a, b) => p.add_ne(a, b),
                        }
                    }
                    p.propagate_and_check().is_err()
                };

                // Test pure equality merges against `base_cc` first so pure-EUF conflicts
                // avoid pulling in unnecessary arrangement disequalities.
                let eq_only: Vec<ArrLit> = model_merges
                    .iter()
                    .map(|&(a, b)| ArrLit::Eq(a, b))
                    .collect();
                let mut candidates: Vec<ArrLit> = if is_unsat(&eq_only) {
                    eq_only
                } else {
                    let mut all = eq_only;
                    for &(a, b) in &arrangement_diseqs {
                        all.push(ArrLit::Ne(a, b));
                    }
                    all
                };

                // First truncate to a short failing prefix, then deletion-minimize to a
                // minimal unsatisfiable core.
                let mut probe = base_cc.clone();
                let mut prefix_len = candidates.len();
                for (idx, &lit) in candidates.iter().enumerate() {
                    match lit {
                        ArrLit::Eq(a, b) => probe.add_eq(a, b),
                        ArrLit::Ne(a, b) => probe.add_ne(a, b),
                    }
                    if probe.propagate_and_check().is_err() {
                        prefix_len = idx + 1;
                        break;
                    }
                }
                candidates.truncate(prefix_len);

                let mut i = 0usize;
                while i < candidates.len() {
                    let mut without = Vec::with_capacity(candidates.len() - 1);
                    without.extend_from_slice(&candidates[..i]);
                    without.extend_from_slice(&candidates[i + 1..]);
                    if is_unsat(&without) {
                        candidates = without;
                    } else {
                        i += 1;
                    }
                }

                if candidates.is_empty() {
                    // Should not occur since base_cc passed propagate_and_check(); fail closed.
                    hit_budget = true;
                    continue;
                }

                // Sound disjunction: !L_0 || (L_0 && !L_1) || ... (for Eq L_j, keep a_j == b_j
                // in subsequent branches to avoid redundant overlap; for Ne L_j, keeping the
                // rest without a_j != b_j remains a sound covering superset).
                let mut prefix_eqs: Vec<ArithConstraint> = Vec::new();
                for lit in candidates {
                    match lit {
                        ArrLit::Eq(a, b) => {
                            let (Some(ea), Some(eb)) = (
                                shared_term_to_linexpr(&base_cc.nodes[a]),
                                shared_term_to_linexpr(&base_cc.nodes[b]),
                            ) else {
                                hit_budget = true;
                                break;
                            };
                            let both_int = shared_term_is_int(&base_cc.nodes[a], &int_var_set)
                                && shared_term_is_int(&base_cc.nodes[b], &int_var_set);

                            let (lt_c, gt_c) = if both_int {
                                (
                                    ArithConstraint::le(ea.clone(), eb.sub(&LinExpr::from_int(1))),
                                    ArithConstraint::ge(
                                        ea.clone(),
                                        eb.add(&LinExpr::from_int(1)),
                                    ),
                                )
                            } else {
                                (
                                    ArithConstraint::lt(ea.clone(), eb.clone()),
                                    ArithConstraint::gt(ea.clone(), eb.clone()),
                                )
                            };

                            let mut right = node_arith.clone();
                            right.extend(prefix_eqs.iter().cloned());
                            right.push(gt_c);
                            stack.push(right);

                            let mut left = node_arith.clone();
                            left.extend(prefix_eqs.iter().cloned());
                            left.push(lt_c);
                            stack.push(left);

                            prefix_eqs.push(ArithConstraint::eq(ea, eb));
                        }
                        ArrLit::Ne(a, b) => {
                            let (Some(ea), Some(eb)) = (
                                shared_term_to_linexpr(&base_cc.nodes[a]),
                                shared_term_to_linexpr(&base_cc.nodes[b]),
                            ) else {
                                hit_budget = true;
                                break;
                            };

                            let mut eq_branch = node_arith.clone();
                            eq_branch.extend(prefix_eqs.iter().cloned());
                            eq_branch.push(ArithConstraint::eq(ea, eb));
                            stack.push(eq_branch);
                        }
                    }
                }
            }
        }
    }

    if hit_budget {
        UfliaResult::Unknown
    } else {
        UfliaResult::Unsat("QF_UFLIA branch-and-bound + congruence closure proved UNSAT".into())
    }
}
