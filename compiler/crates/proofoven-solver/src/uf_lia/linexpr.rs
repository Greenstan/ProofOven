use std::collections::{BTreeMap, BTreeSet};

use super::rat::Rat;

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
