use serde::{Deserialize, Serialize};

// ============================================================================
// MILP Modeling & Solving (Bundled HiGHS + Pure-Rust Branch-and-Bound Fallback)
// ============================================================================

/// Optimization sense for a linear/mixed-integer program.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MilpSense {
    Minimize,
    Maximize,
}

/// Domain kind for a MILP decision variable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MilpVarKind {
    Binary,
    Integer,
    Continuous,
}

/// Comparison operator for a linear constraint.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MilpCmp {
    Le,
    Ge,
    Eq,
}

/// Variable declaration inside a [`MilpModel`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MilpVar {
    pub name: String,
    pub kind: MilpVarKind,
    pub lower: f64,
    pub upper: f64,
    pub obj_coeff: f64,
}

/// Linear constraint `sum(coeff_i * x_i) {<=, >=, ==} rhs`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MilpConstraint {
    pub name: String,
    pub terms: Vec<(usize, f64)>,
    pub cmp: MilpCmp,
    pub rhs: f64,
}

impl MilpConstraint {
    pub fn le(name: impl Into<String>, terms: Vec<(usize, f64)>, rhs: f64) -> Self {
        Self {
            name: name.into(),
            terms,
            cmp: MilpCmp::Le,
            rhs,
        }
    }

    pub fn ge(name: impl Into<String>, terms: Vec<(usize, f64)>, rhs: f64) -> Self {
        Self {
            name: name.into(),
            terms,
            cmp: MilpCmp::Ge,
            rhs,
        }
    }

    pub fn eq(name: impl Into<String>, terms: Vec<(usize, f64)>, rhs: f64) -> Self {
        Self {
            name: name.into(),
            terms,
            cmp: MilpCmp::Eq,
            rhs,
        }
    }
}

/// Mixed-Integer Linear Program specification.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MilpModel {
    pub sense: MilpSense,
    pub vars: Vec<MilpVar>,
    pub constraints: Vec<MilpConstraint>,
}

impl MilpModel {
    pub fn new(sense: MilpSense) -> Self {
        Self {
            sense,
            vars: Vec::new(),
            constraints: Vec::new(),
        }
    }

    pub fn add_binary_var(&mut self, name: impl Into<String>, obj_coeff: f64) -> usize {
        let idx = self.vars.len();
        self.vars.push(MilpVar {
            name: name.into(),
            kind: MilpVarKind::Binary,
            lower: 0.0,
            upper: 1.0,
            obj_coeff,
        });
        idx
    }

    pub fn add_integer_var(
        &mut self,
        name: impl Into<String>,
        lower: f64,
        upper: f64,
        obj_coeff: f64,
    ) -> usize {
        let idx = self.vars.len();
        self.vars.push(MilpVar {
            name: name.into(),
            kind: MilpVarKind::Integer,
            lower,
            upper,
            obj_coeff,
        });
        idx
    }

    pub fn add_continuous_var(
        &mut self,
        name: impl Into<String>,
        lower: f64,
        upper: f64,
        obj_coeff: f64,
    ) -> usize {
        let idx = self.vars.len();
        self.vars.push(MilpVar {
            name: name.into(),
            kind: MilpVarKind::Continuous,
            lower,
            upper,
            obj_coeff,
        });
        idx
    }

    pub fn add_constraint(&mut self, constraint: MilpConstraint) {
        self.constraints.push(constraint);
    }

    pub fn add_le(&mut self, terms: Vec<(usize, f64)>, rhs: f64) {
        let idx = self.constraints.len();
        self.constraints
            .push(MilpConstraint::le(format!("c{idx}"), terms, rhs));
    }

    pub fn add_ge(&mut self, terms: Vec<(usize, f64)>, rhs: f64) {
        let idx = self.constraints.len();
        self.constraints
            .push(MilpConstraint::ge(format!("c{idx}"), terms, rhs));
    }

    pub fn add_eq(&mut self, terms: Vec<(usize, f64)>, rhs: f64) {
        let idx = self.constraints.len();
        self.constraints
            .push(MilpConstraint::eq(format!("c{idx}"), terms, rhs));
    }
}

/// Terminal solver status for a MILP query.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MilpStatus {
    Optimal,
    Infeasible,
    Unbounded,
    Unknown,
}

/// Solution returned by [`solve_milp`] or [`solve_milp_fallback`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MilpSolution {
    pub status: MilpStatus,
    pub objective_value: f64,
    pub values: Vec<f64>,
    pub backend: String,
}

impl MilpSolution {
    pub fn value(&self, var_idx: usize) -> f64 {
        self.values.get(var_idx).copied().unwrap_or(0.0)
    }

    pub fn rounded_int(&self, var_idx: usize) -> i64 {
        self.value(var_idx).round() as i64
    }
}
