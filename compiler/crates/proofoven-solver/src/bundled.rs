//! Optional bundled industrial SAT (`CaDiCaL`) and MILP (`HiGHS`) backends,
//! plus a pure-Rust branch-and-bound MILP fallback so `--no-default-features`
//! (including `proofoven-wasm`) compiles with zero C/C++ dependencies.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

#[cfg(feature = "bundled-cadical")]
use crate::lrat::{LratProof, LratStep, verify_lrat};
use crate::sat::{CnfFormula, SatResult, solve_sat};

/// Summary of the active SAT/MILP solver backends compiled into `proofoven-solver`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SolverBackendInfo {
    /// True if bundled `CaDiCaL` (MIT) was compiled in via feature `bundled-cadical`.
    pub has_cadical: bool,
    /// True if bundled `HiGHS` (MIT) was compiled in via feature `bundled-highs`.
    pub has_highs: bool,
    /// Human-readable active SAT backend name.
    pub sat_backend: String,
    /// Human-readable active MILP backend name.
    pub milp_backend: String,
    /// Independent proof checker always compiled in.
    pub lrat_verifier: String,
}

/// Returns `true` when the optional bundled `CaDiCaL` SAT solver is compiled in.
pub const fn has_bundled_cadical() -> bool {
    cfg!(feature = "bundled-cadical")
}

/// Returns `true` when the optional bundled `HiGHS` MILP solver is compiled in.
pub const fn has_bundled_highs() -> bool {
    cfg!(feature = "bundled-highs")
}

/// Describe the SAT and MILP solver backends currently available in this build.
pub fn solver_backend_summary() -> SolverBackendInfo {
    #[cfg(feature = "bundled-cadical")]
    let sat_backend = {
        use rustsat::solvers::Solve;
        let slv = rustsat_cadical::CaDiCaL::default();
        format!("CaDiCaL ({})", slv.signature())
    };
    #[cfg(not(feature = "bundled-cadical"))]
    let sat_backend = "proofoven-solver pure-Rust CDCL".to_string();

    #[cfg(feature = "bundled-highs")]
    let milp_backend = "HiGHS (bundled MILP/LP)".to_string();
    #[cfg(not(feature = "bundled-highs"))]
    let milp_backend = "proofoven-solver pure-Rust branch-and-bound MILP".to_string();

    SolverBackendInfo {
        has_cadical: has_bundled_cadical(),
        has_highs: has_bundled_highs(),
        sat_backend,
        milp_backend,
        lrat_verifier: "proofoven-solver independent RUP LRAT verifier".to_string(),
    }
}

// ============================================================================
// Bundled CaDiCaL SAT Solver (with LRAT proof tracing + independent RUP check)
// ============================================================================

#[cfg(feature = "bundled-cadical")]
struct CadicalLratTracer {
    orig_count: usize,
    next_orig_id: usize,
    next_derived_id: usize,
    id_map: std::collections::HashMap<i64, usize>,
    steps: Vec<LratStep>,
    derived_empty: bool,
    incompatible_step: bool,
}

#[cfg(feature = "bundled-cadical")]
impl CadicalLratTracer {
    fn new(orig_count: usize) -> Self {
        Self {
            orig_count,
            next_orig_id: 1,
            next_derived_id: orig_count + 1,
            id_map: std::collections::HashMap::with_capacity(orig_count * 2 + 16),
            steps: Vec::new(),
            derived_empty: false,
            incompatible_step: false,
        }
    }
}

#[cfg(feature = "bundled-cadical")]
impl rustsat_cadical::TraceProof for CadicalLratTracer {
    fn add_original_clause(
        &mut self,
        id: rustsat_cadical::ClauseId,
        _redundant: bool,
        _clause: &rustsat_cadical::CaDiCaLClause,
        restored: bool,
    ) {
        if !restored && self.next_orig_id <= self.orig_count {
            self.id_map.insert(id.0, self.next_orig_id);
            self.next_orig_id += 1;
        }
    }

    fn add_derived_clause(
        &mut self,
        id: rustsat_cadical::ClauseId,
        _redundant: bool,
        clause: &rustsat_cadical::CaDiCaLClause,
        antecedents: &[rustsat_cadical::ClauseId],
    ) {
        if self.derived_empty || self.incompatible_step {
            return;
        }
        let mut hints = Vec::with_capacity(antecedents.len());
        for &ant in antecedents {
            if ant.0 <= 0 {
                // RAT step (negative antecedent): not pure RUP.
                self.incompatible_step = true;
                return;
            }
            match self.id_map.get(&ant.0) {
                Some(&mapped) => hints.push(mapped),
                None => {
                    self.incompatible_step = true;
                    return;
                }
            }
        }
        let lrat_id = self.next_derived_id;
        self.next_derived_id += 1;
        self.id_map.insert(id.0, lrat_id);

        let lits: Vec<i32> = clause.iter().map(|l| l.to_ipasir()).collect();
        if lits.is_empty() {
            self.derived_empty = true;
        }
        self.steps.push(LratStep {
            id: lrat_id,
            clause: lits,
            hints,
        });
    }
}

#[cfg(feature = "bundled-cadical")]
fn run_cadical_once(
    formula: &CnfFormula,
    disable_inprocessing: bool,
) -> Result<(rustsat::solvers::SolverResult, Option<Vec<bool>>, Option<LratProof>), String> {
    use rustsat::solvers::{Solve, SolverResult};
    use rustsat::types::{Clause, Lit as RsLit, TernaryVal, Var as RsVar};

    let mut solver = rustsat_cadical::CaDiCaL::default();
    if disable_inprocessing {
        for opt in [
            "inprocessing",
            "elim",
            "probe",
            "vivify",
            "condition",
            "subsume",
            "decompose",
            "ternary",
            "factor",
            "congruence",
        ] {
            let _ = solver.set_option(opt, 0);
        }
    }

    let tracer_handle =
        solver.connect_proof_tracer(CadicalLratTracer::new(formula.clauses.len()), true);

    if formula.num_vars > 0 {
        let max_var = RsVar::new((formula.num_vars - 1) as u32);
        solver
            .reserve(max_var)
            .map_err(|e| format!("CaDiCaL reserve error: {e}"))?;
    }

    for clause in &formula.clauses {
        let mut rs_clause = Clause::with_capacity(clause.len());
        for &lit in clause {
            if lit == 0 {
                let _ = solver.disconnect_proof_tracer(tracer_handle);
                return Err("CNF clause contains invalid literal 0".to_string());
            }
            let rlit = RsLit::from_ipasir(lit)
                .map_err(|e| format!("invalid DIMACS literal {lit}: {e}"))?;
            rs_clause.add(rlit);
        }
        solver
            .add_clause(rs_clause)
            .map_err(|e| format!("CaDiCaL add_clause error: {e}"))?;
    }

    let status = solver
        .solve()
        .map_err(|e| format!("CaDiCaL solve error: {e}"))?;

    match status {
        SolverResult::Sat => {
            let mut model = Vec::with_capacity(formula.num_vars);
            for v in 0..formula.num_vars {
                let lit = RsLit::positive(v as u32);
                let val = solver
                    .lit_val(lit)
                    .map_err(|e| format!("CaDiCaL lit_val error: {e}"))?;
                model.push(matches!(val, TernaryVal::True));
            }
            let _ = solver.disconnect_proof_tracer(tracer_handle);
            Ok((SolverResult::Sat, Some(model), None))
        }
        SolverResult::Unsat => {
            let tracer = solver
                .disconnect_proof_tracer(tracer_handle)
                .map_err(|e| format!("CaDiCaL disconnect_proof_tracer error: {e}"))?;
            let proof = if !tracer.incompatible_step && tracer.derived_empty {
                let candidate = LratProof {
                    steps: tracer.steps,
                };
                if verify_lrat(formula, &candidate).is_ok() {
                    Some(candidate)
                } else {
                    None
                }
            } else {
                None
            };
            Ok((SolverResult::Unsat, None, proof))
        }
        SolverResult::Interrupted => {
            let _ = solver.disconnect_proof_tracer(tracer_handle);
            Ok((SolverResult::Interrupted, None, None))
        }
    }
}

/// Solve a CNF instance using bundled `CaDiCaL`.
///
/// - On `SAT`, extracts a concrete Boolean assignment and independently checks
///   every clause via [`CnfFormula::eval`].
/// - On `UNSAT`, traces CaDiCaL's built-in LRAT antecedents and independently
///   verifies the proof with [`verify_lrat`]. If CaDiCaL used a non-RUP
///   inprocessing step (e.g. RAT/BVA), retries CaDiCaL with inprocessing disabled
///   (pure RUP CDCL) and finally falls back to the pure-Rust LRAT emitter so
///   every returned `SatResult::Unsat(proof)` is 100% RUP-verified.
#[cfg(feature = "bundled-cadical")]
pub fn solve_cnf_cadical(num_vars: u32, clauses: &[Vec<i32>]) -> SatResult {
    use rustsat::solvers::SolverResult;

    let mut actual_num_vars = num_vars as usize;
    for clause in clauses {
        for &lit in clause {
            if lit == 0 {
                return SatResult::Unknown;
            }
            actual_num_vars = actual_num_vars.max(lit.unsigned_abs() as usize);
        }
    }

    let formula = CnfFormula {
        num_vars: actual_num_vars,
        clauses: clauses.to_vec(),
    };

    if clauses.is_empty() {
        return SatResult::Sat(vec![false; actual_num_vars]);
    }
    if clauses.iter().any(|c| c.is_empty()) {
        return solve_sat(&formula);
    }

    match run_cadical_once(&formula, false) {
        Ok((SolverResult::Sat, Some(model), _)) => {
            if formula.eval(&model) {
                SatResult::Sat(model)
            } else {
                SatResult::Unknown
            }
        }
        Ok((SolverResult::Unsat, _, Some(proof))) => SatResult::Unsat(proof),
        Ok((SolverResult::Unsat, _, None)) => {
            // Retry CaDiCaL in pure RUP CDCL mode (no RAT inprocessing).
            if let Ok((SolverResult::Unsat, _, Some(proof))) = run_cadical_once(&formula, true) {
                return SatResult::Unsat(proof);
            }
            // Fall back to pure-Rust CDCL LRAT emitter for a guaranteed RUP proof.
            solve_sat(&formula)
        }
        _ => SatResult::Unknown,
    }
}

/// Dispatch CNF solving to bundled `CaDiCaL` when compiled with `bundled-cadical`,
/// or to the clean-room pure-Rust CDCL solver otherwise.
pub fn solve_cnf_best(formula: &CnfFormula) -> SatResult {
    #[cfg(feature = "bundled-cadical")]
    {
        solve_cnf_cadical(formula.num_vars as u32, &formula.clauses)
    }
    #[cfg(not(feature = "bundled-cadical"))]
    {
        solve_sat(formula)
    }
}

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

    /// Merge duplicate variable references inside a constraint's linear expression.
    fn normalized_terms(&self, terms: &[(usize, f64)]) -> Result<Vec<(usize, f64)>, String> {
        let mut merged: BTreeMap<usize, f64> = BTreeMap::new();
        for &(var_idx, coeff) in terms {
            if var_idx >= self.vars.len() {
                return Err(format!(
                    "variable index {var_idx} out of bounds (num_vars = {})",
                    self.vars.len()
                ));
            }
            if !coeff.is_finite() {
                return Err(format!("non-finite coefficient for variable {var_idx}"));
            }
            *merged.entry(var_idx).or_insert(0.0) += coeff;
        }
        Ok(merged
            .into_iter()
            .filter(|&(_, c)| c.abs() > 1e-15)
            .collect())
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

/// Solve a [`MilpModel`] using bundled `HiGHS` (`#[cfg(feature = "bundled-highs")]`).
#[cfg(feature = "bundled-highs")]
pub fn solve_milp_highs(model: &MilpModel) -> Result<MilpSolution, String> {
    use highs::{HighsModelStatus, RowProblem, Sense};

    let mut pb = RowProblem::new();
    let mut cols = Vec::with_capacity(model.vars.len());
    for var in &model.vars {
        if !var.obj_coeff.is_finite() {
            return Err(format!("non-finite objective coefficient on `{}`", var.name));
        }
        let col = match var.kind {
            MilpVarKind::Binary => {
                let lo = var.lower.max(0.0);
                let hi = var.upper.min(1.0);
                if lo > hi + 1e-9 {
                    return Ok(MilpSolution {
                        status: MilpStatus::Infeasible,
                        objective_value: f64::NAN,
                        values: Vec::new(),
                        backend: "HiGHS".to_string(),
                    });
                }
                pb.add_integer_column(var.obj_coeff, lo..=hi)
            }
            MilpVarKind::Integer => {
                if var.lower > var.upper + 1e-9 {
                    return Ok(MilpSolution {
                        status: MilpStatus::Infeasible,
                        objective_value: f64::NAN,
                        values: Vec::new(),
                        backend: "HiGHS".to_string(),
                    });
                }
                pb.add_integer_column(var.obj_coeff, var.lower..=var.upper)
            }
            MilpVarKind::Continuous => {
                if var.lower > var.upper + 1e-9 {
                    return Ok(MilpSolution {
                        status: MilpStatus::Infeasible,
                        objective_value: f64::NAN,
                        values: Vec::new(),
                        backend: "HiGHS".to_string(),
                    });
                }
                pb.add_column(var.obj_coeff, var.lower..=var.upper)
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
    let solved = highs_model.solve();

    match solved.status() {
        HighsModelStatus::Optimal => {
            let values = solved.get_solution().columns().to_vec();
            let objective_value = solved.objective_value();
            Ok(MilpSolution {
                status: MilpStatus::Optimal,
                objective_value,
                values,
                backend: "HiGHS".to_string(),
            })
        }
        HighsModelStatus::Infeasible => Ok(MilpSolution {
            status: MilpStatus::Infeasible,
            objective_value: f64::NAN,
            values: Vec::new(),
            backend: "HiGHS".to_string(),
        }),
        HighsModelStatus::Unbounded | HighsModelStatus::UnboundedOrInfeasible => Ok(MilpSolution {
            status: MilpStatus::Unbounded,
            objective_value: f64::NAN,
            values: Vec::new(),
            backend: "HiGHS".to_string(),
        }),
        _ => Ok(MilpSolution {
            status: MilpStatus::Unknown,
            objective_value: f64::NAN,
            values: Vec::new(),
            backend: "HiGHS".to_string(),
        }),
    }
}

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
    for v in &model.vars {
        let (mut lo, mut hi) = match v.kind {
            MilpVarKind::Binary => (v.lower.max(0.0).ceil(), v.upper.min(1.0).floor()),
            MilpVarKind::Integer => (v.lower.ceil(), v.upper.floor()),
            MilpVarKind::Continuous => (v.lower, v.upper),
        };
        if !lo.is_finite() {
            lo = -1e6;
        }
        if !hi.is_finite() {
            hi = 1e6;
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

    // Normalize all constraints into `<=` form: `sum a_j x_j <= rhs`.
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
    let propagate = |lb: &mut [f64], ub: &mut [f64]| -> bool {
        let mut changed = true;
        let mut iters = 0usize;
        while changed && iters < 64 {
            changed = false;
            iters += 1;
            for (row, rhs) in &le_rows {
                let mut min_act = 0.0;
                for &(j, a) in row {
                    min_act += if a > 0.0 { a * lb[j] } else { a * ub[j] };
                }
                if min_act > *rhs + 1e-7 {
                    return false;
                }
                for &(j, a) in row {
                    let contrib = if a > 0.0 { a * lb[j] } else { a * ub[j] };
                    let rest_min = min_act - contrib;
                    let slack = *rhs - rest_min;
                    if a > 0.0 {
                        let mut new_ub = slack / a;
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
                        let mut new_lb = slack / a;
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

        // Compute interval lower bound on minimized objective.
        let mut obj_lb = 0.0;
        for j in 0..n {
            obj_lb += if obj[j] >= 0.0 {
                obj[j] * lb[j]
            } else {
                obj[j] * ub[j]
            };
        }
        let cutoff = if all_int_obj && best_obj.is_finite() {
            best_obj - 1.0 + 1e-7
        } else {
            best_obj - 1e-7
        };
        if obj_lb > cutoff {
            continue;
        }

        // Pick an unfixed variable to branch on (prioritize integer/binary with smallest span > 0 and highest objective/degree).
        let mut branch_var: Option<usize> = None;
        let mut best_score = f64::NEG_INFINITY;
        for j in 0..n {
            let span = ub[j] - lb[j];
            if span > 1e-7 {
                if !is_int[j] && span < 1e-4 {
                    continue;
                }
                let score = (if is_int[j] { 1000.0 } else { 0.0 })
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
            // Candidate point (all variables fixed): pick objective-optimal endpoint within tiny interval.
            let mut pt = vec![0.0; n];
            let mut val_obj = 0.0;
            for j in 0..n {
                pt[j] = if is_int[j] {
                    lb[j].round()
                } else if obj[j] >= 0.0 {
                    lb[j]
                } else {
                    ub[j]
                };
                val_obj += obj[j] * pt[j];
            }
            let feasible = le_rows.iter().all(|(row, rhs)| {
                let lhs: f64 = row.iter().map(|&(j, a)| a * pt[j]).sum();
                lhs <= *rhs + 1e-6
            });
            if feasible && val_obj < best_obj - 1e-9 {
                best_obj = val_obj;
                best_vals = Some(pt);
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
        Some(vals) if !hit_budget => Ok(MilpSolution {
            status: MilpStatus::Optimal,
            objective_value: sign * best_obj,
            values: vals,
            backend: "pure-Rust branch-and-bound".to_string(),
        }),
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
        solve_milp_highs(model)
    }
    #[cfg(not(feature = "bundled-highs"))]
    {
        solve_milp_fallback(model)
    }
}
