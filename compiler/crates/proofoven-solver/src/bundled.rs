//! Optional bundled industrial SAT (`CaDiCaL`) and MILP (`HiGHS`) backends,
//! plus a pure-Rust branch-and-bound MILP fallback so `--no-default-features`
//! (including `proofoven-wasm`) compiles with zero C/C++ dependencies.

use std::collections::BTreeMap;
#[cfg(feature = "bundled-cadical")]
use std::collections::VecDeque;

use num_bigint::BigInt;
use serde::{Deserialize, Serialize};

#[cfg(feature = "bundled-cadical")]
use crate::lrat::{LratProof, LratStep, verify_lrat};
use crate::sat::{CnfFormula, SatResult, solve_sat};
use crate::uf_lia::{ArithConstraint, LinExpr, LraResult, Rat, solve_lra};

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
fn canonical_clause_key(lits: &[i32]) -> Vec<i32> {
    let mut key: Vec<i32> = lits.to_vec();
    key.sort_unstable();
    key.dedup();
    key
}

#[cfg(feature = "bundled-cadical")]
struct CadicalLratTracer {
    next_derived_id: usize,
    pending_orig: std::collections::HashMap<Vec<i32>, VecDeque<usize>>,
    id_map: std::collections::HashMap<i64, usize>,
    steps: Vec<LratStep>,
    derived_empty: bool,
    incompatible_step: bool,
}

#[cfg(feature = "bundled-cadical")]
impl CadicalLratTracer {
    fn new(
        orig_count: usize,
        pending_orig: std::collections::HashMap<Vec<i32>, VecDeque<usize>>,
    ) -> Self {
        Self {
            next_derived_id: orig_count + 1,
            pending_orig,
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
        clause: &rustsat_cadical::CaDiCaLClause,
        restored: bool,
    ) {
        if restored || self.incompatible_step {
            return;
        }
        let raw: Vec<i32> = clause.iter().map(|l| l.to_ipasir()).collect();
        let key = canonical_clause_key(&raw);
        match self.pending_orig.get_mut(&key).and_then(VecDeque::pop_front) {
            Some(orig_id) => {
                self.id_map.insert(id.0, orig_id);
            }
            None => {
                // Clause ID mismatch (e.g. unexpected pre-simplification); fail closed to
                // retry/fallback rather than emitting drifted LRAT clause IDs.
                self.incompatible_step = true;
            }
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

        let mut lits: Vec<i32> = Vec::with_capacity(clause.len());
        for l in clause.iter() {
            let ip = l.to_ipasir();
            if !lits.contains(&ip) {
                lits.push(ip);
            }
        }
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

    // Pre-filter tautologies and deduplicate literals while preserving exact 1-based
    // original clause IDs so CaDiCaL skipping/eliding tautologies never drifts IDs.
    let mut prepared: Vec<Vec<i32>> = Vec::with_capacity(formula.clauses.len());
    let mut pending_orig: std::collections::HashMap<Vec<i32>, VecDeque<usize>> =
        std::collections::HashMap::with_capacity(formula.clauses.len());
    for (idx, clause) in formula.clauses.iter().enumerate() {
        let mut dedup: Vec<i32> = Vec::with_capacity(clause.len());
        let mut is_taut = false;
        for &lit in clause {
            if lit == 0 || lit == i32::MIN {
                return Err(format!("CNF clause contains invalid literal {lit}"));
            }
            if dedup.contains(&-lit) {
                is_taut = true;
                break;
            }
            if !dedup.contains(&lit) {
                dedup.push(lit);
            }
        }
        if is_taut {
            continue;
        }
        let key = canonical_clause_key(&dedup);
        pending_orig.entry(key).or_default().push_back(idx + 1);
        prepared.push(dedup);
    }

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
        solver.connect_proof_tracer(CadicalLratTracer::new(formula.clauses.len(), pending_orig), true);

    if formula.num_vars > 0 {
        let max_var = RsVar::new((formula.num_vars - 1) as u32);
        solver
            .reserve(max_var)
            .map_err(|e| format!("CaDiCaL reserve error: {e}"))?;
    }

    for clause in &prepared {
        let mut rs_clause = Clause::with_capacity(clause.len());
        for &lit in clause {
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
            if lit == 0 || lit == i32::MIN {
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

/// Independently verify a candidate MILP solution against all original variable
/// bounds, integrality requirements, linear constraints, and objective value.
fn verify_milp_solution(model: &MilpModel, values: &[f64], claimed_obj: f64) -> bool {
    if values.len() != model.vars.len() || !claimed_obj.is_finite() {
        return false;
    }
    for (v, &val) in model.vars.iter().zip(values.iter()) {
        if !val.is_finite() {
            return false;
        }
        let (lo, hi) = match v.kind {
            MilpVarKind::Binary => (v.lower.max(0.0), v.upper.min(1.0)),
            MilpVarKind::Integer | MilpVarKind::Continuous => (v.lower, v.upper),
        };
        let btol = 1e-6_f64.max(1e-11 * val.abs());
        if val < lo - btol || val > hi + btol {
            return false;
        }
        if matches!(v.kind, MilpVarKind::Binary | MilpVarKind::Integer)
            && (val - val.round()).abs() > 1e-6
        {
            return false;
        }
    }
    for con in &model.constraints {
        let Ok(norm) = model.normalized_terms(&con.terms) else {
            return false;
        };
        let mut lhs = 0.0;
        let mut scale = con.rhs.abs();
        for (i, c) in norm {
            let term = c * values[i];
            lhs += term;
            scale += term.abs();
        }
        let tol = 1e-6_f64.max(1e-11 * scale);
        let ok = match con.cmp {
            MilpCmp::Le => lhs <= con.rhs + tol,
            MilpCmp::Ge => lhs >= con.rhs - tol,
            MilpCmp::Eq => (lhs - con.rhs).abs() <= tol,
        };
        if !ok {
            return false;
        }
    }
    let mut obj_val = 0.0;
    let mut obj_scale = claimed_obj.abs();
    for (v, &val) in model.vars.iter().zip(values.iter()) {
        let term = v.obj_coeff * val;
        obj_val += term;
        obj_scale += term.abs();
    }
    let obj_tol = 1e-6_f64.max(1e-10 * obj_scale);
    (obj_val - claimed_obj).abs() <= obj_tol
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
fn solve_continuous_lp_exact(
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
        let norm = model.normalized_terms(&con.terms)?;
        let mut lhs = LinExpr::zero();
        for (j, c) in norm {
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
    let obj_val: f64 = model
        .vars
        .iter()
        .zip(vals.iter())
        .map(|(v, &x)| v.obj_coeff * x)
        .sum();
    let verified = verify_milp_solution(model, &vals, obj_val);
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
                HighsModelStatus::Optimal if verify_milp_solution(model, &feas_vals, {
                    model
                        .vars
                        .iter()
                        .zip(feas_vals.iter())
                        .map(|(v, &x)| v.obj_coeff * x)
                        .sum()
                }) => {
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
            let mut val_obj = 0.0;
            for j in 0..n {
                pt[j] = if is_int[j] {
                    lb[j].round()
                } else {
                    0.5 * (lb[j] + ub[j])
                };
                val_obj += obj[j] * pt[j];
            }
            if verify_milp_solution(model, &pt, sign * val_obj) && val_obj < best_obj - 1e-9 {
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
        solve_milp_highs(model)
    }
    #[cfg(not(feature = "bundled-highs"))]
    {
        solve_milp_fallback(model)
    }
}
