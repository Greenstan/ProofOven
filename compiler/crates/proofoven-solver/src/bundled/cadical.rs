#[cfg(feature = "bundled-cadical")]
use std::collections::VecDeque;

#[cfg(feature = "bundled-cadical")]
use crate::lrat::{LratProof, LratStep, verify_lrat};
use crate::sat::{CnfFormula, SatResult, solve_sat};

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
    pending_orig: std::collections::BTreeMap<Vec<i32>, VecDeque<usize>>,
    id_map: std::collections::BTreeMap<i64, usize>,
    steps: Vec<LratStep>,
    derived_empty: bool,
    incompatible_step: bool,
}

#[cfg(feature = "bundled-cadical")]
impl CadicalLratTracer {
    fn new(
        orig_count: usize,
        pending_orig: std::collections::BTreeMap<Vec<i32>, VecDeque<usize>>,
    ) -> Self {
        Self {
            next_derived_id: orig_count + 1,
            pending_orig,
            id_map: std::collections::BTreeMap::new(),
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
    let mut pending_orig: std::collections::BTreeMap<Vec<i32>, VecDeque<usize>> =
        std::collections::BTreeMap::new();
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
