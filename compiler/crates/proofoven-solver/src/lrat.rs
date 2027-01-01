//! LRAT proof representation, ASCII serializer, and independent RUP checker.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::sat::{CnfFormula, Lit};

/// A single clause-addition step in an LRAT proof.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LratStep {
    /// 1-based clause identifier (strictly greater than the original clause count).
    pub id: usize,
    /// Derived clause literals (empty `[]` for the final contradiction).
    pub clause: Vec<Lit>,
    /// Ordered antecedent clause IDs witnessing Reverse Unit Propagation (RUP).
    pub hints: Vec<usize>,
}

/// Complete LRAT unsatisfiability proof ending in the empty clause `[]`.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct LratProof {
    pub steps: Vec<LratStep>,
}

impl LratProof {
    /// Serialize the proof to standard ASCII LRAT format:
    /// `<id> <lits...> 0 <hints...> 0\n`
    /// compatible with external LRAT checkers (including Lean 4 LRAT checkers).
    pub fn to_lrat_text(&self) -> String {
        let mut out = String::new();
        for step in &self.steps {
            out.push_str(&step.id.to_string());
            for &lit in &step.clause {
                out.push(' ');
                out.push_str(&lit.to_string());
            }
            out.push_str(" 0");
            for &hint in &step.hints {
                out.push(' ');
                out.push_str(&hint.to_string());
            }
            out.push_str(" 0\n");
        }
        out
    }

    /// Serialize the LRAT proof to JSON.
    pub fn to_json(&self) -> Result<String, serde_json::Error> {
        serde_json::to_string(self)
    }

    /// Deserialize an LRAT proof from JSON.
    pub fn from_json(json: &str) -> Result<Self, serde_json::Error> {
        serde_json::from_str(json)
    }
}

/// Independently verify an LRAT proof against a CNF formula via Reverse Unit
/// Propagation (RUP).
///
/// Original clauses in `formula.clauses` are assigned 1-based IDs `1..=m`.
/// Each step in `proof.steps` is verified to be RUP-implied by its exact
/// ordered `hints` list, and the final step must derive the empty clause `[]`.
pub fn verify_lrat(formula: &CnfFormula, proof: &LratProof) -> Result<(), String> {
    if proof.steps.is_empty() {
        return Err("empty LRAT proof: does not derive empty clause []".to_string());
    }

    let orig_count = formula.clauses.len();
    // Coordinate-compress variable IDs so sparse huge literals (e.g. `i32::MAX`)
    // or inflated `formula.num_vars` never trigger unbounded allocations.
    let mut var_to_idx: BTreeMap<u32, usize> = BTreeMap::new();
    let mut intern = |lit: Lit| -> Result<(usize, bool), String> {
        if lit == 0 || lit == i32::MIN {
            return Err(format!("invalid literal {lit}"));
        }
        let var = lit.unsigned_abs();
        let next_id = var_to_idx.len();
        let idx = *var_to_idx.entry(var).or_insert(next_id);
        Ok((idx, lit > 0))
    };

    let mut db: BTreeMap<usize, Vec<(usize, bool)>> = BTreeMap::new();
    for (idx, clause) in formula.clauses.iter().enumerate() {
        let mut dedup = Vec::with_capacity(clause.len());
        for &lit in clause {
            let enc = intern(lit).map_err(|_| {
                format!(
                    "original clause {} contains invalid literal {lit}",
                    idx + 1
                )
            })?;
            if !dedup.contains(&enc) {
                dedup.push(enc);
            }
        }
        db.insert(idx + 1, dedup);
    }

    let mut step_clauses: Vec<Vec<(usize, bool)>> = Vec::with_capacity(proof.steps.len());
    for step in &proof.steps {
        let mut enc_clause = Vec::with_capacity(step.clause.len());
        for &lit in &step.clause {
            let enc = intern(lit)
                .map_err(|_| format!("step {}: contains invalid literal {lit}", step.id))?;
            enc_clause.push(enc);
        }
        step_clauses.push(enc_clause);
    }

    // Assignment vector: 0 = unassigned, 1 = true, -1 = false (indexed by dense var id).
    let mut assignment: Vec<i8> = vec![0; var_to_idx.len()];
    let mut trail: Vec<usize> = Vec::new();

    for (step, enc_clause) in proof.steps.iter().zip(step_clauses.into_iter()) {
        if step.id == 0 || step.id <= orig_count {
            return Err(format!(
                "step {}: invalid clause id (must be > original clause count {})",
                step.id, orig_count
            ));
        }
        if db.contains_key(&step.id) {
            return Err(format!("step {}: duplicate clause id", step.id));
        }

        // Clear any leftover trail from previous step (defensive).
        for &v in &trail {
            assignment[v] = 0;
        }
        trail.clear();

        // Assume the negation of every literal in `step.clause`.
        let mut tautology = false;
        for &(var, is_pos) in &enc_clause {
            let negated_val: i8 = if is_pos { -1 } else { 1 };
            if assignment[var] == 0 {
                assignment[var] = negated_val;
                trail.push(var);
            } else if assignment[var] != negated_val {
                // Clause contains both `l` and `-l`, so its negation is immediately contradictory.
                tautology = true;
                break;
            }
        }

        if !tautology {
            if step.hints.is_empty() {
                return Err(format!(
                    "step {}: empty hints list cannot derive non-tautological clause",
                    step.id
                ));
            }

            let mut derived_conflict = false;
            for (hint_idx, &hint_id) in step.hints.iter().enumerate() {
                let hint_clause = db.get(&hint_id).ok_or_else(|| {
                    format!("step {}: unknown hint clause id {}", step.id, hint_id)
                })?;

                let mut satisfied = false;
                let mut unit_lit: Option<(usize, bool)> = None;
                let mut unassigned_count = 0usize;

                for &(var, is_pos) in hint_clause {
                    let val = assignment[var];
                    let is_true = (is_pos && val == 1) || (!is_pos && val == -1);
                    let is_false = (is_pos && val == -1) || (!is_pos && val == 1);

                    if is_true {
                        satisfied = true;
                        break;
                    }
                    if !is_false {
                        match unit_lit {
                            None => {
                                unit_lit = Some((var, is_pos));
                                unassigned_count = 1;
                            }
                            Some(prev) if prev == (var, is_pos) => {
                                // Duplicate identical literal in clause.
                            }
                            Some(_) => {
                                unassigned_count += 1;
                                break;
                            }
                        }
                    }
                }

                if satisfied {
                    return Err(format!(
                        "step {}: hint clause {} is already satisfied",
                        step.id, hint_id
                    ));
                }

                match unassigned_count {
                    0 => {
                        // All literals in the hint clause are false: conflict derived!
                        if hint_idx + 1 != step.hints.len() {
                            return Err(format!(
                                "step {}: conflict derived early at hint {} before end of hints",
                                step.id, hint_id
                            ));
                        }
                        derived_conflict = true;
                        break;
                    }
                    1 => {
                        let Some((var, is_pos)) = unit_lit else {
                            return Err(format!(
                                "step {}: internal error: unit hint clause {} missing literal",
                                step.id, hint_id
                            ));
                        };
                        let val: i8 = if is_pos { 1 } else { -1 };
                        assignment[var] = val;
                        trail.push(var);
                    }
                    _ => {
                        return Err(format!(
                            "step {}: hint clause {} is not unit or falsified",
                            step.id, hint_id
                        ));
                    }
                }
            }

            if !derived_conflict {
                return Err(format!(
                    "step {}: hints did not derive a conflict",
                    step.id
                ));
            }
        }

        // Undo temporary assignments.
        for &v in &trail {
            assignment[v] = 0;
        }
        trail.clear();

        let mut dedup_step = Vec::with_capacity(enc_clause.len());
        for enc in enc_clause {
            if !dedup_step.contains(&enc) {
                dedup_step.push(enc);
            }
        }
        db.insert(step.id, dedup_step);
    }

    match proof.steps.last() {
        Some(last) if last.clause.is_empty() => Ok(()),
        _ => Err("final LRAT step does not derive empty clause []".to_string()),
    }
}
