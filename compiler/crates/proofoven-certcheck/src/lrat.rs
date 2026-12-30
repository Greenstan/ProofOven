//! Independent pure-Rust LRAT UNSAT proof verifier mirroring `ProofOven.Kernel.Lrat` 1-to-1.
//!
//! Verifies Reverse Unit Propagation (RUP) clause additions via explicit hint clause IDs
//! and clause deletions, requiring a valid derivation of the empty clause `[]`.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// DIMACS literal (`v > 0` for positive variable `v`, `-v` for `¬v`; `0` is invalid).
pub type Lit = i64;

/// A CNF clause (disjunction of DIMACS literals).
pub type CnfClause = Vec<Lit>;

/// A CNF formula (conjunction of 1-indexed clauses).
pub type CnfFormula = Vec<CnfClause>;

/// An LRAT derivation step: either a RUP clause addition with explicit hint IDs or a deletion.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum LratStep {
    Add {
        cid: u64,
        lits: CnfClause,
        hints: Vec<u64>,
    },
    Del {
        cid: u64,
        ids: Vec<u64>,
    },
}

/// Structured rejection reason from the LRAT checker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LratError {
    ClauseLimitExceeded { count: usize, limit: usize },
    EmptyProof,
    InvalidLiteral { lit: Lit },
    NonMonotonicClauseId { cid: u64, last_id: u64 },
    InvalidDeleteId { cid: u64, last_id: u64 },
    UnknownDeleteClause { id: u64 },
    EmptyHints { cid: u64 },
    UnknownHintClause { cid: u64, hint_id: u64 },
    NonUnitOrSatisfiedHint { cid: u64, hint_id: u64, status: &'static str },
    TrailingHintsAfterConflict { cid: u64 },
    NoConflictDerived { cid: u64 },
    MissingEmptyClause,
}

impl fmt::Display for LratError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LratError::ClauseLimitExceeded { count, limit } => {
                write!(f, "LRAT clause/step count {count} exceeds limit {limit}")
            }
            LratError::EmptyProof => write!(f, "LRAT proof has no steps"),
            LratError::InvalidLiteral { lit } => write!(f, "invalid DIMACS literal {lit}"),
            LratError::NonMonotonicClauseId { cid, last_id } => {
                write!(f, "LRAT add clause id {cid} must be > last id {last_id}")
            }
            LratError::InvalidDeleteId { cid, last_id } => {
                write!(f, "LRAT delete step id {cid} must be >= last id {last_id}")
            }
            LratError::UnknownDeleteClause { id } => {
                write!(f, "LRAT delete references unknown clause id {id}")
            }
            LratError::EmptyHints { cid } => {
                write!(f, "LRAT add clause {cid} has empty RUP hint list")
            }
            LratError::UnknownHintClause { cid, hint_id } => {
                write!(f, "LRAT add clause {cid} references unknown hint clause id {hint_id}")
            }
            LratError::NonUnitOrSatisfiedHint {
                cid,
                hint_id,
                status,
            } => write!(
                f,
                "LRAT add clause {cid} hint {hint_id} evaluated to {status} instead of unit/conflict"
            ),
            LratError::TrailingHintsAfterConflict { cid } => {
                write!(f, "LRAT add clause {cid} has trailing hints after deriving conflict")
            }
            LratError::NoConflictDerived { cid } => {
                write!(f, "LRAT add clause {cid} hints did not derive a conflict")
            }
            LratError::MissingEmptyClause => {
                write!(f, "LRAT proof does not end with an empty-clause derivation")
            }
        }
    }
}

impl std::error::Error for LratError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ClauseStatus {
    Sat,
    Conflict,
    Unit(Lit),
    OpenClause,
}

fn validate_lit(lit: Lit) -> Result<(), LratError> {
    if lit == 0 || lit == i64::MIN {
        Err(LratError::InvalidLiteral { lit })
    } else {
        Ok(())
    }
}

/// Exact mirror of `ProofOven.Kernel.Lrat.scanClause`.
fn scan_clause(assign: &BTreeSet<Lit>, clause: &[Lit]) -> ClauseStatus {
    let mut pending: Option<Lit> = None;
    for &lit in clause {
        if assign.contains(&lit) {
            return ClauseStatus::Sat;
        }
        if assign.contains(&(-lit)) {
            continue;
        }
        match pending {
            None => pending = Some(lit),
            Some(prev) if prev == lit => {}
            Some(_) => return ClauseStatus::OpenClause,
        }
    }
    match pending {
        None => ClauseStatus::Conflict,
        Some(u) => ClauseStatus::Unit(u),
    }
}

/// Exact mirror of `ProofOven.Kernel.Lrat.propagateHints`.
fn propagate_hints(
    db: &BTreeMap<u64, CnfClause>,
    cid: u64,
    lits: &[Lit],
    hints: &[u64],
) -> Result<(), LratError> {
    if hints.is_empty() {
        return Err(LratError::EmptyHints { cid });
    }
    let mut assign: BTreeSet<Lit> = BTreeSet::new();
    for &l in lits {
        assign.insert(-l);
    }

    for (idx, &hint_id) in hints.iter().enumerate() {
        let clause = db
            .get(&hint_id)
            .ok_or(LratError::UnknownHintClause { cid, hint_id })?;
        match scan_clause(&assign, clause) {
            ClauseStatus::Conflict => {
                if idx + 1 == hints.len() {
                    return Ok(());
                } else {
                    return Err(LratError::TrailingHintsAfterConflict { cid });
                }
            }
            ClauseStatus::Unit(u) => {
                assign.insert(u);
            }
            ClauseStatus::Sat => {
                return Err(LratError::NonUnitOrSatisfiedHint {
                    cid,
                    hint_id,
                    status: "satisfied",
                });
            }
            ClauseStatus::OpenClause => {
                return Err(LratError::NonUnitOrSatisfiedHint {
                    cid,
                    hint_id,
                    status: "open",
                });
            }
        }
    }

    Err(LratError::NoConflictDerived { cid })
}

/// Verify an LRAT UNSAT proof with a default clause limit of `65_536`.
pub fn check_lrat(cnf: &CnfFormula, steps: &[LratStep]) -> Result<(), LratError> {
    check_lrat_with_limits(cnf, steps, 65_536)
}

/// Verify an LRAT UNSAT proof with an explicit `max_lrat_clauses` resource limit,
/// mirroring `ProofOven.Kernel.Lrat.checkLrat` 1-to-1.
pub fn check_lrat_with_limits(
    cnf: &CnfFormula,
    steps: &[LratStep],
    max_lrat_clauses: usize,
) -> Result<(), LratError> {
    if cnf.len() > max_lrat_clauses {
        return Err(LratError::ClauseLimitExceeded {
            count: cnf.len(),
            limit: max_lrat_clauses,
        });
    }
    if steps.len() > max_lrat_clauses {
        return Err(LratError::ClauseLimitExceeded {
            count: steps.len(),
            limit: max_lrat_clauses,
        });
    }
    if steps.is_empty() {
        return Err(LratError::EmptyProof);
    }

    let mut db: BTreeMap<u64, CnfClause> = BTreeMap::new();
    for (idx, clause) in cnf.iter().enumerate() {
        for &lit in clause {
            validate_lit(lit)?;
        }
        db.insert((idx as u64) + 1, clause.clone());
    }
    let mut last_id: u64 = cnf.len() as u64;

    for (step_idx, step) in steps.iter().enumerate() {
        let is_last = step_idx + 1 == steps.len();
        match step {
            LratStep::Add { cid, lits, hints } => {
                if *cid <= last_id {
                    return Err(LratError::NonMonotonicClauseId {
                        cid: *cid,
                        last_id,
                    });
                }
                for &lit in lits {
                    validate_lit(lit)?;
                }
                propagate_hints(&db, *cid, lits, hints)?;
                if db.len() >= max_lrat_clauses {
                    return Err(LratError::ClauseLimitExceeded {
                        count: db.len() + 1,
                        limit: max_lrat_clauses,
                    });
                }
                db.insert(*cid, lits.clone());
                last_id = *cid;

                if is_last && !lits.is_empty() {
                    return Err(LratError::MissingEmptyClause);
                }
            }
            LratStep::Del { cid, ids } => {
                if *cid < last_id {
                    return Err(LratError::InvalidDeleteId {
                        cid: *cid,
                        last_id,
                    });
                }
                for &id in ids {
                    if !db.contains_key(&id) {
                        return Err(LratError::UnknownDeleteClause { id });
                    }
                }
                for &id in ids {
                    db.remove(&id);
                }
                if is_last {
                    return Err(LratError::MissingEmptyClause);
                }
            }
        }
    }

    Ok(())
}
