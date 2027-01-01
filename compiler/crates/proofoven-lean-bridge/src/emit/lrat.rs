use super::ident::{lean_string, sanitize_ident, sanitize_module_name};
use super::theorem::emit_inline_axiom_audit;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
enum LratStep {
    Add {
        id: u64,
        lits: Vec<i64>,
        hints: Vec<u64>,
    },
    Del {
        id: u64,
        deleted_ids: Vec<u64>,
    },
}

fn lrat_err(msg: impl Into<String>) -> String {
    format!("E_LEAN_LRAT_INVALID: {}", msg.into())
}

fn parse_lrat_steps(lrat_text: &str) -> Result<Vec<LratStep>, String> {
    let mut steps = Vec::new();

    for (line_idx, raw_line) in lrat_text.lines().enumerate() {
        let line_no = line_idx + 1;
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        let tokens: Vec<&str> = line.split_whitespace().collect();
        if tokens.len() < 2 {
            return Err(lrat_err(format!("line {line_no}: truncated LRAT step")));
        }

        let id: u64 = tokens[0]
            .parse()
            .map_err(|_| lrat_err(format!("line {line_no}: invalid clause ID '{}'", tokens[0])))?;
        if id == 0 {
            return Err(lrat_err(format!("line {line_no}: clause ID cannot be 0")));
        }

        if tokens[1] == "d" {
            if *tokens.last().unwrap_or(&"") != "0" {
                return Err(lrat_err(format!(
                    "line {line_no}: deletion step missing terminating 0"
                )));
            }
            let mut deleted_ids = Vec::new();
            for tok in &tokens[2..tokens.len() - 1] {
                let del_id: u64 = tok.parse().map_err(|_| {
                    lrat_err(format!("line {line_no}: invalid deleted clause ID '{tok}'"))
                })?;
                if del_id == 0 {
                    return Err(lrat_err(format!(
                        "line {line_no}: deleted clause ID cannot be 0"
                    )));
                }
                deleted_ids.push(del_id);
            }
            steps.push(LratStep::Del { id, deleted_ids });
        } else {
            let mut idx = 1usize;
            let mut lits = Vec::new();
            let mut found_lit_end = false;
            while idx < tokens.len() {
                let tok = tokens[idx];
                idx += 1;
                if tok == "0" {
                    found_lit_end = true;
                    break;
                }
                let lit: i64 = tok.parse().map_err(|_| {
                    lrat_err(format!("line {line_no}: invalid literal '{tok}'"))
                })?;
                lits.push(lit);
            }
            if !found_lit_end {
                return Err(lrat_err(format!(
                    "line {line_no}: addition step missing literal-list terminator 0"
                )));
            }

            let mut hints = Vec::new();
            let mut found_hint_end = false;
            while idx < tokens.len() {
                let tok = tokens[idx];
                idx += 1;
                if tok == "0" {
                    found_hint_end = true;
                    break;
                }
                let hint: u64 = tok.parse().map_err(|_| {
                    lrat_err(format!("line {line_no}: invalid hint clause ID '{tok}'"))
                })?;
                hints.push(hint);
            }
            if !found_hint_end {
                return Err(lrat_err(format!(
                    "line {line_no}: addition step missing hint-list terminator 0"
                )));
            }
            if idx != tokens.len() {
                return Err(lrat_err(format!(
                    "line {line_no}: unexpected trailing tokens after hint terminator"
                )));
            }

            steps.push(LratStep::Add { id, lits, hints });
        }
    }

    if steps.is_empty() {
        return Err(lrat_err("empty LRAT proof payload"));
    }

    Ok(steps)
}

fn check_rup_step(db: &BTreeMap<u64, Vec<i64>>, clause: &[i64], hints: &[u64]) -> Result<(), String> {
    if hints.is_empty() {
        return Err("addition step has empty hint list".to_string());
    }

    let mut assign: BTreeSet<i64> = clause.iter().map(|&l| -l).collect();

    for (pos, &hint_id) in hints.iter().enumerate() {
        let hint_clause = db
            .get(&hint_id)
            .ok_or_else(|| format!("hint references unknown or deleted clause ID {hint_id}"))?;

        let mut satisfied = false;
        let mut unassigned = Vec::new();
        for &lit in hint_clause {
            if assign.contains(&lit) {
                satisfied = true;
                break;
            }
            if !assign.contains(&-lit) {
                unassigned.push(lit);
            }
        }

        if satisfied {
            return Err(format!(
                "hint clause ID {hint_id} is already satisfied under current RUP assignment"
            ));
        }

        match unassigned.as_slice() {
            [] => {
                if pos + 1 != hints.len() {
                    return Err(format!(
                        "conflict reached early at hint ID {hint_id} with trailing hints"
                    ));
                }
                return Ok(());
            }
            [unit] => {
                assign.insert(*unit);
            }
            _ => {
                return Err(format!(
                    "hint clause ID {hint_id} is not unit ({} unassigned literals)",
                    unassigned.len()
                ));
            }
        }
    }

    Err("RUP hints did not derive a conflict".to_string())
}

fn validate_lrat_steps(cnf_clauses: &[Vec<i64>], steps: &[LratStep]) -> Result<(), String> {
    if cnf_clauses.is_empty() {
        return Err(
            "E_LEAN_LRAT_NO_CNF: L3 LRAT verification requires a concrete CNF formula".to_string(),
        );
    }

    let mut db: BTreeMap<u64, Vec<i64>> = BTreeMap::new();
    let mut last_id = cnf_clauses.len() as u64;

    for (idx, clause) in cnf_clauses.iter().enumerate() {
        for &lit in clause {
            if lit == 0 {
                return Err(lrat_err(format!("CNF clause {} contains literal 0", idx + 1)));
            }
        }
        db.insert((idx + 1) as u64, clause.clone());
    }

    let mut derived_empty = false;

    for (step_idx, step) in steps.iter().enumerate() {
        match step {
            LratStep::Add { id, lits, hints } => {
                if *id <= last_id {
                    return Err(lrat_err(format!(
                        "step {}: clause ID {id} is not strictly greater than previous ID {last_id}",
                        step_idx + 1
                    )));
                }
                if derived_empty {
                    return Err(lrat_err(format!(
                        "step {}: unexpected addition after empty clause derivation",
                        step_idx + 1
                    )));
                }
                if let Err(reason) = check_rup_step(&db, lits, hints) {
                    return Err(lrat_err(format!("step {} (clause {id}): {reason}", step_idx + 1)));
                }
                db.insert(*id, lits.clone());
                last_id = *id;
                if lits.is_empty() {
                    derived_empty = true;
                }
            }
            LratStep::Del { id, deleted_ids } => {
                if *id < last_id {
                    return Err(lrat_err(format!(
                        "step {}: deletion step ID {id} precedes last ID {last_id}",
                        step_idx + 1
                    )));
                }
                for &del_id in deleted_ids {
                    if db.remove(&del_id).is_none() {
                        return Err(lrat_err(format!(
                            "step {}: deletion references unknown or already-deleted clause ID {del_id}",
                            step_idx + 1
                        )));
                    }
                }
            }
        }
    }

    if !derived_empty {
        return Err(lrat_err("LRAT proof does not derive the empty clause (UNSAT)"));
    }

    Ok(())
}

fn format_lean_int(v: i64) -> String {
    format!("({v} : Int)")
}

fn format_lean_clause(lits: &[i64]) -> String {
    if lits.is_empty() {
        "[]".to_string()
    } else {
        format!(
            "[{}]",
            lits.iter().map(|&l| format_lean_int(l)).collect::<Vec<_>>().join(", ")
        )
    }
}

fn format_lean_nat_list(ids: &[u64]) -> String {
    if ids.is_empty() {
        "[]".to_string()
    } else {
        format!(
            "[{}]",
            ids.iter().map(|id| id.to_string()).collect::<Vec<_>>().join(", ")
        )
    }
}

/// Validate an LRAT payload against a concrete CNF formula (forbidding empty-CNF fallback with
/// `E_LEAN_LRAT_NO_CNF` and rejecting corrupted hints/clauses with `E_LEAN_LRAT_INVALID`),
/// and emit a Lean 4.16.0 module that kernel-checks `ProofOven.Kernel.Lrat.checkLrat` and
/// derives `ProofOven.Kernel.Lrat.Unsatisfiable cnfFormula` via `checkLrat_sound`.
pub fn emit_lrat_check_lean(
    module_name: &str,
    cnf_clauses: &[Vec<i64>],
    lrat_text: &str,
) -> Result<String, String> {
    if cnf_clauses.is_empty() {
        return Err(
            "E_LEAN_LRAT_NO_CNF: L3 LRAT verification requires a concrete CNF formula".to_string(),
        );
    }

    let steps = parse_lrat_steps(lrat_text)?;
    validate_lrat_steps(cnf_clauses, &steps)?;

    let ns = format!("ProofOven.Cert.{}", sanitize_module_name(module_name));
    let slug = sanitize_ident(module_name).to_ascii_lowercase();
    let digest = blake3::hash(lrat_text.as_bytes()).to_hex().to_string();

    let mut out = String::new();
    out.push_str("import Lean\n");
    out.push_str("import ProofOven.Kernel\n\n");
    out.push_str("open ProofOven.Kernel\n");
    out.push_str("open ProofOven.Kernel.Lrat\n\n");
    out.push_str(&format!("namespace {ns}\n\n"));

    let cnf_literals = cnf_clauses
        .iter()
        .map(|c| format_lean_clause(c))
        .collect::<Vec<_>>()
        .join(",\n  ");
    out.push_str(&format!(
        "def cnfFormula : CnfFormula := [\n  {cnf_literals}\n]\n\n"
    ));

    let step_literals = steps
        .iter()
        .map(|s| match s {
            LratStep::Add { id, lits, hints } => format!(
                ".add {id} {} {}",
                format_lean_clause(lits),
                format_lean_nat_list(hints)
            ),
            LratStep::Del { id, deleted_ids } => {
                format!(".del {id} {}", format_lean_nat_list(deleted_ids))
            }
        })
        .collect::<Vec<_>>()
        .join(",\n  ");

    out.push_str(&format!(
        "def lratSteps : List LratStep := [\n  {step_literals}\n]\n\n"
    ));

    out.push_str(&format!(
        "def cert_{slug} : ProofCertificateV1 String := {{\n\
           schemaVersion       := 1\n\
           protocolBlake3      := {}\n\
           scenarioId          := {}\n\
           rigorLevel          := .L3\n\
           targetClaim         := .cryptanalyticBound\n\
           declaredAssumptions := []\n\
           hops                := [.cryptanalyticLrat {} {} {}]\n\
           finalBoundAst       := .zero\n\
           axiomPolicy         := .strictClassical\n\
         }}\n\n",
        lean_string(&digest),
        lean_string(module_name),
        lean_string(module_name),
        steps.len(),
        lean_string(&digest),
    ));

    let valid_thm = format!("{slug}_lrat_valid");
    let unsat_thm = format!("{slug}_unsat");
    out.push_str(&format!(
        "theorem {valid_thm} :\n\
           ProofOven.Kernel.Lrat.checkLrat cnfFormula lratSteps = true ∧\n\
           cert_{slug}.isStrictL3Valid = true := by decide\n\n\
         theorem {unsat_thm} : ProofOven.Kernel.Lrat.Unsatisfiable cnfFormula :=\n\
           ProofOven.Kernel.Lrat.checkLrat_sound cnfFormula lratSteps {valid_thm}.1\n\n\
         #print axioms {valid_thm}\n\
         #print axioms {unsat_thm}\n\n"
    ));

    emit_inline_axiom_audit(
        &[format!("{ns}.{valid_thm}"), format!("{ns}.{unsat_thm}")],
        &mut out,
    );

    out.push_str(&format!("end {ns}\n"));
    Ok(out)
}
