use super::types::{
    ObligationStatus, OverallEngineStatus, ParsedAttackWitness, ParsedEngineReport, WitnessKind,
};

/// Parse SMT-LIB 2.6 `(check-sat)` / `(get-model)` / `(get-info :reason-unknown)` output.
pub fn parse_smtlib2_status(
    stdout: &str,
    stderr: &str,
    exit_code: Option<i32>,
    timed_out: bool,
    context_consistent: bool,
) -> ParsedEngineReport {
    let mut report = ParsedEngineReport::base("z3-smt2", exit_code, timed_out);
    if timed_out {
        report.overall = OverallEngineStatus::UnknownInconclusive("timeout".to_string());
        return report;
    }
    let combined = format!("{stdout}\n{stderr}");
    for line in combined.lines() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        let lower = t.to_ascii_lowercase();
        if t.starts_with("(error")
            || t.contains("error \"")
            || lower.contains("error:")
            || lower.contains("fatal")
        {
            report.errors.push(t.to_string());
        } else if lower.contains("warning") {
            report.warnings.push(t.to_string());
        }
    }
    for line in stderr.lines() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        if !report.errors.iter().any(|e| e == t) && !report.warnings.iter().any(|w| w == t) {
            report.warnings.push(t.to_string());
        }
    }
    if !report.errors.is_empty() {
        report.overall = OverallEngineStatus::ModelIllformed(report.errors.join("; "));
        return report;
    }
    if !report.warnings.is_empty() {
        report.overall = OverallEngineStatus::ModelIllformed(report.warnings.join("; "));
        return report;
    }
    if exit_code != Some(0) {
        report.overall = OverallEngineStatus::ModelIllformed(format!(
            "smt solver exited with status {:?}",
            exit_code
        ));
        return report;
    }

    let lines: Vec<&str> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    let first = lines.first().copied().unwrap_or("");
    let rest = if lines.len() > 1 { &lines[1..] } else { &[] };

    let is_smt_verdict = |l: &str| matches!(l, "unsat" | "sat" | "unknown" | "unsupported");
    if is_smt_verdict(first) {
        if let Some(conflict) = rest.iter().copied().find(|l| is_smt_verdict(l) && *l != first) {
            report.overall = OverallEngineStatus::ModelIllformed(format!(
                "contradictory SMT-LIB output: `{first}` followed by `{conflict}`"
            ));
            return report;
        }
    }

    match first {
        "unsat" => {
            if !rest.is_empty() {
                for extra in rest {
                    report.unrecognized_lines.push((*extra).to_string());
                }
                report.overall = OverallEngineStatus::UnknownInconclusive(format!(
                    "unexpected trailing SMT-LIB output after unsat: {}",
                    rest.join(" | ")
                ));
            } else if !context_consistent {
                report.obligations.insert(
                    "vc".to_string(),
                    ObligationStatus::ModelIllformed {
                        reason: "context Γ is inconsistent (vacuous unsat)".to_string(),
                    },
                );
                report.overall = OverallEngineStatus::ModelIllformed(
                    "context Γ is inconsistent (vacuous unsat)".to_string(),
                );
            } else {
                report.obligations.insert(
                    "vc".to_string(),
                    ObligationStatus::Proved {
                        detail: "unsat".to_string(),
                    },
                );
                report.overall = OverallEngineStatus::Proved;
            }
        }
        "sat" => {
            let model_text = stdout.lines().skip(1).collect::<Vec<_>>().join("\n");
            let witness = ParsedAttackWitness {
                engine: "z3-smt2".to_string(),
                property: "vc".to_string(),
                kind: WitnessKind::SmtSat {
                    model: model_text.clone(),
                },
                attacker_term: None,
                trace_lines: Vec::new(),
                raw_excerpt: stdout.to_string(),
            };
            report.obligations.insert(
                "vc".to_string(),
                ObligationStatus::CandidateBurnt {
                    detail: "sat".to_string(),
                    witness: Some(witness.clone()),
                },
            );
            report.overall = OverallEngineStatus::CandidateBurnt(vec![witness]);
        }
        "unknown" => {
            let reason = parse_smt_reason_unknown(stdout);
            report.obligations.insert(
                "vc".to_string(),
                ObligationStatus::UnknownInconclusive {
                    reason: reason.clone(),
                },
            );
            report.overall = OverallEngineStatus::UnknownInconclusive(reason);
        }
        "unsupported" => {
            report.overall = OverallEngineStatus::Unsupported("SMT solver returned unsupported".to_string());
        }
        other => {
            report.unrecognized_lines.push(other.to_string());
            report.overall = OverallEngineStatus::UnknownInconclusive(format!(
                "unrecognized SMT-LIB output: `{other}`"
            ));
        }
    }
    report
}

fn parse_smt_reason_unknown(stdout: &str) -> String {
    let lower = stdout.to_ascii_lowercase();
    for tok in [
        "timeout",
        "canceled",
        "interrupted",
        "resourceout",
        "memout",
        "incomplete",
    ] {
        if lower.contains(tok) {
            return match tok {
                "timeout" | "canceled" | "interrupted" => "timeout".to_string(),
                "resourceout" | "memout" => "budget".to_string(),
                "incomplete" => "analysis incomplete".to_string(),
                _ => tok.to_string(),
            };
        }
    }
    "unknown".to_string()
}
