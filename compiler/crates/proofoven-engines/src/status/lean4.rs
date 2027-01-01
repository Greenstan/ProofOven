use std::collections::BTreeSet;

use super::types::{ObligationStatus, OverallEngineStatus, ParsedEngineReport};

/// Parse Lean 4 (`v4.16.0`) `#print axioms` + compiler output fail-closed.
pub fn parse_lean4_status(
    stdout: &str,
    stderr: &str,
    exit_code: Option<i32>,
    timed_out: bool,
    expected_decl: &str,
    allowed_extra_axioms: &[&str],
) -> ParsedEngineReport {
    let mut report = ParsedEngineReport::base("kernel-v3-lean", exit_code, timed_out);
    if timed_out {
        report.overall = OverallEngineStatus::UnknownInconclusive("timeout".to_string());
        return report;
    }
    let combined = format!("{stdout}\n{stderr}");
    if combined.contains("(deterministic) timeout") {
        report.overall = OverallEngineStatus::UnknownInconclusive("timeout".to_string());
        return report;
    }

    let mut admitted = Vec::new();
    for line in combined.lines() {
        let t = line.trim();
        if t.contains("declaration uses 'sorry'")
            || t.contains("declaration uses `sorry`")
            || t.contains("depends on the 'sorry' axiom")
        {
            admitted.push("sorryAx".to_string());
        }
        if t.starts_with("error:") || t.contains(": error:") {
            report.errors.push(t.to_string());
        }
    }

    let standard_axioms: BTreeSet<&str> = ["propext", "Classical.choice", "Quot.sound"]
        .into_iter()
        .collect();
    let extra_axioms: BTreeSet<&str> = allowed_extra_axioms.iter().copied().collect();

    let mut found_axiom_report = false;
    let decl_quoted = format!("'{expected_decl}'");
    for line in stdout.lines() {
        let t = line.trim();
        if t.starts_with(&decl_quoted) && t.contains("does not depend on any axioms") {
            found_axiom_report = true;
            report.obligations.insert(
                expected_decl.to_string(),
                ObligationStatus::Proved {
                    detail: t.to_string(),
                },
            );
        } else if t.starts_with(&decl_quoted) && t.contains("depends on axioms: [") {
            if let Some(marker_pos) = t.find("depends on axioms: [") {
                let start = marker_pos + "depends on axioms: [".len() - 1;
                let bytes = t.as_bytes();
                let mut depth = 0usize;
                let mut close_pos = None;
                for (offset, &b) in bytes[start..].iter().enumerate() {
                    if b == b'[' {
                        depth += 1;
                    } else if b == b']' {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            close_pos = Some(start + offset);
                            break;
                        }
                    }
                }
                if let Some(end) = close_pos {
                    let list = &t[start + 1..end];
                    // Reject nested `[` / malformed inner brackets inside axiom list.
                    if !list.contains('[') && !list.contains(']') {
                        found_axiom_report = true;
                        let axioms: Vec<String> = list
                            .split(',')
                            .map(|a| a.trim().to_string())
                            .filter(|a| !a.is_empty())
                            .collect();
                        for ax in &axioms {
                            if ax == "sorryAx"
                                || ax == "Lean.ofReduceBool"
                                || ax == "Lean.ofReduceNat"
                                || ax == "Lean.trustCompiler"
                                || (!standard_axioms.contains(ax.as_str())
                                    && !extra_axioms.contains(ax.as_str()))
                            {
                                admitted.push(ax.clone());
                            }
                        }
                        if admitted.is_empty() {
                            report.obligations.insert(
                                expected_decl.to_string(),
                                ObligationStatus::Proved {
                                    detail: t.to_string(),
                                },
                            );
                        } else {
                            report.obligations.insert(
                                expected_decl.to_string(),
                                ObligationStatus::Admitted {
                                    items: admitted.clone(),
                                },
                            );
                        }
                    }
                }
            }
        }
    }

    admitted.sort();
    admitted.dedup();
    if !admitted.is_empty() {
        report.overall = OverallEngineStatus::Admitted(admitted);
    } else if !report.errors.is_empty() {
        report.overall = OverallEngineStatus::UnknownNoProof(report.errors.join("; "));
    } else if exit_code != Some(0) {
        report.overall = OverallEngineStatus::ModelIllformed(format!(
            "lean exited with non-zero status {:?}",
            exit_code
        ));
    } else if !found_axiom_report {
        report.missing_obligations.push(expected_decl.to_string());
        report.overall = OverallEngineStatus::UnknownInconclusive(
            "missing `#print axioms` output for expected declaration".to_string(),
        );
    } else {
        report.overall = OverallEngineStatus::Proved;
    }
    report
}
