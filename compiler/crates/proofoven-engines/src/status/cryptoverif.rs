use std::collections::BTreeSet;

use super::types::{ObligationStatus, OverallEngineStatus, ParsedEngineReport};

/// Parse CryptoVerif `>= 2.10` stdout/stderr fail-closed.
pub fn parse_cryptoverif_status(
    stdout: &str,
    stderr: &str,
    exit_code: Option<i32>,
    timed_out: bool,
    expected_obligations: &[String],
) -> ParsedEngineReport {
    let mut report = ParsedEngineReport::base("cryptoverif", exit_code, timed_out);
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
        if t.starts_with("Error:")
            || t.contains("Error:")
            || lower.contains("syntax error")
            || lower.contains("fatal error")
        {
            report.errors.push(t.to_string());
        } else if t.starts_with("Warning:") || t.contains("Warning:") || lower.starts_with("warning:")
        {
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

    let mut seen = BTreeSet::new();
    let mut proved_props = BTreeSet::new();
    let mut could_not_prove_props = BTreeSet::new();
    for line in stdout.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("RESULT Proved ") {
            let prop = rest
                .split(" up to probability ")
                .next()
                .unwrap_or(rest)
                .trim()
                .to_string();
            if !seen.insert(prop.clone()) {
                report.duplicate_obligations.push(prop.clone());
            }
            proved_props.insert(prop.clone());
            if !could_not_prove_props.contains(&prop) {
                report.obligations.insert(
                    prop,
                    ObligationStatus::Proved {
                        detail: t.to_string(),
                    },
                );
            }
        } else if let Some(rest) = t.strip_prefix("RESULT Could not prove ") {
            let prop = rest
                .split(" up to probability ")
                .next()
                .unwrap_or(rest)
                .trim()
                .to_string();
            if !seen.insert(prop.clone()) {
                report.duplicate_obligations.push(prop.clone());
            }
            could_not_prove_props.insert(prop.clone());
            report.obligations.insert(
                prop,
                ObligationStatus::UnknownNoProof {
                    detail: t.to_string(),
                },
            );
        } else if t.starts_with("RESULT ") {
            report.unrecognized_lines.push(t.to_string());
        }
    }

    let contradictory: Vec<String> = proved_props
        .intersection(&could_not_prove_props)
        .cloned()
        .collect();

    for exp in expected_obligations {
        if !report.obligations.contains_key(exp) {
            report.missing_obligations.push(exp.clone());
        }
    }

    if exit_code != Some(0) {
        report.overall = OverallEngineStatus::ModelIllformed(format!(
            "cryptoverif exited with status {:?}",
            exit_code
        ));
    } else if !contradictory.is_empty() {
        report.overall = OverallEngineStatus::ModelIllformed(format!(
            "contradictory CryptoVerif RESULT lines for: {}",
            contradictory.join(", ")
        ));
    } else if !report.unrecognized_lines.is_empty() {
        report.overall = OverallEngineStatus::UnknownInconclusive(format!(
            "unrecognized CryptoVerif RESULT lines: {}",
            report.unrecognized_lines.join(" | ")
        ));
    } else if !report.duplicate_obligations.is_empty() || !report.missing_obligations.is_empty() {
        report.overall = OverallEngineStatus::UnknownInconclusive("missing-obligation".to_string());
    } else if !could_not_prove_props.is_empty()
        || report
            .obligations
            .values()
            .any(|s| matches!(s, ObligationStatus::UnknownNoProof { .. }))
    {
        report.overall = OverallEngineStatus::UnknownNoProof("CryptoVerif could not prove all queries".to_string());
    } else if expected_obligations.is_empty() {
        report.overall = OverallEngineStatus::UnknownInconclusive(
            "no expected CryptoVerif obligations".to_string(),
        );
    } else if report.obligations.is_empty() {
        report.overall = OverallEngineStatus::UnknownInconclusive("no CryptoVerif RESULT lines".to_string());
    } else {
        report.overall = OverallEngineStatus::Proved;
    }
    report
}
