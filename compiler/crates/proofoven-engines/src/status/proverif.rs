use std::collections::{BTreeMap, BTreeSet};

use super::proverif_match::{
    build_proverif_witness, extract_proverif_trace_section, find_matching_proverif_key,
    normalize_proverif_query,
};
use super::types::{
    ObligationKind, ObligationStatus, OverallEngineStatus, ParsedAttackWitness,
    ParsedEngineReport,
};

fn is_fatal_proverif_warning(line: &str) -> bool {
    let mut search = line;
    while let Some(idx) = search.find("Warning:") {
        let prefix = &search[..idx];
        let is_start_or_space = idx == 0 || prefix.ends_with(|c: char| c.is_whitespace());
        if is_start_or_space {
            return true;
        }
        search = &search[idx + "Warning:".len()..];
    }
    false
}

/// Parse ProVerif `2.05` stdout/stderr fail-closed.
///
/// Matches verbatim `2.05` output including:
/// - `Query not attacker(s_ok[]) is true.` / `is false.` / `cannot be proved.`
/// - `Query not event(Done) is false.` / `Query not event(Never) is true.`
/// - `Observational equivalence is true.` / `cannot be proved.`
/// - `RESULT <q> is true.` / `is false.` / `cannot be proved.`
/// - Advisory `Termination warning: ...` (NOT fatal!)
/// - Fatal `Warning:` (NOT preceded by `Termination `)
/// - Syntax/type errors (`Error: Syntax error.`, exit `2`).
pub fn parse_proverif_status(
    stdout: &str,
    stderr: &str,
    exit_code: Option<i32>,
    timed_out: bool,
    expected_obligations: &[(String, ObligationKind)],
    allow_axioms: bool,
) -> ParsedEngineReport {
    let mut report = ParsedEngineReport::base("proverif", exit_code, timed_out);
    let combined = format!("{stdout}\n{stderr}");

    if timed_out {
        report.overall = OverallEngineStatus::UnknownInconclusive("timeout".to_string());
        return report;
    }

    let all_equiv = !expected_obligations.is_empty()
        && expected_obligations
            .iter()
            .all(|(_, kind)| *kind == ObligationKind::Equivalence);
    let mut has_fatal_warning = false;
    let mut has_term_warning = false;
    let mut admitted_axioms = Vec::new();
    for line in combined.lines() {
        let t = line.trim();
        let is_pure_termination_advisory = t.starts_with("Termination warning:")
            && !t.contains("Error:")
            && !t.contains("Syntax error")
            && !t.contains("Fatal error:")
            && !t.contains("Warning:");
        if is_pure_termination_advisory {
            if all_equiv {
                report.advisories.push(t.to_string());
            } else {
                report.warnings.push(t.to_string());
                has_term_warning = true;
            }
            continue;
        }
        if is_fatal_proverif_warning(t) {
            report.warnings.push(t.to_string());
            has_fatal_warning = true;
        }
        if t.contains("Error:")
            || t.contains("Error: Syntax error")
            || t.contains("Syntax error")
            || t.contains("Fatal error:")
        {
            report.errors.push(t.to_string());
        }
        if !allow_axioms && (t.starts_with("Axiom ") || t.starts_with("RESULT Axiom ")) {
            admitted_axioms.push(t.to_string());
        }
    }

    // Parse Verification summary block if present; otherwise fall back to RESULT lines.
    // Do NOT break at `----` delimiters so trailing `cannot be proved.` / `is false.`
    // entries are never dropped.
    let mut summary_entries: Vec<(String, String)> = Vec::new();
    let mut in_summary = false;
    let mut saw_summary = false;

    for raw in stdout.lines() {
        let t = raw.trim();
        if t == "Verification summary:" {
            in_summary = true;
            saw_summary = true;
            continue;
        }
        if !in_summary {
            continue;
        }
        if t.starts_with("----") || t.is_empty() {
            continue;
        }
        if let Some((q, status)) = parse_proverif_outcome_line(t, false) {
            summary_entries.push((q, status));
        } else {
            report.unrecognized_lines.push(t.to_string());
        }
    }

    if !saw_summary {
        for raw in stdout.lines() {
            let t = raw.trim();
            if t.starts_with("RESULT ") {
                if let Some((q, status)) = parse_proverif_outcome_line(t, true) {
                    summary_entries.push((q, status));
                } else {
                    report.unrecognized_lines.push(t.to_string());
                }
            }
        }
    }

    // Map expected obligations by normalized key as well as exact key.
    let mut remaining_expected: BTreeMap<String, ObligationKind> = expected_obligations
        .iter()
        .map(|(k, v)| (k.clone(), *v))
        .collect();
    let mut seen_keys: BTreeSet<String> = BTreeSet::new();
    let mut witnesses: Vec<ParsedAttackWitness> = Vec::new();

    for (raw_query, outcome) in summary_entries {
        let matched_key =
            find_matching_proverif_key(&raw_query, &remaining_expected, expected_obligations);
        let key = matched_key.clone().unwrap_or_else(|| normalize_proverif_query(&raw_query));

        if !seen_keys.insert(key.clone()) {
            report.duplicate_obligations.push(key.clone());
        }
        let kind = remaining_expected.remove(&key).unwrap_or_else(|| {
            if key == "Observational equivalence" {
                ObligationKind::Equivalence
            } else {
                ObligationKind::SecurityAllTraces
            }
        });

        let status = match outcome.as_str() {
            "is true." => {
                if kind == ObligationKind::ReachabilityQuery {
                    ObligationStatus::SanityFail {
                        detail: format!("Query {raw_query} is true (event unreachable/vacuous)"),
                    }
                } else {
                    ObligationStatus::Proved {
                        detail: format!("{raw_query} is true."),
                    }
                }
            }
            "is false." => {
                if kind == ObligationKind::ReachabilityQuery {
                    ObligationStatus::SanityPass {
                        detail: format!("Query {raw_query} is false (reachable)"),
                    }
                } else {
                    let excerpt = extract_proverif_trace_section(stdout, &raw_query);
                    let witness = build_proverif_witness(&key, &raw_query, &excerpt);
                    witnesses.push(witness.clone());
                    ObligationStatus::CandidateBurnt {
                        detail: format!("{raw_query} is false."),
                        witness: Some(witness),
                    }
                }
            }
            "cannot be proved." => {
                // Guard P1: strictly UNKNOWN(NO-PROOF), NEVER Burnt or Proved!
                ObligationStatus::UnknownNoProof {
                    detail: format!("{raw_query} cannot be proved."),
                }
            }
            other => {
                report
                    .unrecognized_lines
                    .push(format!("{raw_query} {other}"));
                ObligationStatus::UnknownInconclusive {
                    reason: format!("unrecognized ProVerif outcome: {other}"),
                }
            }
        };
        report.obligations.insert(key, status);
    }

    for (expected_key, _) in expected_obligations {
        if !report.obligations.contains_key(expected_key) {
            report.missing_obligations.push(expected_key.clone());
        }
    }

    report.overall = decide_overall_proverif(
        &report,
        saw_summary,
        expected_obligations,
        has_fatal_warning,
        has_term_warning,
        all_equiv,
        admitted_axioms,
        witnesses,
    );
    report
}

fn decide_overall_proverif(
    report: &ParsedEngineReport,
    saw_summary: bool,
    expected_obligations: &[(String, ObligationKind)],
    has_fatal_warning: bool,
    has_term_warning: bool,
    all_equiv: bool,
    admitted_axioms: Vec<String>,
    witnesses: Vec<ParsedAttackWitness>,
) -> OverallEngineStatus {
    if !admitted_axioms.is_empty() {
        return OverallEngineStatus::Admitted(admitted_axioms);
    }
    if has_fatal_warning {
        return OverallEngineStatus::ModelIllformed(report.warnings.join("; "));
    }
    if !report.errors.is_empty() {
        return OverallEngineStatus::ModelIllformed(report.errors.join("; "));
    }
    if report
        .obligations
        .values()
        .any(|s| matches!(s, ObligationStatus::SanityFail { .. }))
    {
        let failed: Vec<String> = report
            .obligations
            .iter()
            .filter_map(|(k, v)| match v {
                ObligationStatus::SanityFail { detail } => Some(format!("{k}: {detail}")),
                _ => None,
            })
            .collect();
        return OverallEngineStatus::ModelIllformed(format!(
            "vacuous/unreachable ProVerif event(s): {}",
            failed.join(", ")
        ));
    }
    if report.exit_code != Some(0) {
        return OverallEngineStatus::ModelIllformed(format!(
            "proverif exited with non-zero status {:?}",
            report.exit_code
        ));
    }
    if !saw_summary {
        return OverallEngineStatus::UnknownInconclusive(
            "missing `Verification summary:` block (truncated or unrecognized output)".to_string(),
        );
    }
    if !report.duplicate_obligations.is_empty() {
        return OverallEngineStatus::UnknownInconclusive(format!(
            "duplicate obligations: {}",
            report.duplicate_obligations.join(", ")
        ));
    }
    if !report.missing_obligations.is_empty() {
        return OverallEngineStatus::UnknownInconclusive(format!(
            "missing-obligation: {}",
            report.missing_obligations.join(", ")
        ));
    }
    if !report.unrecognized_lines.is_empty() {
        return OverallEngineStatus::UnknownInconclusive(format!(
            "unrecognized summary lines: {}",
            report.unrecognized_lines.join(" | ")
        ));
    }
    if !witnesses.is_empty() {
        return OverallEngineStatus::CandidateBurnt(witnesses);
    }
    if report
        .obligations
        .values()
        .any(|s| matches!(s, ObligationStatus::UnknownNoProof { .. }))
    {
        let items: Vec<String> = report
            .obligations
            .iter()
            .filter_map(|(k, v)| match v {
                ObligationStatus::UnknownNoProof { detail } => Some(format!("{k}: {detail}")),
                _ => None,
            })
            .collect();
        return OverallEngineStatus::UnknownNoProof(items.join("; "));
    }
    if report
        .obligations
        .values()
        .any(|s| matches!(s, ObligationStatus::UnknownInconclusive { .. }))
    {
        return OverallEngineStatus::UnknownInconclusive("inconclusive query".to_string());
    }
    if report.obligations.is_empty() {
        return OverallEngineStatus::UnknownInconclusive("zero obligations reported".to_string());
    }
    for (name, kind) in expected_obligations {
        match (kind, report.obligations.get(name)) {
            (
                ObligationKind::SecurityAllTraces | ObligationKind::Equivalence,
                Some(ObligationStatus::Proved { .. }),
            ) => {}
            (
                ObligationKind::ReachabilityQuery,
                Some(ObligationStatus::SanityPass { .. }),
            ) => {}
            (_, actual) => {
                return OverallEngineStatus::ModelIllformed(format!(
                    "obligation `{name}` expected {kind:?} proved/sanity-pass, got {actual:?}"
                ));
            }
        }
    }
    if has_term_warning && !all_equiv {
        return OverallEngineStatus::UnknownInconclusive(
            "ProVerif emitted Termination warning on non-equivalence proof".to_string(),
        );
    }
    OverallEngineStatus::Proved
}

fn parse_proverif_outcome_line(line: &str, is_result_prefix: bool) -> Option<(String, String)> {
    let body = if is_result_prefix {
        line.strip_prefix("RESULT ")?.trim()
    } else if let Some(rest) = line.strip_prefix("Query ") {
        rest.trim()
    } else if line.starts_with("Observational equivalence ")
        || line.starts_with("Non-interference ")
        || line.starts_with("Weak secret ")
    {
        line
    } else {
        return None;
    };

    for suffix in [" is true.", " is false.", " cannot be proved."] {
        if let Some(q) = body.strip_suffix(suffix) {
            return Some((q.trim().to_string(), suffix.trim().to_string()));
        }
    }
    None
}
