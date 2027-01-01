use std::collections::BTreeMap;

use super::tamarin_witness::{
    build_tamarin_witness, extract_tamarin_lemma_section, parse_tamarin_summary_line,
};
use super::types::{
    ObligationKind, ObligationStatus, OverallEngineStatus, ParsedAttackWitness,
    ParsedEngineReport,
};

/// Parse Tamarin Prover `1.12.0` stdout/stderr fail-closed.
///
/// Matches verbatim `1.12.0` output including:
/// - `/* All wellformedness checks were successful. */` (clean — NOT a warning!)
/// - `WARNING: the following wellformedness checks failed!`
/// - `<lemma> (all-traces): verified (<N> steps)`
/// - `<lemma> (exists-trace): falsified - no trace found (<N> steps)`
/// - `<lemma> (all-traces): falsified - found trace (<N> steps)`
/// - `DiffLemma:  Observational_equivalence : verified (<N> steps)`
/// - `DiffLemma:  Observational_equivalence : falsified - found trace (<N> steps)`
/// - `<lemma> (<quant>): analysis incomplete (<N> steps)`
/// - Parse errors with `(line X, column Y):` on non-zero exit.
pub fn parse_tamarin_status(
    stdout: &str,
    stderr: &str,
    exit_code: Option<i32>,
    timed_out: bool,
    expected_obligations: &[(String, ObligationKind)],
) -> ParsedEngineReport {
    parse_tamarin_status_for_file(stdout, stderr, exit_code, timed_out, expected_obligations, None)
}

/// Parse Tamarin Prover `1.12.0` stdout/stderr fail-closed with optional `analyzed:` path binding.
///
/// When `expected_file` is `Some(exp)` and a `summary of summaries:` block is present,
/// requires at least one `analyzed: <path>` line and rejects missing or mismatched paths
/// with `OverallEngineStatus::UnknownInconclusive("Tamarin analyzed path mismatch")`.
pub fn parse_tamarin_status_for_file(
    stdout: &str,
    stderr: &str,
    exit_code: Option<i32>,
    timed_out: bool,
    expected_obligations: &[(String, ObligationKind)],
    expected_file: Option<&str>,
) -> ParsedEngineReport {
    let mut report = ParsedEngineReport::base("tamarin", exit_code, timed_out);
    let combined = format!("{stdout}\n{stderr}");

    // Version capture
    for line in combined.lines() {
        if let Some(idx) = line.find("tamarin-prover ") {
            let ver = line[idx..]
                .split(',')
                .next()
                .unwrap_or("")
                .trim()
                .to_string();
            if !ver.is_empty() {
                report.version = Some(ver);
                break;
            }
        }
    }

    if timed_out {
        report.overall = OverallEngineStatus::UnknownInconclusive("timeout".to_string());
        return report;
    }

    // Strict warning/error detection — NEVER match bare "wellformedness check"
    // because clean runs emit `/* All wellformedness checks were successful. */`.
    // Never skip warning/error inspection on lines mentioning "partial deconstructions left".
    for line in combined.lines() {
        let t = line.trim();
        let mut is_warn_or_err = false;
        if t.contains("WARNING:")
            || t.contains("wellformedness checks failed")
            || t.contains("wellformedness check failed")
            || t.contains("The analysis results might be wrong!")
            || t.contains("quit-on-warning mode selected")
        {
            report.warnings.push(t.to_string());
            is_warn_or_err = true;
        }
        if t.contains("unexpected end of input")
            || t.contains("facts must start with upper-case letters")
            || t.contains("parse error")
            || t.contains("Parse error")
            || t.contains("Syntax error")
            || t.contains("unknown builtin")
            || t.contains("Error:")
        {
            report.errors.push(t.to_string());
            is_warn_or_err = true;
        }
        if t.contains("partial deconstructions left") && !is_warn_or_err {
            report.advisories.push(t.to_string());
        }
    }

    // Non-zero exit with `(line N, column M):` diagnostic is a parse/model error.
    let has_line_col_diag = combined.lines().any(|l| {
        l.contains("(line ") && l.contains(", column ") && l.contains("):")
    });
    if exit_code != Some(0) && has_line_col_diag && report.errors.is_empty() {
        report
            .errors
            .push("Tamarin parse/wellformedness diagnostic with line/column".to_string());
    }

    let expected_map: BTreeMap<&str, ObligationKind> = expected_obligations
        .iter()
        .map(|(name, kind)| (name.as_str(), *kind))
        .collect();

    // Parse summary of summaries block
    let mut in_summary = false;
    let mut saw_summary_header = false;
    let mut analyzed_paths: Vec<String> = Vec::new();
    let mut current_side: Option<&'static str> = None;
    let has_equiv_expected = expected_obligations
        .iter()
        .any(|(_, k)| *k == ObligationKind::Equivalence);
    let mut seen_counts: BTreeMap<(Option<&'static str>, String), usize> = BTreeMap::new();
    let mut witness_list: Vec<ParsedAttackWitness> = Vec::new();

    for raw_line in stdout.lines() {
        let t = raw_line.trim();
        if t == "summary of summaries:" {
            in_summary = true;
            saw_summary_header = true;
            current_side = None;
            continue;
        }
        if !in_summary {
            continue;
        }
        if let Some(rest) = t.strip_prefix("analyzed:") {
            let p = rest.trim();
            if !p.is_empty() {
                analyzed_paths.push(p.to_string());
            }
            continue;
        }
        if let Some(side) = is_tamarin_diff_side_header(t) {
            current_side = if has_equiv_expected { Some(side) } else { None };
            continue;
        }
        if t.is_empty() || t.starts_with("====") || t.starts_with("processing time:") {
            continue;
        }
        if t.starts_with("WARNING:") {
            report.warnings.push(t.to_string());
            continue;
        }

        if let Some((lemma, quant, outcome)) = parse_tamarin_summary_line(t) {
            let is_diff_lemma = quant == "diff" || lemma == "Observational_equivalence";
            let side_key = if is_diff_lemma {
                current_side = None;
                None
            } else {
                current_side
            };
            let count_key = (side_key, lemma.clone());
            *seen_counts.entry(count_key.clone()).or_insert(0) += 1;
            if seen_counts[&count_key] > 1 {
                report.duplicate_obligations.push(lemma.clone());
            }

            let kind = expected_map.get(lemma.as_str()).copied().unwrap_or_else(|| {
                if quant == "exists-trace" {
                    ObligationKind::SanityExistsTrace
                } else if quant == "diff" {
                    ObligationKind::Equivalence
                } else {
                    ObligationKind::SecurityAllTraces
                }
            });

            // Reject quantifier spoofing (e.g. an expected `SecurityAllTraces` or
            // `Equivalence` lemma emitted/parsed with `exists-trace`).
            let quant_mismatch = match kind {
                ObligationKind::SecurityAllTraces => quant != "all-traces",
                ObligationKind::Equivalence => quant != "diff" && quant != "all-traces",
                ObligationKind::SanityExistsTrace => quant != "exists-trace",
                _ => false,
            };

            let is_equiv = kind == ObligationKind::Equivalence || is_diff_lemma;

            let status = if quant_mismatch {
                ObligationStatus::ModelIllformed {
                    reason: format!(
                        "quantifier mismatch on `{lemma}`: expected {kind:?}, got `{quant}`"
                    ),
                }
            } else if let Some(steps) = outcome.strip_prefix("verified ") {
                let detail = format!("verified {steps}");
                if kind == ObligationKind::SanityExistsTrace || quant == "exists-trace" {
                    ObligationStatus::SanityPass { detail }
                } else {
                    ObligationStatus::Proved { detail }
                }
            } else if let Some(rest) = outcome.strip_prefix("falsified - no trace found ") {
                if kind == ObligationKind::SanityExistsTrace || quant == "exists-trace" {
                    ObligationStatus::SanityFail {
                        detail: format!("falsified - no trace found {rest}"),
                    }
                } else {
                    ObligationStatus::ModelIllformed {
                        reason: format!("unexpected no-trace result on {lemma}: {outcome}"),
                    }
                }
            } else if let Some(rest) = outcome.strip_prefix("falsified - found trace ") {
                if kind == ObligationKind::SanityExistsTrace || quant == "exists-trace" {
                    ObligationStatus::SanityPass {
                        detail: format!("falsified - found trace {rest}"),
                    }
                } else {
                    let excerpt = extract_tamarin_lemma_section(stdout, &lemma);
                    let witness = build_tamarin_witness(&lemma, &quant, is_equiv, &excerpt);
                    witness_list.push(witness.clone());
                    ObligationStatus::CandidateBurnt {
                        detail: format!("falsified - found trace {rest}"),
                        witness: Some(witness),
                    }
                }
            } else if outcome.starts_with("analysis incomplete") {
                ObligationStatus::UnknownInconclusive { reason: outcome }
            } else {
                report.unrecognized_lines.push(t.to_string());
                ObligationStatus::UnknownInconclusive {
                    reason: format!("unrecognized Tamarin outcome: {outcome}"),
                }
            };

            let should_replace = match report.obligations.get(&lemma) {
                None => true,
                Some(prev) => {
                    tamarin_status_severity(&status) >= tamarin_status_severity(prev)
                }
            };
            if should_replace {
                report.obligations.insert(lemma, status);
            }
        } else {
            report.unrecognized_lines.push(t.to_string());
        }
    }

    // Check 1-to-1 obligation accounting
    for (name, kind) in expected_obligations {
        if !report.obligations.contains_key(name) {
            report.missing_obligations.push(name.clone());
        } else if has_equiv_expected && *kind != ObligationKind::Equivalence {
            if !seen_counts.contains_key(&(Some("LHS"), name.clone())) {
                report.missing_obligations.push(format!("{name} (missing LHS)"));
            }
            if !seen_counts.contains_key(&(Some("RHS"), name.clone())) {
                report.missing_obligations.push(format!("{name} (missing RHS)"));
            }
        }
    }

    // Fail-closed aggregate decision
    report.overall = decide_overall_tamarin(
        &report,
        saw_summary_header,
        expected_obligations,
        expected_file,
        &analyzed_paths,
        witness_list,
    );
    report
}

fn is_tamarin_diff_side_header(t: &str) -> Option<&'static str> {
    let prefix = t.strip_suffix(':')?;
    match prefix.trim() {
        "LHS" => Some("LHS"),
        "RHS" => Some("RHS"),
        _ => None,
    }
}

fn tamarin_status_severity(status: &ObligationStatus) -> u8 {
    match status {
        ObligationStatus::Proved { .. } | ObligationStatus::SanityPass { .. } => 0,
        ObligationStatus::UnknownNoProof { .. } | ObligationStatus::UnknownInconclusive { .. } => 1,
        ObligationStatus::Admitted { .. } => 2,
        ObligationStatus::CandidateBurnt { .. } => 3,
        ObligationStatus::SanityFail { .. } | ObligationStatus::ModelIllformed { .. } => 4,
    }
}

fn tamarin_analyzed_path_matches(analyzed: &str, expected: &str) -> bool {
    use std::path::{Component, Path};
    let a_str = analyzed.trim();
    let e_str = expected.trim();
    if a_str.is_empty() || e_str.is_empty() {
        return false;
    }
    let a = Path::new(a_str);
    let e = Path::new(e_str);
    let a_comps: Vec<Component<'_>> = a.components().collect();
    let e_comps: Vec<Component<'_>> = e.components().collect();
    if a_comps == e_comps {
        return true;
    }
    // If both paths are absolute, require exact component equality (no cross-dir match).
    if a.is_absolute() && e.is_absolute() {
        return false;
    }
    // If expected is a bare filename (no directory component), match on basename.
    let e_is_bare = e.parent().is_none_or(|p| p.as_os_str().is_empty());
    let a_is_bare = a.parent().is_none_or(|p| p.as_os_str().is_empty());
    if e_is_bare || a_is_bare {
        return a.file_name().is_some() && a.file_name() == e.file_name();
    }
    // Otherwise both have directory components; match canonical component suffix.
    a_comps.ends_with(&e_comps) || e_comps.ends_with(&a_comps)
}

fn decide_overall_tamarin(
    report: &ParsedEngineReport,
    saw_summary_header: bool,
    expected_obligations: &[(String, ObligationKind)],
    expected_file: Option<&str>,
    analyzed_paths: &[String],
    witnesses: Vec<ParsedAttackWitness>,
) -> OverallEngineStatus {
    if !report.warnings.is_empty() {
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
            "vacuous/unreachable sanity lemma(s): {}",
            failed.join(", ")
        ));
    }
    if report
        .obligations
        .values()
        .any(|s| matches!(s, ObligationStatus::ModelIllformed { .. }))
    {
        let reasons: Vec<String> = report
            .obligations
            .iter()
            .filter_map(|(k, v)| match v {
                ObligationStatus::ModelIllformed { reason } => Some(format!("{k}: {reason}")),
                _ => None,
            })
            .collect();
        return OverallEngineStatus::ModelIllformed(reasons.join("; "));
    }
    if report.exit_code != Some(0) {
        return OverallEngineStatus::ModelIllformed(format!(
            "tamarin exited with non-zero status {:?}",
            report.exit_code
        ));
    }
    if !saw_summary_header {
        return OverallEngineStatus::UnknownInconclusive(
            "missing `summary of summaries:` block (truncated or unrecognized output)".to_string(),
        );
    }
    if let Some(exp) = expected_file {
        if analyzed_paths.is_empty()
            || !analyzed_paths
                .iter()
                .all(|p| tamarin_analyzed_path_matches(p, exp))
        {
            return OverallEngineStatus::UnknownInconclusive(
                "Tamarin analyzed path mismatch".to_string(),
            );
        }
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
        .any(|s| matches!(s, ObligationStatus::UnknownInconclusive { .. }))
    {
        let reasons: Vec<String> = report
            .obligations
            .iter()
            .filter_map(|(k, v)| match v {
                ObligationStatus::UnknownInconclusive { reason } => Some(format!("{k}: {reason}")),
                _ => None,
            })
            .collect();
        return OverallEngineStatus::UnknownInconclusive(reasons.join("; "));
    }
    if report.obligations.is_empty() {
        return OverallEngineStatus::UnknownInconclusive("zero obligations reported".to_string());
    }
    // Verify every expected obligation resolved to the exact status required by its kind.
    for (name, kind) in expected_obligations {
        match (kind, report.obligations.get(name)) {
            (
                ObligationKind::SecurityAllTraces | ObligationKind::Equivalence,
                Some(ObligationStatus::Proved { .. }),
            ) => {}
            (
                ObligationKind::SanityExistsTrace,
                Some(ObligationStatus::SanityPass { .. }),
            ) => {}
            (_, actual) => {
                return OverallEngineStatus::ModelIllformed(format!(
                    "obligation `{name}` expected {kind:?} proved/sanity-pass, got {actual:?}"
                ));
            }
        }
    }
    OverallEngineStatus::Proved
}
