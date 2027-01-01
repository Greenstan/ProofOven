//! Fail-closed external engine status parsers (`models/status_vocabulary.md`).
//!
//! Enforces the §1.1 / §3 invariants across all reference adapters:
//! 1. 1-to-1 obligation accounting (missing or duplicate obligations fail closed).
//! 2. Zero-trust exit codes (`0` alone never suffices; non-zero always blocks `Proved`).
//! 3. Unrecognized output / unexpected warnings fail closed (`ModelIllformed` or
//!    `UnknownInconclusive`, never `Proved` or `Burnt`).
//! 4. Structured `ParsedAttackWitness` extraction for independent replay.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Class of obligation emitted to an external verifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ObligationKind {
    SecurityAllTraces,
    SanityExistsTrace,
    Equivalence,
    ReachabilityQuery,
    SmtVc,
    SmtContextCheck,
    LeanDecl,
    CryptoVerifQuery,
}

/// High-level category of a parsed counterexample witness.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum WitnessKind {
    Secrecy {
        term: String,
    },
    Agreement {
        property: String,
        role: String,
        term: Option<String>,
    },
    KeystreamReuse {
        key: String,
        nonce: String,
    },
    EquivalenceDivergence,
    SmtSat {
        model: String,
    },
    Generic,
}

/// Structured attack witness extracted from a reference engine's falsification output.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParsedAttackWitness {
    pub engine: String,
    pub property: String,
    pub kind: WitnessKind,
    pub attacker_term: Option<String>,
    pub trace_lines: Vec<String>,
    pub raw_excerpt: String,
}

/// Parsed status for one individual obligation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum ObligationStatus {
    Proved {
        detail: String,
    },
    CandidateBurnt {
        detail: String,
        witness: Option<ParsedAttackWitness>,
    },
    SanityPass {
        detail: String,
    },
    SanityFail {
        detail: String,
    },
    UnknownNoProof {
        detail: String,
    },
    UnknownInconclusive {
        reason: String,
    },
    Admitted {
        items: Vec<String>,
    },
    ModelIllformed {
        reason: String,
    },
}

/// Aggregate verdict returned by a single external engine parser.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", content = "data", rename_all = "snake_case")]
pub enum OverallEngineStatus {
    Proved,
    CandidateBurnt(Vec<ParsedAttackWitness>),
    UnknownNoProof(String),
    UnknownInconclusive(String),
    Admitted(Vec<String>),
    ModelIllformed(String),
    Unsupported(String),
}

/// Full fail-closed parsed report for one external tool invocation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParsedEngineReport {
    pub engine: String,
    pub version: Option<String>,
    pub exit_code: Option<i32>,
    pub timed_out: bool,
    pub obligations: BTreeMap<String, ObligationStatus>,
    pub missing_obligations: Vec<String>,
    pub duplicate_obligations: Vec<String>,
    pub warnings: Vec<String>,
    pub errors: Vec<String>,
    pub advisories: Vec<String>,
    pub unrecognized_lines: Vec<String>,
    pub overall: OverallEngineStatus,
}

impl ParsedEngineReport {
    fn base(engine: &str, exit_code: Option<i32>, timed_out: bool) -> Self {
        Self {
            engine: engine.to_string(),
            version: None,
            exit_code,
            timed_out,
            obligations: BTreeMap::new(),
            missing_obligations: Vec::new(),
            duplicate_obligations: Vec::new(),
            warnings: Vec::new(),
            errors: Vec::new(),
            advisories: Vec::new(),
            unrecognized_lines: Vec::new(),
            overall: OverallEngineStatus::UnknownInconclusive("not parsed".to_string()),
        }
    }
}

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

/// Parse one Tamarin summary line into `(lemma_name, quantifier, outcome)`.
/// Supports regular lemmas (`all-traces`, `exists-trace`, `diff`),
/// `DiffLemma:  Observational_equivalence : ...` (with optional whitespace before `:`),
/// and `Observational_equivalence ...`.
fn parse_tamarin_summary_line(line: &str) -> Option<(String, String, String)> {
    if let Some((prefix, rest)) = line.split_once(':') {
        if prefix.trim() == "DiffLemma" {
            let rest = rest.trim();
            let (lemma_part, outcome) = rest.split_once(':')?;
            let lemma_part = lemma_part.trim();
            let outcome = outcome.trim();
            if lemma_part.is_empty() || outcome.is_empty() {
                return None;
            }
            if let Some(open) = lemma_part.find(" (") {
                let lemma = lemma_part[..open].trim();
                let quant = lemma_part[open + 2..].strip_suffix(')')?.trim();
                if lemma.is_empty()
                    || lemma.contains(' ')
                    || !matches!(quant, "diff" | "all-traces" | "exists-trace")
                {
                    return None;
                }
                return Some((lemma.to_string(), quant.to_string(), outcome.to_string()));
            }
            if lemma_part.contains(' ') {
                return None;
            }
            return Some((
                lemma_part.to_string(),
                "diff".to_string(),
                outcome.to_string(),
            ));
        }
    }
    if let Some(rest) = line.strip_prefix("Observational_equivalence") {
        let rest = rest.trim_start();
        if let Some(outcome) = rest.strip_prefix(':') {
            let outcome = outcome.trim();
            if outcome.is_empty() {
                return None;
            }
            return Some((
                "Observational_equivalence".to_string(),
                "diff".to_string(),
                outcome.to_string(),
            ));
        }
    }
    // `<lemma> (<quant>): <outcome>`
    let open = line.find(" (")?;
    let lemma = line[..open].trim();
    if lemma.is_empty() || lemma.contains(' ') {
        return None;
    }
    let after_open = &line[open + 2..];
    let close = after_open.find("):")?;
    let quant = after_open[..close].trim();
    if quant != "all-traces" && quant != "exists-trace" && quant != "diff" {
        return None;
    }
    let outcome = after_open[close + 2..].trim();
    if outcome.is_empty() {
        return None;
    }
    Some((lemma.to_string(), quant.to_string(), outcome.to_string()))
}

fn extract_tamarin_lemma_section(stdout: &str, lemma: &str) -> String {
    let header_a = format!("lemma {lemma}:");
    let header_b = format!("diffLemma {lemma}:");
    let mut capturing = false;
    let mut lines = Vec::new();
    for line in stdout.lines() {
        let t = line.trim();
        if t.starts_with(&header_a) || t.starts_with(&header_b) {
            capturing = true;
            lines.push(line);
            continue;
        }
        if capturing {
            if t.starts_with("lemma ")
                || t.starts_with("diffLemma ")
                || t.starts_with("/* All wellformedness")
                || t.starts_with("end")
                || t == "summary of summaries:"
            {
                break;
            }
            lines.push(line);
            if lines.len() >= 120 {
                break;
            }
        }
    }
    lines.join("\n")
}

fn build_tamarin_witness(
    lemma: &str,
    quant: &str,
    is_equiv: bool,
    excerpt: &str,
) -> ParsedAttackWitness {
    let trace_lines: Vec<String> = excerpt
        .lines()
        .map(str::trim)
        .filter(|l| {
            l.starts_with("solve(")
                || l.starts_with("case ")
                || l.starts_with("SOLVED")
                || l.starts_with("by ")
        })
        .map(ToOwned::to_owned)
        .collect();

    let attacker_term = excerpt.lines().find_map(|l| {
        let t = l.trim();
        if let Some(idx) = t.find("!KU(") {
            let after = &t[idx + 4..];
            let end = after.find(')')?;
            return Some(after[..end].trim().to_string());
        }
        None
    });

    let kind = if is_equiv || quant == "diff" || lemma == "Observational_equivalence" {
        WitnessKind::EquivalenceDivergence
    } else if lemma.starts_with("keystream_unique") {
        WitnessKind::KeystreamReuse {
            key: "derived_key".to_string(),
            nonce: "pn".to_string(),
        }
    } else if lemma.starts_with("sec_") {
        let term = lemma.trim_start_matches("sec_").to_string();
        WitnessKind::Secrecy { term }
    } else if lemma.starts_with("inj_agree") || lemma.starts_with("agree_") {
        WitnessKind::Agreement {
            property: lemma.to_string(),
            role: lemma.to_string(),
            term: attacker_term.clone(),
        }
    } else {
        WitnessKind::Generic
    };

    ParsedAttackWitness {
        engine: "tamarin".to_string(),
        property: lemma.to_string(),
        kind,
        attacker_term,
        trace_lines,
        raw_excerpt: excerpt.to_string(),
    }
}

/// Normalize ProVerif query strings so `Query not attacker(s_ok[]) is true.` and
/// `Query not event(Never) is true.` map cleanly to emitted obligation identifiers.
fn normalize_proverif_query(q: &str) -> String {
    let mut s = q.trim().to_string();
    if let Some(rest) = s.strip_prefix("not ") {
        s = rest.trim().to_string();
    }
    // Strip outer balanced parens if `not (...)`
    if s.starts_with('(') && s.ends_with(')') && has_matching_outer_parens(&s) {
        s = s[1..s.len() - 1].trim().to_string();
    }
    s = s.replace("[]", "");
    s = s.replace("()", "");
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn has_matching_outer_parens(s: &str) -> bool {
    let mut depth = 0i32;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 && i < s.len() - 1 {
                    return false;
                }
            }
            _ => {}
        }
    }
    depth == 0
}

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

#[derive(Debug, Clone, PartialEq, Eq)]
enum PvTerm {
    Ident(String),
    Const(String),
    Call(String, Vec<PvTerm>),
    Tuple(Vec<PvTerm>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum PvFormula {
    Equivalence,
    Implies(Box<PvFormula>, Box<PvFormula>),
    Or(Vec<PvFormula>),
    And(Vec<PvFormula>),
    Not(Box<PvFormula>),
    Event {
        injective: bool,
        name: String,
        args: Vec<PvTerm>,
    },
    Attacker(Vec<PvTerm>),
    Eq(PvTerm, PvTerm),
    Neq(PvTerm, PvTerm),
}

fn is_ident_start(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '\''
}

struct PvParser<'a> {
    input: &'a str,
    pos: usize,
    implies_seen: bool,
}

impl<'a> PvParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            input,
            pos: 0,
            implies_seen: false,
        }
    }

    fn rest(&self) -> &'a str {
        &self.input[self.pos..]
    }

    fn skip_ws(&mut self) {
        while let Some(ch) = self.rest().chars().next() {
            if ch.is_whitespace() {
                self.pos += ch.len_utf8();
            } else {
                break;
            }
        }
    }

    fn eat_str(&mut self, s: &str) -> bool {
        if self.rest().starts_with(s) {
            self.pos += s.len();
            true
        } else {
            false
        }
    }

    fn eat_keyword(&mut self, kw: &str) -> bool {
        let rest = self.rest();
        if !rest.starts_with(kw) {
            return false;
        }
        let after = &rest[kw.len()..];
        if after
            .chars()
            .next()
            .is_some_and(|c| is_ident_char(c) || c == '-')
        {
            return false;
        }
        self.pos += kw.len();
        true
    }

    fn parse_ident(&mut self) -> Option<String> {
        self.skip_ws();
        let rest = self.rest();
        let mut chars = rest.chars();
        let first = chars.next()?;
        if !is_ident_start(first) {
            return None;
        }
        let mut end = first.len_utf8();
        for ch in chars {
            if is_ident_char(ch) {
                end += ch.len_utf8();
            } else {
                break;
            }
        }
        let ident = rest[..end].to_string();
        self.pos += end;
        Some(ident)
    }

    fn parse_formula(&mut self) -> Option<PvFormula> {
        let f = self.parse_implies()?;
        self.skip_ws();
        if self.pos != self.input.len() {
            return None;
        }
        Some(f)
    }

    fn parse_implies(&mut self) -> Option<PvFormula> {
        let lhs = self.parse_or()?;
        self.skip_ws();
        if self.eat_str("==>") {
            if self.implies_seen {
                return None;
            }
            self.implies_seen = true;
            let rhs = self.parse_or()?;
            self.skip_ws();
            if self.rest().starts_with("==>") {
                return None;
            }
            Some(PvFormula::Implies(Box::new(lhs), Box::new(rhs)))
        } else {
            Some(lhs)
        }
    }

    fn parse_or(&mut self) -> Option<PvFormula> {
        let mut items = vec![self.parse_and()?];
        loop {
            self.skip_ws();
            if self.eat_str("||") {
                items.push(self.parse_and()?);
            } else {
                break;
            }
        }
        if items.len() == 1 {
            items.pop()
        } else {
            Some(PvFormula::Or(items))
        }
    }

    fn parse_and(&mut self) -> Option<PvFormula> {
        let mut items = vec![self.parse_not()?];
        loop {
            self.skip_ws();
            if self.eat_str("&&") {
                items.push(self.parse_not()?);
            } else {
                break;
            }
        }
        if items.len() == 1 {
            items.pop()
        } else {
            Some(PvFormula::And(items))
        }
    }

    fn parse_not(&mut self) -> Option<PvFormula> {
        self.skip_ws();
        if self.eat_keyword("not") {
            let inner = self.parse_not()?;
            Some(PvFormula::Not(Box::new(inner)))
        } else {
            self.parse_primary()
        }
    }

    fn parse_primary(&mut self) -> Option<PvFormula> {
        self.skip_ws();
        if self.rest().starts_with('(') {
            // Try parenthesized formula first; fall back to parenthesized term comparison
            // (e.g. `(a, b) = (x, y)` or `(x) <> y`).
            let saved_pos = self.pos;
            let saved_imp = self.implies_seen;
            self.pos += 1;
            if let Some(inner) = self.parse_implies() {
                self.skip_ws();
                if self.eat_str(")") {
                    let after_pos = self.pos;
                    let after_imp = self.implies_seen;
                    self.skip_ws();
                    let next_is_cmp = self.rest().starts_with("<>")
                        || (self.rest().starts_with('=')
                            && !self.rest().starts_with("==>")
                            && !self.rest().starts_with("=="));
                    if !next_is_cmp {
                        self.pos = after_pos;
                        self.implies_seen = after_imp;
                        return Some(inner);
                    }
                }
            }
            self.pos = saved_pos;
            self.implies_seen = saved_imp;
            return self.parse_comparison();
        }

        let saved_pos = self.pos;
        if self.eat_keyword("inj-event") {
            self.skip_ws();
            if self.eat_str("(") {
                return self.parse_event_body(true);
            }
            self.pos = saved_pos;
        } else if self.eat_keyword("event") {
            self.skip_ws();
            if self.eat_str("(") {
                return self.parse_event_body(false);
            }
            self.pos = saved_pos;
        } else if self.eat_keyword("attacker") {
            self.skip_ws();
            if self.eat_str("(") {
                let args = self.parse_term_list(false)?;
                self.skip_ws();
                if !self.eat_str(")") {
                    return None;
                }
                return Some(PvFormula::Attacker(args));
            }
            self.pos = saved_pos;
        }

        self.parse_comparison()
    }

    fn parse_event_body(&mut self, injective: bool) -> Option<PvFormula> {
        let name = self.parse_ident()?;
        self.skip_ws();
        let args = if self.eat_str("(") {
            let list = self.parse_term_list(true)?;
            self.skip_ws();
            if !self.eat_str(")") {
                return None;
            }
            list
        } else {
            Vec::new()
        };
        self.skip_ws();
        if !self.eat_str(")") {
            return None;
        }
        Some(PvFormula::Event {
            injective,
            name,
            args,
        })
    }

    fn parse_comparison(&mut self) -> Option<PvFormula> {
        let lhs = self.parse_term()?;
        self.skip_ws();
        if self.eat_str("<>") {
            let rhs = self.parse_term()?;
            Some(PvFormula::Neq(lhs, rhs))
        } else if self.rest().starts_with('=')
            && !self.rest().starts_with("==>")
            && !self.rest().starts_with("==")
        {
            self.pos += 1;
            let rhs = self.parse_term()?;
            Some(PvFormula::Eq(lhs, rhs))
        } else {
            None
        }
    }

    fn parse_term_list(&mut self, allow_empty: bool) -> Option<Vec<PvTerm>> {
        self.skip_ws();
        if self.rest().starts_with(')') {
            return if allow_empty {
                Some(Vec::new())
            } else {
                None
            };
        }
        let mut items = vec![self.parse_term()?];
        loop {
            self.skip_ws();
            if self.eat_str(",") {
                items.push(self.parse_term()?);
            } else {
                break;
            }
        }
        Some(items)
    }

    fn parse_term(&mut self) -> Option<PvTerm> {
        self.skip_ws();
        if self.eat_str("(") {
            let mut items = self.parse_term_list(false)?;
            self.skip_ws();
            if !self.eat_str(")") {
                return None;
            }
            return if items.len() == 1 {
                items.pop()
            } else {
                Some(PvTerm::Tuple(items))
            };
        }
        let name = self.parse_ident()?;
        self.skip_ws();
        if self.eat_str("(") {
            let args = self.parse_term_list(true)?;
            self.skip_ws();
            if !self.eat_str(")") {
                return None;
            }
            Some(PvTerm::Call(name, args))
        } else if self.eat_str("[") {
            self.skip_ws();
            if !self.eat_str("]") {
                return None;
            }
            Some(PvTerm::Const(name))
        } else {
            Some(PvTerm::Ident(name))
        }
    }
}

fn parse_proverif_formula(q: &str) -> Option<PvFormula> {
    let cleaned = q
        .trim()
        .trim_end_matches(|c: char| c == '.' || c == ';' || c.is_whitespace());
    if cleaned.is_empty() {
        return None;
    }
    if cleaned.split_whitespace().collect::<Vec<_>>().join(" ") == "Observational equivalence" {
        return Some(PvFormula::Equivalence);
    }
    PvParser::new(cleaned).parse_formula()
}

fn pv_formula_uses_alpha_vars(f: &PvFormula) -> bool {
    match f {
        PvFormula::Implies(..) | PvFormula::Event { .. } => true,
        PvFormula::Or(items) | PvFormula::And(items) => {
            items.iter().any(pv_formula_uses_alpha_vars)
        }
        PvFormula::Not(inner) => pv_formula_uses_alpha_vars(inner),
        PvFormula::Equivalence
        | PvFormula::Attacker(_)
        | PvFormula::Eq(..)
        | PvFormula::Neq(..) => false,
    }
}

fn alpha_normalize_pv_term(term: &PvTerm, var_map: &mut Option<BTreeMap<String, String>>) -> PvTerm {
    match term {
        PvTerm::Ident(v) => {
            if let Some(map) = var_map.as_mut() {
                let next_idx = map.len();
                let canon = map
                    .entry(v.clone())
                    .or_insert_with(|| format!("$v{next_idx}"))
                    .clone();
                PvTerm::Ident(canon)
            } else {
                PvTerm::Ident(v.clone())
            }
        }
        PvTerm::Const(c) => {
            if var_map.is_some() {
                // Inside Event/Implies formulas, keep `ident[]` name constants verbatim
                // so `k1[]` and `k2[]` can never alpha-rename to the same `$v`.
                PvTerm::Const(c.clone())
            } else {
                // In bare `attacker(...)` formulas with no Event/Implies, match ProVerif's
                // `attacker(s[])` output against expected `attacker(s)` while keeping exact names.
                PvTerm::Ident(c.clone())
            }
        }
        PvTerm::Call(name, args) => PvTerm::Call(
            name.clone(),
            args.iter()
                .map(|a| alpha_normalize_pv_term(a, var_map))
                .collect(),
        ),
        PvTerm::Tuple(items) => PvTerm::Tuple(
            items
                .iter()
                .map(|t| alpha_normalize_pv_term(t, var_map))
                .collect(),
        ),
    }
}

fn alpha_normalize_pv_formula_inner(
    f: &PvFormula,
    var_map: &mut Option<BTreeMap<String, String>>,
) -> PvFormula {
    match f {
        PvFormula::Equivalence => PvFormula::Equivalence,
        PvFormula::Implies(lhs, rhs) => PvFormula::Implies(
            Box::new(alpha_normalize_pv_formula_inner(lhs, var_map)),
            Box::new(alpha_normalize_pv_formula_inner(rhs, var_map)),
        ),
        PvFormula::Or(items) => {
            let mut flat = Vec::new();
            for item in items {
                match alpha_normalize_pv_formula_inner(item, var_map) {
                    PvFormula::Or(sub) => flat.extend(sub),
                    other => flat.push(other),
                }
            }
            if flat.len() == 1 {
                if let Some(only) = flat.pop() {
                    return only;
                }
            }
            PvFormula::Or(flat)
        }
        PvFormula::And(items) => {
            let mut flat = Vec::new();
            for item in items {
                match alpha_normalize_pv_formula_inner(item, var_map) {
                    PvFormula::And(sub) => flat.extend(sub),
                    other => flat.push(other),
                }
            }
            if flat.len() == 1 {
                if let Some(only) = flat.pop() {
                    return only;
                }
            }
            PvFormula::And(flat)
        }
        PvFormula::Not(inner) => {
            PvFormula::Not(Box::new(alpha_normalize_pv_formula_inner(inner, var_map)))
        }
        PvFormula::Event {
            injective,
            name,
            args,
        } => PvFormula::Event {
            injective: *injective,
            name: name.clone(),
            args: args
                .iter()
                .map(|a| alpha_normalize_pv_term(a, var_map))
                .collect(),
        },
        PvFormula::Attacker(args) => PvFormula::Attacker(
            args.iter()
                .map(|a| alpha_normalize_pv_term(a, var_map))
                .collect(),
        ),
        PvFormula::Eq(lhs, rhs) => PvFormula::Eq(
            alpha_normalize_pv_term(lhs, var_map),
            alpha_normalize_pv_term(rhs, var_map),
        ),
        PvFormula::Neq(lhs, rhs) => PvFormula::Neq(
            alpha_normalize_pv_term(lhs, var_map),
            alpha_normalize_pv_term(rhs, var_map),
        ),
    }
}

fn alpha_normalize_pv_formula(f: &PvFormula) -> PvFormula {
    let mut var_map = if pv_formula_uses_alpha_vars(f) {
        Some(BTreeMap::new())
    } else {
        None
    };
    alpha_normalize_pv_formula_inner(f, &mut var_map)
}

fn pv_formula_matches_expected(raw: &PvFormula, expected: &PvFormula) -> bool {
    let norm_expected = alpha_normalize_pv_formula(expected);
    if alpha_normalize_pv_formula(raw) == norm_expected {
        return true;
    }
    if !matches!(expected, PvFormula::Implies(..) | PvFormula::Not(..)) {
        if let PvFormula::Not(inner) = raw {
            return alpha_normalize_pv_formula(inner) == norm_expected;
        }
    }
    false
}

fn find_matching_proverif_key(
    raw_query: &str,
    remaining_expected: &BTreeMap<String, ObligationKind>,
    expected: &[(String, ObligationKind)],
) -> Option<String> {
    let norm_raw = normalize_proverif_query(raw_query);
    for (label, _) in expected {
        if remaining_expected.contains_key(label)
            && (raw_query == label || norm_raw == normalize_proverif_query(label))
        {
            return Some(label.clone());
        }
    }
    let raw_ast = parse_proverif_formula(raw_query);
    if let Some(ref raw_f) = raw_ast {
        for (label, _) in expected {
            if !remaining_expected.contains_key(label) {
                continue;
            }
            if let Some(label_f) = parse_proverif_formula(label) {
                if pv_formula_matches_expected(raw_f, &label_f) {
                    return Some(label.clone());
                }
            }
        }
    }
    // Fall back to all expected obligations so genuine duplicates hit `seen_keys`.
    for (label, _) in expected {
        if raw_query == label || norm_raw == normalize_proverif_query(label) {
            return Some(label.clone());
        }
    }
    if let Some(ref raw_f) = raw_ast {
        for (label, _) in expected {
            if let Some(label_f) = parse_proverif_formula(label) {
                if pv_formula_matches_expected(raw_f, &label_f) {
                    return Some(label.clone());
                }
            }
        }
    }
    None
}

fn extract_head_event_name(q: &str) -> Option<&str> {
    let pos = q.find("inj-event(").map(|i| i + 10).or_else(|| q.find("event(").map(|i| i + 6))?;
    let rest = &q[pos..];
    let end = rest.find(|c: char| c == '(' || c == ')')?;
    Some(rest[..end].trim())
}

fn extract_proverif_trace_section(stdout: &str, raw_query: &str) -> String {
    let norm_target = normalize_proverif_query(raw_query);
    let mut lines = Vec::new();
    let mut block_start = 0usize;
    let all_lines: Vec<&str> = stdout.lines().collect();
    for (i, line) in all_lines.iter().enumerate() {
        let t = line.trim();
        if t.starts_with("-- Query ") {
            block_start = i;
        }
        if t.starts_with("RESULT ") && t.contains(" is false.") {
            let without_prefix = t.trim_start_matches("RESULT ").trim_end_matches(" is false.").trim();
            if normalize_proverif_query(without_prefix) == norm_target {
                let start = block_start;
                for item in &all_lines[start..=i] {
                    lines.push(*item);
                }
                break;
            }
        }
    }
    lines.join("\n")
}

fn build_proverif_witness(key: &str, raw_query: &str, excerpt: &str) -> ParsedAttackWitness {
    let trace_lines: Vec<String> = excerpt
        .lines()
        .map(str::trim)
        .filter(|l| {
            l.starts_with("event ")
                || l.starts_with("out(")
                || l.starts_with("in(")
                || l.starts_with("goal reachable:")
                || l.starts_with("The attacker has the message")
        })
        .map(ToOwned::to_owned)
        .collect();

    let attacker_term = excerpt.lines().find_map(|l| {
        let t = l.trim();
        if let Some(rest) = t.strip_prefix("The attacker has the message") {
            return Some(rest.trim().to_string());
        }
        if let Some(idx) = t.find("attacker(") {
            let after = &t[idx + 9..];
            let end = after.find(')')?;
            return Some(after[..end].trim().to_string());
        }
        None
    });

    let kind = if raw_query.contains("Observational equivalence") {
        WitnessKind::EquivalenceDivergence
    } else if raw_query.contains("attacker(") {
        let term = attacker_term.clone().unwrap_or_else(|| key.to_string());
        WitnessKind::Secrecy { term }
    } else if raw_query.contains("==>") {
        let role = extract_head_event_name(raw_query)
            .unwrap_or(key)
            .to_string();
        WitnessKind::Agreement {
            property: key.to_string(),
            role,
            term: attacker_term.clone(),
        }
    } else {
        WitnessKind::Generic
    };

    ParsedAttackWitness {
        engine: "proverif".to_string(),
        property: key.to_string(),
        kind,
        attacker_term,
        trace_lines,
        raw_excerpt: excerpt.to_string(),
    }
}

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tamarin_verbatim_clean_verified_and_falsified_and_diff() {
        let out = r#"
/* All wellformedness checks were successful. */
lemma sec_leak:
  all-traces "All s #i. Secret(s)@i ==> not (Ex #j. K(s)@j)"
solve( !KU( ~s ) @ #vk )
  case Send
  SOLVED // trace found
qed

==============================================================================
summary of summaries:

analyzed: /tmp/test.spthy

  processing time: 0.42s

  LHS :
    exec_ok (exists-trace): verified (2 steps)
    sec_ok (all-traces): verified (2 steps)
    sec_leak (all-traces): falsified - found trace (3 steps)
  RHS :
    exec_ok (exists-trace): verified (2 steps)
    sec_ok (all-traces): verified (2 steps)
    sec_leak (all-traces): verified (2 steps)
  DiffLemma:  Observational_equivalence : verified (36 steps)

==============================================================================
"#;
        let expected = vec![
            ("exec_ok".to_string(), ObligationKind::SanityExistsTrace),
            ("sec_ok".to_string(), ObligationKind::SecurityAllTraces),
            ("sec_leak".to_string(), ObligationKind::SecurityAllTraces),
            (
                "Observational_equivalence".to_string(),
                ObligationKind::Equivalence,
            ),
        ];
        let rep = parse_tamarin_status(out, "", Some(0), false, &expected);
        assert!(rep.warnings.is_empty(), "clean wellformedness must NOT warn");
        assert!(matches!(rep.overall, OverallEngineStatus::CandidateBurnt(_)));
        assert!(matches!(
            rep.obligations.get("exec_ok"),
            Some(ObligationStatus::SanityPass { .. })
        ));
        assert!(matches!(
            rep.obligations.get("sec_ok"),
            Some(ObligationStatus::Proved { .. })
        ));
        assert!(matches!(
            rep.obligations.get("Observational_equivalence"),
            Some(ObligationStatus::Proved { .. })
        ));
        if let OverallEngineStatus::CandidateBurnt(ws) = rep.overall {
            assert_eq!(ws.len(), 1);
            assert_eq!(ws[0].property, "sec_leak");
            assert_eq!(ws[0].attacker_term.as_deref(), Some("~s"));
        }
    }

    #[test]
    fn tamarin_verbatim_vacuity_warning_parse_error_and_incomplete() {
        // Vacuity
        let vac = "\
/* All wellformedness checks were successful. */
summary of summaries:
  vac_fail (exists-trace): falsified - no trace found (2 steps)
";
        let rep = parse_tamarin_status(
            vac,
            "",
            Some(0),
            false,
            &[("vac_fail".to_string(), ObligationKind::SanityExistsTrace)],
        );
        assert!(matches!(rep.overall, OverallEngineStatus::ModelIllformed(_)));

        // Wellformedness warning
        let warn = "WARNING: the following wellformedness checks failed!\nquit-on-warning mode selected - aborting on wellformedness errors.\n";
        let rep_w = parse_tamarin_status("", warn, Some(1), false, &[]);
        assert!(matches!(rep_w.overall, OverallEngineStatus::ModelIllformed(_)));

        // Parse error (verbatim 1.12.0, no "parse error" substring!)
        let parse_err = "\"t_parse.spthy\" (line 5, column 1):\nunexpected end of input\nfacts must start with upper-case letters\n";
        let rep_p = parse_tamarin_status("", parse_err, Some(1), false, &[]);
        assert!(matches!(rep_p.overall, OverallEngineStatus::ModelIllformed(_)));

        // Diff falsified
        let diff_fail = "\
/* All wellformedness checks were successful. */
summary of summaries:
  DiffLemma:  Observational_equivalence : falsified - found trace (7 steps)
";
        let rep_d = parse_tamarin_status(
            diff_fail,
            "",
            Some(0),
            false,
            &[(
                "Observational_equivalence".to_string(),
                ObligationKind::Equivalence,
            )],
        );
        assert!(matches!(rep_d.overall, OverallEngineStatus::CandidateBurnt(_)));

        // Incomplete
        let inc = "\
summary of summaries:
  sec_ok (all-traces): analysis incomplete (120 steps)
";
        let rep_i = parse_tamarin_status(
            inc,
            "",
            Some(0),
            false,
            &[("sec_ok".to_string(), ObligationKind::SecurityAllTraces)],
        );
        assert!(matches!(
            rep_i.overall,
            OverallEngineStatus::UnknownInconclusive(_)
        ));
    }

    #[test]
    fn tamarin_missing_or_duplicate_obligations_fail_closed() {
        let out = "summary of summaries:\n  sec_ok (all-traces): verified (2 steps)\n";
        let rep = parse_tamarin_status(
            out,
            "",
            Some(0),
            false,
            &[
                ("sec_ok".to_string(), ObligationKind::SecurityAllTraces),
                ("missing_one".to_string(), ObligationKind::SecurityAllTraces),
            ],
        );
        assert!(matches!(
            rep.overall,
            OverallEngineStatus::UnknownInconclusive(_)
        ));
        assert_eq!(rep.missing_obligations, vec!["missing_one"]);

        let dup = "summary of summaries:\n  sec_ok (all-traces): verified (2 steps)\n  sec_ok (all-traces): verified (2 steps)\n";
        let rep_dup = parse_tamarin_status(
            dup,
            "",
            Some(0),
            false,
            &[("sec_ok".to_string(), ObligationKind::SecurityAllTraces)],
        );
        assert!(matches!(
            rep_dup.overall,
            OverallEngineStatus::UnknownInconclusive(_)
        ));
    }

    #[test]
    fn proverif_verbatim_summary_and_advisory_termination_warning() {
        let out = r#"
Termination warning: v_1 = exp(g, x) might cause non-termination.
--------------------------------------------------------------
Verification summary:

Query not attacker(s_ok[]) is true.

Query not event(Done) is false.

Observational equivalence is true.

--------------------------------------------------------------
"#;
        let expected = vec![
            (
                "attacker(s_ok)".to_string(),
                ObligationKind::SecurityAllTraces,
            ),
            ("event(Done)".to_string(), ObligationKind::ReachabilityQuery),
            (
                "Observational equivalence".to_string(),
                ObligationKind::Equivalence,
            ),
        ];
        let rep = parse_proverif_status(out, "", Some(0), false, &expected, false);
        assert_eq!(rep.warnings.len(), 1, "Termination warning must warn on non-equiv proof");
        assert_eq!(
            rep.overall,
            OverallEngineStatus::UnknownInconclusive(
                "ProVerif emitted Termination warning on non-equivalence proof".to_string()
            )
        );

        let eq_only = r#"
Termination warning: v_1 = exp(g, x) might cause non-termination.
--------------------------------------------------------------
Verification summary:

Observational equivalence is true.

--------------------------------------------------------------
"#;
        let rep_eq = parse_proverif_status(
            eq_only,
            "",
            Some(0),
            false,
            &[(
                "Observational equivalence".to_string(),
                ObligationKind::Equivalence,
            )],
            false,
        );
        assert!(rep_eq.warnings.is_empty(), "Termination warning remains advisory on equiv-only proof");
        assert_eq!(rep_eq.advisories.len(), 1);
        assert_eq!(rep_eq.overall, OverallEngineStatus::Proved);

        // Fatal Warning: must fail closed
        let fatal = "Warning: Non-terminating rewrite rule.\nVerification summary:\nQuery not attacker(s_ok[]) is true.\n";
        let rep_f = parse_proverif_status(
            fatal,
            "",
            Some(0),
            false,
            &[(
                "attacker(s_ok)".to_string(),
                ObligationKind::SecurityAllTraces,
            )],
            false,
        );
        assert!(matches!(rep_f.overall, OverallEngineStatus::ModelIllformed(_)));

        // Unreachable sanity query (`not event(Never) is true.`) -> vacuity!
        let vac = "Verification summary:\nQuery not event(Never) is true.\n";
        let rep_v = parse_proverif_status(
            vac,
            "",
            Some(0),
            false,
            &[("event(Never)".to_string(), ObligationKind::ReachabilityQuery)],
            false,
        );
        assert!(matches!(rep_v.overall, OverallEngineStatus::ModelIllformed(_)));

        // cannot be proved -> UnknownNoProof (never Burnt!)
        let cp = "Verification summary:\nObservational equivalence cannot be proved.\n";
        let rep_cp = parse_proverif_status(
            cp,
            "",
            Some(0),
            false,
            &[(
                "Observational equivalence".to_string(),
                ObligationKind::Equivalence,
            )],
            false,
        );
        assert!(matches!(
            rep_cp.overall,
            OverallEngineStatus::UnknownNoProof(_)
        ));

        // Leak query
        let leak = "\
-- Query not attacker(s_leak[]) in process 0.
The attacker has the message ~M = s_leak_1.
RESULT not attacker(s_leak[]) is false.
--------------------------------------------------------------
Verification summary:

Query not attacker(s_leak[]) is false.

--------------------------------------------------------------
";
        let rep_l = parse_proverif_status(
            leak,
            "",
            Some(0),
            false,
            &[(
                "attacker(s_leak)".to_string(),
                ObligationKind::SecurityAllTraces,
            )],
            false,
        );
        assert!(matches!(rep_l.overall, OverallEngineStatus::CandidateBurnt(_)));

        // Verbatim syntax error (exit 2)
        let syn = "File \"p_syntax.pv\", line 2, characters 1-7:\nError: Syntax error.\n";
        let rep_s = parse_proverif_status("", syn, Some(2), false, &[], false);
        assert!(matches!(rep_s.overall, OverallEngineStatus::ModelIllformed(_)));
    }

    #[test]
    fn smtlib2_cryptoverif_and_lean4_parsers_fail_closed() {
        assert_eq!(
            parse_smtlib2_status("unsat\n", "", Some(0), false, true).overall,
            OverallEngineStatus::Proved
        );
        assert!(matches!(
            parse_smtlib2_status("unsat\n", "", Some(0), false, false).overall,
            OverallEngineStatus::ModelIllformed(_)
        ));
        assert!(matches!(
            parse_smtlib2_status("sat\n(model)\n", "", Some(0), false, true).overall,
            OverallEngineStatus::CandidateBurnt(_)
        ));
        assert_eq!(
            parse_smtlib2_status("unknown\n(:reason-unknown timeout)\n", "", Some(0), false, true)
                .overall,
            OverallEngineStatus::UnknownInconclusive("timeout".to_string())
        );

        let cv = "RESULT Proved secrecy of k up to probability 2^-128\nAll queries proved.\n";
        assert_eq!(
            parse_cryptoverif_status(cv, "", Some(0), false, &["secrecy of k".to_string()]).overall,
            OverallEngineStatus::Proved
        );
        let cv_fail = "RESULT Could not prove secrecy of k\n";
        assert!(matches!(
            parse_cryptoverif_status(cv_fail, "", Some(0), false, &["secrecy of k".to_string()])
                .overall,
            OverallEngineStatus::UnknownNoProof(_)
        ));

        let lean_ok = "'thm' depends on axioms: [propext, Classical.choice, Quot.sound]\n";
        assert_eq!(
            parse_lean4_status(lean_ok, "", Some(0), false, "thm", &[]).overall,
            OverallEngineStatus::Proved
        );
        let lean_sorry = "'thm' depends on axioms: [propext, sorryAx]\n";
        assert_eq!(
            parse_lean4_status(lean_sorry, "", Some(0), false, "thm", &[]).overall,
            OverallEngineStatus::Admitted(vec!["sorryAx".to_string()])
        );
        let lean_native = "'thm' depends on axioms: [Lean.ofReduceBool]\n";
        assert_eq!(
            parse_lean4_status(lean_native, "", Some(0), false, "thm", &[]).overall,
            OverallEngineStatus::Admitted(vec!["Lean.ofReduceBool".to_string()])
        );
    }

    #[test]
    fn rt_w5_02_parsers_block_partial_deconst_quant_spoof_missing_summary_and_unclosed_lean() {
        // 1. Tamarin partial deconstructions on same line as WARNING / wellformedness failed
        let tam_warn = "/* WARNING: the following wellformedness checks failed! partial deconstructions left */\nsummary of summaries:\n  sec_ok (all-traces): verified (1 steps)\n";
        let rep_tw = parse_tamarin_status(
            tam_warn,
            "",
            Some(0),
            false,
            &[("sec_ok".to_string(), ObligationKind::SecurityAllTraces)],
        );
        assert!(matches!(rep_tw.overall, OverallEngineStatus::ModelIllformed(_)));

        // 2. Tamarin quantifier spoofing: SecurityAllTraces / Equivalence printed as exists-trace
        let spoof = "summary of summaries:\n  sec_ok (exists-trace): verified (1 steps)\n";
        let rep_sp = parse_tamarin_status(
            spoof,
            "",
            Some(0),
            false,
            &[("sec_ok".to_string(), ObligationKind::SecurityAllTraces)],
        );
        assert!(matches!(rep_sp.overall, OverallEngineStatus::ModelIllformed(_)));

        let spoof_eq = "summary of summaries:\n  Observational_equivalence (exists-trace): verified (1 steps)\n";
        let rep_eq = parse_tamarin_status(
            spoof_eq,
            "",
            Some(0),
            false,
            &[(
                "Observational_equivalence".to_string(),
                ObligationKind::Equivalence,
            )],
        );
        assert!(matches!(rep_eq.overall, OverallEngineStatus::ModelIllformed(_)));

        // 3. ProVerif warning suppression bypasses
        let pv_mixed = "Termination warning: foo. Error: bad rewrite.\nVerification summary:\nQuery not attacker(s[]) is true.\n";
        let rep_pm = parse_proverif_status(
            pv_mixed,
            "",
            Some(0),
            false,
            &[("attacker(s)".to_string(), ObligationKind::SecurityAllTraces)],
            false,
        );
        assert!(matches!(rep_pm.overall, OverallEngineStatus::ModelIllformed(_)));

        let pv_cap = "Termination Warning: non-terminating rule.\nVerification summary:\nQuery not attacker(s[]) is true.\n";
        let rep_pc = parse_proverif_status(
            pv_cap,
            "",
            Some(0),
            false,
            &[("attacker(s)".to_string(), ObligationKind::SecurityAllTraces)],
            false,
        );
        assert!(matches!(rep_pc.overall, OverallEngineStatus::ModelIllformed(_)));

        // 4. ProVerif missing `Verification summary:` must NEVER return Proved via RESULT fallback
        let pv_trunc = "RESULT not attacker(s[]) is true.\n";
        let rep_pt = parse_proverif_status(
            pv_trunc,
            "",
            Some(0),
            false,
            &[("attacker(s)".to_string(), ObligationKind::SecurityAllTraces)],
            false,
        );
        assert!(matches!(
            rep_pt.overall,
            OverallEngineStatus::UnknownInconclusive(_)
        ));

        // 5. Lean 4 unclosed / unbalanced `depends on axioms: [` must NOT return Proved
        let lean_unclosed = "'thm' depends on axioms: [propext, sorryAx\n";
        assert!(matches!(
            parse_lean4_status(lean_unclosed, "", Some(0), false, "thm", &[]).overall,
            OverallEngineStatus::UnknownInconclusive(_)
        ));
        let lean_nested = "'thm' depends on axioms: [propext, [Quot.sound]]\n";
        assert!(matches!(
            parse_lean4_status(lean_nested, "", Some(0), false, "thm", &[]).overall,
            OverallEngineStatus::UnknownInconclusive(_)
        ));
    }
}
