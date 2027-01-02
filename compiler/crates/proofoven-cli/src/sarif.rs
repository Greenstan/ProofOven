use crate::render::offset_to_line_col;
use proofoven_ir::{DiagnosticEnvelope, Severity};
use proofoven_syntax::{ParseError, Span};
use serde_json::{json, Value};
use std::collections::BTreeMap;

const SARIF_SCHEMA: &str =
    "https://raw.githubusercontent.com/oasis-tcs/sarif-spec/master/Schemata/sarif-schema-2.1.0.json";

fn span_to_region(source: &str, span: Span) -> Value {
    if !source.is_empty() && span.start <= source.len() && (span.end > span.start || span.line == 0)
    {
        let (sl, sc) = offset_to_line_col(source, span.start);
        let end_off = span.end.max(span.start).min(source.len());
        let (el, ec) = if end_off > span.start {
            offset_to_line_col(source, end_off)
        } else {
            (sl, sc + 1)
        };
        let end_line = el.max(sl);
        let end_col = if end_line == sl {
            ec.max(sc + 1)
        } else {
            ec.max(1)
        };
        return json!({
            "startLine": sl.max(1),
            "startColumn": sc.max(1),
            "endLine": end_line.max(1),
            "endColumn": end_col,
        });
    }
    let (start_line, start_col) = if span.line > 0 {
        (span.line, span.col.max(1))
    } else {
        (1, 1)
    };
    let width = span.end.saturating_sub(span.start).max(1);
    json!({
        "startLine": start_line.max(1),
        "startColumn": start_col.max(1),
        "endLine": start_line.max(1),
        "endColumn": (start_col + width).max(start_col + 1),
    })
}

fn severity_to_sarif_level(sev: Severity) -> &'static str {
    match sev {
        Severity::Error => "error",
        Severity::Warning => "warning",
        Severity::Note => "note",
    }
}

/// Build a valid SARIF 2.1.0 document from ProofOven diagnostics.
pub fn build_sarif(
    subcommand: &str,
    file: &str,
    source: &str,
    diagnostics: &[DiagnosticEnvelope],
) -> Value {
    let mut rules_map: BTreeMap<String, String> = BTreeMap::new();
    let mut results = Vec::with_capacity(diagnostics.len());

    for d in diagnostics {
        rules_map
            .entry(d.code.clone())
            .or_insert_with(|| d.message.clone());

        let mut msg_text = d.message.clone();
        if let Some(hop) = &d.failing_hop {
            msg_text.push_str(&format!(" (failing hop: {hop})"));
        }
        if !d.repair_recipe.is_empty() {
            msg_text.push_str(&format!(" | Repair: {}", d.repair_recipe.join(" ")));
        }

        let mut result_obj = json!({
            "ruleId": d.code,
            "level": severity_to_sarif_level(d.severity),
            "message": { "text": msg_text },
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": { "uri": file },
                    "region": span_to_region(source, d.primary_span),
                }
            }],
            "properties": {
                "verdictImpact": d.verdict_impact.label(),
                "subcommand": subcommand,
            }
        });

        if !d.repair_recipe.is_empty() {
            result_obj["fixes"] = json!([{
                "description": { "text": d.repair_recipe.join(" ") }
            }]);
        }

        results.push(result_obj);
    }

    let rules: Vec<Value> = rules_map
        .into_iter()
        .map(|(id, desc)| {
            json!({
                "id": id,
                "name": id,
                "shortDescription": { "text": desc },
            })
        })
        .collect();

    json!({
        "$schema": SARIF_SCHEMA,
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofOven",
                    "version": env!("CARGO_PKG_VERSION"),
                    "informationUri": "https://github.com/proofoven/proofoven",
                    "rules": rules,
                }
            },
            "results": results,
        }]
    })
}

/// Build a SARIF 2.1.0 document for parser errors.
pub fn build_sarif_parse_errors(file: &str, source: &str, errors: &[ParseError]) -> Value {
    let mut rules_map: BTreeMap<String, String> = BTreeMap::new();
    let mut results = Vec::with_capacity(errors.len());

    for e in errors {
        rules_map
            .entry(e.code.clone())
            .or_insert_with(|| e.message.clone());

        let mut text = e.message.clone();
        if let Some(hint) = &e.hint {
            text.push_str(&format!(" (hint: {hint})"));
        }

        results.push(json!({
            "ruleId": e.code,
            "level": "error",
            "message": { "text": text },
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": { "uri": file },
                    "region": span_to_region(source, e.span),
                }
            }]
        }));
    }

    let rules: Vec<Value> = rules_map
        .into_iter()
        .map(|(id, desc)| {
            json!({
                "id": id,
                "name": id,
                "shortDescription": { "text": desc },
            })
        })
        .collect();

    json!({
        "$schema": SARIF_SCHEMA,
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofOven",
                    "version": env!("CARGO_PKG_VERSION"),
                    "informationUri": "https://github.com/proofoven/proofoven",
                    "rules": rules,
                }
            },
            "results": results,
        }]
    })
}

/// Build a single-error SARIF 2.1.0 document for I/O or CLI errors.
pub fn build_sarif_single_error(target: &str, code: &str, message: &str) -> Value {
    json!({
        "$schema": SARIF_SCHEMA,
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofOven",
                    "version": env!("CARGO_PKG_VERSION"),
                    "informationUri": "https://github.com/proofoven/proofoven",
                    "rules": [{
                        "id": code,
                        "name": code,
                        "shortDescription": { "text": message },
                    }],
                }
            },
            "results": [{
                "ruleId": code,
                "level": "error",
                "message": { "text": message },
                "locations": [{
                    "physicalLocation": {
                        "artifactLocation": { "uri": target },
                        "region": { "startLine": 1, "startColumn": 1, "endLine": 1, "endColumn": 2 },
                    }
                }]
            }]
        }]
    })
}

/// Build a SARIF 2.1.0 document, guaranteeing at least one result entry whenever
/// a command exits with a non-zero status (`R2-CMP-04`).
pub fn build_sarif_nonempty_on_failure(
    subcommand: &str,
    file: &str,
    source: &str,
    diagnostics: &[DiagnosticEnvelope],
    exit_code: i32,
    fallback_code: &str,
    fallback_message: &str,
) -> Value {
    if !diagnostics.is_empty() || exit_code == 0 {
        return build_sarif(subcommand, file, source, diagnostics);
    }
    let verdict = match exit_code {
        5 => proofoven_ir::OvenVerdict::Burnt,
        4 => proofoven_ir::OvenVerdict::BurntWeak,
        3 | 2 => proofoven_ir::OvenVerdict::Underbaked,
        _ => proofoven_ir::OvenVerdict::Raw,
    };
    let synth = vec![DiagnosticEnvelope::error(
        fallback_code,
        verdict,
        Span::default(),
        fallback_message.to_string(),
    )];
    build_sarif(subcommand, file, source, &synth)
}
