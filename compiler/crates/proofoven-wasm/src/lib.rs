#![forbid(unsafe_code)]

use proofoven_cryptanalysis::{attack_summary, run_l1_falsifier};
use proofoven_eval::{eval_expr, roast_file, run_tests, EvalOptions};
use proofoven_ir::{lower_and_check, DiagnosticEnvelope, Severity};
use proofoven_latex::{export_latex, LatexStyle};
use proofoven_lean_bridge::emit_lean_certificate;
use proofoven_prover::{estimate_ir, prove_ir, ProverConfig};
use proofoven_syntax::{parse, parse_expr, ParseError};
use serde::Serialize;
use wasm_bindgen::prelude::*;

#[derive(Serialize)]
struct WasmDiag {
    code: String,
    severity: String,
    message: String,
    line: usize,
    col: usize,
    hint: Option<String>,
}

fn byte_offset_to_line_col(source: &str, offset: usize) -> (usize, usize) {
    let clamped = offset.min(source.len());
    let mut line = 1usize;
    let mut col = 1usize;
    for (i, ch) in source.char_indices() {
        if i >= clamped {
            break;
        }
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

fn parse_errors_to_diags(source: &str, errs: &[ParseError]) -> Vec<WasmDiag> {
    errs.iter()
        .map(|e| {
            let (line, col) = byte_offset_to_line_col(source, e.span.start);
            WasmDiag {
                code: "E_SYN_PARSE".to_string(),
                severity: "error".to_string(),
                message: e.message.clone(),
                line,
                col,
                hint: None,
            }
        })
        .collect()
}

fn env_diags_to_wasm(source: &str, diags: &[DiagnosticEnvelope]) -> Vec<WasmDiag> {
    diags
        .iter()
        .map(|d| {
            let (line, col) = byte_offset_to_line_col(source, d.primary_span.start);
            let severity = match d.severity {
                Severity::Error => "error",
                Severity::Warning => "warning",
                Severity::Note => "info",
            }
            .to_string();
            let hint = if d.repair_recipe.is_empty() {
                None
            } else {
                Some(d.repair_recipe.join(" "))
            };
            WasmDiag {
                code: d.code.clone(),
                severity,
                message: d.message.clone(),
                line,
                col,
                hint,
            }
        })
        .collect()
}

fn parse_seed(seed_hex: &str) -> u64 {
    let trimmed = seed_hex.trim();
    if trimmed.is_empty() {
        return 0x5052_4F4F_4630_3031;
    }
    let stripped = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
        .unwrap_or(trimmed);
    u64::from_str_radix(stripped, 16).unwrap_or(0x5052_4F4F_4630_3031)
}

fn to_json<T: Serialize>(v: &T) -> String {
    serde_json::to_string(v).unwrap_or_else(|e| format!(r#"{{"ok":false,"error":"{e}"}}"#))
}

#[derive(Serialize)]
struct CheckResponse {
    ok: bool,
    blake3: Option<String>,
    level: Option<String>,
    diagnostics: Vec<WasmDiag>,
    protocols: usize,
    theorems: usize,
    functions: usize,
}

#[wasm_bindgen]
pub fn check(source: &str) -> String {
    let ast = match parse(source) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&CheckResponse {
                ok: false,
                blake3: None,
                level: None,
                diagnostics: parse_errors_to_diags(source, &errs),
                protocols: 0,
                theorems: 0,
                functions: 0,
            });
        }
    };
    let compiled = lower_and_check(ast);
    let diagnostics = env_diags_to_wasm(source, &compiled.diagnostics);
    let has_errors = diagnostics.iter().any(|d| d.severity == "error");
    to_json(&CheckResponse {
        ok: !has_errors,
        blake3: Some(compiled.ir.blake3_digest.clone()),
        level: Some(format!("{:?}", compiled.ir.level)),
        diagnostics,
        protocols: compiled.ir.proto_items.len(),
        theorems: compiled.ir.theorem_items.len(),
        functions: compiled.ir.bitword_items.len(),
    })
}

#[derive(Serialize)]
struct RoastResponse {
    ok: bool,
    logs: Vec<String>,
    warnings: Vec<String>,
    outputs: serde_json::Value,
    party_views: serde_json::Value,
    trace: serde_json::Value,
    tests: serde_json::Value,
    expr_result: Option<String>,
    diagnostics: Vec<WasmDiag>,
    error: Option<String>,
}

#[wasm_bindgen]
pub fn roast(source: &str, seed_hex: &str, expr: &str) -> String {
    let ast = match parse(source) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&RoastResponse {
                ok: false,
                logs: vec![],
                warnings: vec![],
                outputs: serde_json::Value::Null,
                party_views: serde_json::Value::Array(vec![]),
                trace: serde_json::Value::Array(vec![]),
                tests: serde_json::Value::Array(vec![]),
                expr_result: None,
                diagnostics: parse_errors_to_diags(source, &errs),
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast.clone());
    let diagnostics = env_diags_to_wasm(source, &compiled.diagnostics);

    let mut opts = EvalOptions::default();
    opts.allow_io = false;
    opts.max_steps = 5_000_000;
    if seed_hex.trim().eq_ignore_ascii_case("os") {
        opts = opts.with_os_entropy();
    } else {
        opts.seed = parse_seed(seed_hex);
    }

    let report = match roast_file(&ast, opts.clone()) {
        Ok(r) => r,
        Err(err) => {
            return to_json(&RoastResponse {
                ok: false,
                logs: vec![],
                warnings: vec![],
                outputs: serde_json::Value::Null,
                party_views: serde_json::Value::Array(vec![]),
                trace: serde_json::Value::Array(vec![]),
                tests: serde_json::Value::Array(vec![]),
                expr_result: None,
                diagnostics,
                error: Some(err),
            });
        }
    };

    let tests_val = match run_tests(&ast, opts.clone()) {
        Ok(ts) => serde_json::to_value(ts).unwrap_or(serde_json::Value::Array(vec![])),
        Err(_) => serde_json::Value::Array(vec![]),
    };

    let mut expr_result = None;
    let mut expr_err = None;
    if !expr.trim().is_empty() {
        match parse_expr(expr) {
            Ok(parsed_expr) => match eval_expr(Some(&ast), &parsed_expr, opts) {
                Ok(val) => expr_result = Some(val.last_value.to_display_string()),
                Err(e) => expr_err = Some(e),
            },
            Err(errs) => {
                expr_err = Some(
                    errs.into_iter()
                        .map(|e| e.message)
                        .collect::<Vec<_>>()
                        .join("; "),
                );
            }
        }
    }

    let mut combined_logs = report.prints;
    combined_logs.extend(report.logs);
    let views: Vec<_> = report.party_views.into_values().collect();

    to_json(&RoastResponse {
        ok: expr_err.is_none(),
        logs: combined_logs,
        warnings: report.warnings,
        outputs: serde_json::Value::String(report.last_value.to_display_string()),
        party_views: serde_json::to_value(views).unwrap_or(serde_json::Value::Array(vec![])),
        trace: serde_json::to_value(report.trace).unwrap_or(serde_json::Value::Array(vec![])),
        tests: tests_val,
        expr_result,
        diagnostics,
        error: expr_err,
    })
}

#[derive(Serialize)]
struct BakeResponse {
    ok: bool,
    verdict: String,
    diagnostics: Vec<WasmDiag>,
    report: serde_json::Value,
    lean_code: Option<String>,
    error: Option<String>,
}

#[wasm_bindgen]
pub fn bake_l2(source: &str, target_bits: f64, quantum: bool) -> String {
    let ast = match parse(source) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&BakeResponse {
                ok: false,
                verdict: "RAW".to_string(),
                diagnostics: parse_errors_to_diags(source, &errs),
                report: serde_json::Value::Null,
                lean_code: None,
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let mut cfg = ProverConfig::default();
    cfg.target_bits = if target_bits > 0.0 { target_bits } else { 128.0 };
    cfg.quantum = quantum;

    let report = prove_ir(&compiled.ir, &cfg);
    let mut all_diags = env_diags_to_wasm(source, &compiled.diagnostics);
    all_diags.extend(env_diags_to_wasm(source, &report.diagnostics));

    let lean_code = Some(emit_lean_certificate(&compiled.ir, &report));
    // The browser build never runs the Lean 4 kernel, so it can never certify:
    // a clean prover result is reported as `Proofed`, not `Baked`.
    let verdict = match report.verdict {
        proofoven_ir::OvenVerdict::Baked => format!("{:?}", proofoven_ir::OvenVerdict::Proofed),
        other => format!("{other:?}"),
    };
    let ok = !matches!(
        report.verdict,
        proofoven_ir::OvenVerdict::Raw | proofoven_ir::OvenVerdict::Burnt
    );

    to_json(&BakeResponse {
        ok,
        verdict,
        diagnostics: all_diags,
        report: serde_json::to_value(&report).unwrap_or(serde_json::Value::Null),
        lean_code,
        error: None,
    })
}

#[derive(Serialize)]
struct AttackResponse {
    ok: bool,
    verdict: String,
    summary: String,
    witnesses: serde_json::Value,
    horizon: serde_json::Value,
    diagnostics: Vec<WasmDiag>,
    error: Option<String>,
}

#[wasm_bindgen]
pub fn attack(source: &str) -> String {
    let ast = match parse(source) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&AttackResponse {
                ok: false,
                verdict: "RAW".to_string(),
                summary: "Parse failed".to_string(),
                witnesses: serde_json::Value::Array(vec![]),
                horizon: serde_json::Value::Null,
                diagnostics: parse_errors_to_diags(source, &errs),
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let analysis = run_l1_falsifier(&compiled.ir);
    let summary = attack_summary(&analysis);
    let mut all_diags = env_diags_to_wasm(source, &compiled.diagnostics);
    all_diags.extend(env_diags_to_wasm(source, &analysis.diagnostics));

    to_json(&AttackResponse {
        ok: true,
        verdict: format!("{:?}", analysis.verdict),
        summary,
        witnesses: serde_json::to_value(&analysis.witnesses).unwrap_or(serde_json::Value::Array(vec![])),
        horizon: serde_json::to_value(&analysis.horizon).unwrap_or(serde_json::Value::Null),
        diagnostics: all_diags,
        error: None,
    })
}

#[derive(Serialize)]
struct EstimateResponse {
    ok: bool,
    estimates: serde_json::Value,
    diagnostics: Vec<WasmDiag>,
    error: Option<String>,
}

#[wasm_bindgen]
pub fn estimate(source: &str, target_bits: f64, quantum: bool) -> String {
    let ast = match parse(source) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&EstimateResponse {
                ok: false,
                estimates: serde_json::Value::Array(vec![]),
                diagnostics: parse_errors_to_diags(source, &errs),
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let mut cfg = ProverConfig::default();
    cfg.target_bits = if target_bits > 0.0 { target_bits } else { 128.0 };
    cfg.quantum = quantum;

    let estimates = estimate_ir(&compiled.ir, &cfg);
    to_json(&EstimateResponse {
        ok: true,
        estimates: serde_json::to_value(&estimates).unwrap_or(serde_json::Value::Array(vec![])),
        diagnostics: env_diags_to_wasm(source, &compiled.diagnostics),
        error: None,
    })
}

#[derive(Serialize)]
struct CookLatexResponse {
    ok: bool,
    tex: Option<String>,
    tikz: Option<String>,
    bigo_table: Option<String>,
    bibtex: Option<String>,
    diagnostics: Vec<WasmDiag>,
    error: Option<String>,
}

#[wasm_bindgen]
pub fn cook_latex(source: &str, style: &str) -> String {
    let ast = match parse(source) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&CookLatexResponse {
                ok: false,
                tex: None,
                tikz: None,
                bigo_table: None,
                bibtex: None,
                diagnostics: parse_errors_to_diags(source, &errs),
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let latex_style = match style.to_ascii_lowercase().as_str() {
        "algorithm2e" => LatexStyle::Algorithm2e,
        "tikz" => LatexStyle::Tikz,
        _ => LatexStyle::Cryptocode,
    };

    match export_latex(&compiled.ir, latex_style, false) {
        Ok(bundle) => to_json(&CookLatexResponse {
            ok: true,
            tex: Some(bundle.tex),
            tikz: Some(bundle.tikz),
            bigo_table: Some(bundle.bigo_table),
            bibtex: Some(bundle.bibtex),
            diagnostics: env_diags_to_wasm(source, &compiled.diagnostics),
            error: None,
        }),
        Err(err) => to_json(&CookLatexResponse {
            ok: false,
            tex: None,
            tikz: None,
            bigo_table: None,
            bibtex: None,
            diagnostics: env_diags_to_wasm(source, &compiled.diagnostics),
            error: Some(err),
        }),
    }
}
