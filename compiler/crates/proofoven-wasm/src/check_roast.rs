use crate::common::{
    env_diags_to_wasm, fold_error_diagnostics, parse_errors_to_diags, parse_seed, to_json,
    WasmDiag,
};
use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_eval::{eval_expr, roast_file, run_tests, EvalOptions};
use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_pipeline::{dedup_diagnostics, validate_claim_notion_resolution};
use proofoven_syntax::{parse, parse_expr};
use serde::Serialize;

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

pub(crate) fn check(source: &str) -> String {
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
    let mut env_diags = compiled.diagnostics.clone();
    env_diags.extend(DetectorRegistry::validate_oven_plugins(&compiled.ir.ast));
    env_diags.extend(validate_claim_notion_resolution(
        &compiled.ir.ast,
        &compiled.ir,
    ));
    env_diags = dedup_diagnostics(env_diags);
    let (_, has_s1_err) = fold_error_diagnostics(OvenVerdict::NoClaims, &env_diags);
    let diagnostics = env_diags_to_wasm(source, &env_diags);
    let has_errors = has_s1_err || diagnostics.iter().any(|d| d.severity == "error");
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

pub(crate) fn roast(source: &str, seed_hex: &str, expr: &str) -> String {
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
    let (_, has_s1_err) = fold_error_diagnostics(OvenVerdict::NoClaims, &compiled.diagnostics);
    let diagnostics = env_diags_to_wasm(source, &compiled.diagnostics);
    if has_s1_err {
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
            error: Some("Static check failed in .oven source".to_string()),
        });
    }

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

    let (tests_val, test_err) = match run_tests(&ast, opts.clone()) {
        Ok(ts) => {
            let failing: Vec<String> = ts
                .iter()
                .filter(|t| !t.passed)
                .map(|t| {
                    let status = if t.inconclusive {
                        "inconclusive"
                    } else {
                        "failed"
                    };
                    match &t.error {
                        Some(msg) => format!("{} ({status}: {msg})", t.name),
                        None => format!("{} ({status})", t.name),
                    }
                })
                .collect();
            let err = if failing.is_empty() {
                None
            } else {
                Some(format!("Test(s) did not pass: {}", failing.join("; ")))
            };
            (
                serde_json::to_value(ts).unwrap_or(serde_json::Value::Array(vec![])),
                err,
            )
        }
        Err(e) => (serde_json::Value::Array(vec![]), Some(e)),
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

    let combined_err = expr_err.or(test_err);
    to_json(&RoastResponse {
        ok: !has_s1_err && combined_err.is_none(),
        logs: combined_logs,
        warnings: report.warnings,
        outputs: serde_json::Value::String(report.last_value.to_display_string()),
        party_views: serde_json::to_value(views).unwrap_or(serde_json::Value::Array(vec![])),
        trace: serde_json::to_value(report.trace).unwrap_or(serde_json::Value::Array(vec![])),
        tests: tests_val,
        expr_result,
        diagnostics,
        error: combined_err,
    })
}
