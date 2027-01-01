use crate::common::{
    env_diags_to_wasm, fold_error_diagnostics, parse_errors_to_diags, to_json, WasmDiag,
};
use proofoven_cryptanalysis::symbolic_msr::{
    analyze_ir_symbolic, MsrBudget, SymbolicProtocolReport,
};
use proofoven_cryptanalysis::{verify_oven_trace_equiv, EquivBudget, EquivVerdict};
use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_syntax::parse;
use serde::Serialize;

// ===========================================================================
// Pillar 6.2 Observational / Trace Equivalence Verifier (`trace_equiv`)
// ===========================================================================

#[derive(Serialize)]
struct TraceEquivEntry {
    protocol: String,
    status: String,
    verdict: EquivVerdict,
}

#[derive(Serialize)]
struct TraceEquivResponse {
    ok: bool,
    all_equivalent: bool,
    entries: Vec<TraceEquivEntry>,
    diagnostics: Vec<WasmDiag>,
    error: Option<String>,
}

/// Run the Pillar 6.2 observational / trace-equivalence engine on `.oven` protocol source.
pub(crate) fn trace_equiv(src: &str) -> String {
    let ast = match parse(src) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&TraceEquivResponse {
                ok: false,
                all_equivalent: false,
                entries: Vec::new(),
                diagnostics: parse_errors_to_diags(src, &errs),
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let (_, has_s1_err) = fold_error_diagnostics(OvenVerdict::NoClaims, &compiled.diagnostics);
    let diagnostics = env_diags_to_wasm(src, &compiled.diagnostics);
    match verify_oven_trace_equiv(&compiled.ir, &EquivBudget::default()) {
        Ok(results) => {
            let entries: Vec<TraceEquivEntry> = results
                .into_iter()
                .map(|(protocol, verdict)| {
                    let status = match &verdict {
                        EquivVerdict::Equivalent { .. } => "equivalent",
                        EquivVerdict::Distinguished(_) => "distinguished",
                        EquivVerdict::Inconclusive { .. } => "inconclusive",
                    }
                    .to_string();
                    TraceEquivEntry {
                        protocol,
                        status,
                        verdict,
                    }
                })
                .collect();
            let all_equivalent = !entries.is_empty()
                && entries.iter().all(|e| e.status == "equivalent");
            to_json(&TraceEquivResponse {
                ok: !has_s1_err,
                all_equivalent: !has_s1_err && all_equivalent,
                entries,
                diagnostics,
                error: None,
            })
        }
        Err(err) => to_json(&TraceEquivResponse {
            ok: false,
            all_equivalent: false,
            entries: Vec::new(),
            diagnostics,
            error: Some(err),
        }),
    }
}

// ===========================================================================
// Native Symbolic MSR Engine (`symbolic_msr`, EXPERIMENTAL — Spec 17 W5 / S17-A-04)
// ===========================================================================

#[derive(Serialize)]
struct SymbolicMsrResponse {
    ok: bool,
    engine_id: &'static str,
    trust_level: &'static str,
    experimental_warning: &'static str,
    reports: Vec<SymbolicProtocolReport>,
    diagnostics: Vec<WasmDiag>,
    error: Option<String>,
}

/// Run the native bounded symbolic MSR engine (`proofoven-cryptanalysis::symbolic_msr`)
/// on `.oven` protocol source. Always badged `EXPERIMENTAL` (not a replacement for
/// reference Tamarin `1.12.0` / ProVerif `2.05`).
pub(crate) fn symbolic_msr(src: &str) -> String {
    let ast = match parse(src) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&SymbolicMsrResponse {
                ok: false,
                engine_id: "native-symbolic-msr",
                trust_level: "EXPERIMENTAL",
                experimental_warning:
                    "EXPERIMENTAL native bounded MSR engine (not Tamarin/ProVerif); budget cutoffs fail closed as BudgetExhausted.",
                reports: Vec::new(),
                diagnostics: parse_errors_to_diags(src, &errs),
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let (_, has_s1_err) = fold_error_diagnostics(OvenVerdict::NoClaims, &compiled.diagnostics);
    let diagnostics = env_diags_to_wasm(src, &compiled.diagnostics);
    if has_s1_err {
        return to_json(&SymbolicMsrResponse {
            ok: false,
            engine_id: "native-symbolic-msr",
            trust_level: "EXPERIMENTAL",
            experimental_warning:
                "EXPERIMENTAL native bounded MSR engine (not Tamarin/ProVerif); budget cutoffs fail closed as BudgetExhausted.",
            reports: Vec::new(),
            diagnostics,
            error: Some("Stage 1 static/type check failed".to_string()),
        });
    }

    let reports = analyze_ir_symbolic(&compiled.ir, &MsrBudget::default());
    to_json(&SymbolicMsrResponse {
        ok: true,
        engine_id: "native-symbolic-msr",
        trust_level: "EXPERIMENTAL",
        experimental_warning:
            "EXPERIMENTAL native bounded MSR engine (not Tamarin/ProVerif); budget cutoffs fail closed as BudgetExhausted.",
        reports,
        diagnostics,
        error: None,
    })
}
