use crate::common::{
    env_diags_to_wasm, fold_error_diagnostics, invalid_target_bits_diag, is_failing_verdict,
    parse_errors_to_diags, promote_verdict, to_json, validate_target_bits, wasm_provenance,
    WasmDiag,
};
use crate::stage_gate::{run_extra_cryptanalysis_checks, run_wasm_stage1_stage2_gate};
use proofoven_cryptanalysis::{attack_summary, run_l1_falsifier};
use proofoven_ir::{
    lower_and_check, BurnCause, ClaimProvenance, DiagnosticEnvelope, OvenVerdict,
};
use proofoven_latex::{export_latex, LatexStyle};
use proofoven_pipeline::{
    collect_uncovered_security_target_diags, dedup_diagnostics, validate_claim_notion_resolution,
};
use proofoven_prover::{prove_ir, ComplexityEstimate, HopStatus, ProverConfig};
use proofoven_syntax::{parse, Span};
use serde::Serialize;
use std::collections::BTreeSet;

#[derive(Serialize)]
struct AttackResponse {
    ok: bool,
    verdict: String,
    pub provenance: ClaimProvenance,
    summary: String,
    witnesses: serde_json::Value,
    horizon: serde_json::Value,
    diagnostics: Vec<WasmDiag>,
    error: Option<String>,
}

pub(crate) fn attack(source: &str) -> String {
    let ast = match parse(source) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&AttackResponse {
                ok: false,
                verdict: "RAW".to_string(),
                provenance: wasm_provenance(),
                summary: "Parse failed".to_string(),
                witnesses: serde_json::Value::Array(vec![]),
                horizon: serde_json::Value::Null,
                diagnostics: parse_errors_to_diags(source, &errs),
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let (s1_only_verdict, has_s1_err) =
        fold_error_diagnostics(OvenVerdict::Baked, &compiled.diagnostics);
    let mut analysis = run_l1_falsifier(&compiled.ir);
    if s1_only_verdict != OvenVerdict::Raw {
        run_extra_cryptanalysis_checks(&compiled.ir, &mut analysis);
    }
    let summary = attack_summary(&analysis);
    let mut all_env = compiled.diagnostics.clone();
    all_env.extend(analysis.diagnostics.clone());
    all_env = dedup_diagnostics(all_env);
    let all_diags = env_diags_to_wasm(source, &all_env);

    let (folded_s1, _) = fold_error_diagnostics(analysis.verdict, &compiled.diagnostics);
    let (final_verdict, has_s2_err) = fold_error_diagnostics(folded_s1, &analysis.diagnostics);
    let has_inconclusive = analysis
        .diagnostics
        .iter()
        .any(|d| d.code == "W_ATTACK_INCONCLUSIVE");
    let has_verified_witness = analysis.witnesses.iter().any(|w| w.reexecuted_verified);
    let ok = !has_s1_err
        && !has_s2_err
        && !has_inconclusive
        && !has_verified_witness
        && !matches!(
            final_verdict,
            OvenVerdict::Raw | OvenVerdict::Burnt | OvenVerdict::BurntWeak
        );

    to_json(&AttackResponse {
        ok,
        verdict: format!("{final_verdict:?}"),
        provenance: wasm_provenance(),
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
    verdict: String,
    pub provenance: ClaimProvenance,
    estimates: serde_json::Value,
    diagnostics: Vec<WasmDiag>,
    error: Option<String>,
}

pub(crate) fn estimate(source: &str, target_bits: f64, quantum: bool) -> String {
    let target_bits = match validate_target_bits(target_bits) {
        Ok(v) => v,
        Err(msg) => {
            return to_json(&EstimateResponse {
                ok: false,
                verdict: "Raw".to_string(),
                provenance: wasm_provenance(),
                estimates: serde_json::Value::Array(vec![]),
                diagnostics: vec![invalid_target_bits_diag(&msg)],
                error: Some(msg),
            });
        }
    };

    let ast = match parse(source) {
        Ok(a) => a,
        Err(errs) => {
            return to_json(&EstimateResponse {
                ok: false,
                verdict: "Raw".to_string(),
                provenance: wasm_provenance(),
                estimates: serde_json::Value::Array(vec![]),
                diagnostics: parse_errors_to_diags(source, &errs),
                error: Some("Syntax error in .oven source".to_string()),
            });
        }
    };

    let compiled = lower_and_check(ast);
    let gate = run_wasm_stage1_stage2_gate(source, &compiled);
    let cfg = ProverConfig {
        target_bits,
        quantum,
        strict_l3: false,
        ..ProverConfig::default()
    };

    let mut prover_report = prove_ir(&compiled.ir, &cfg);
    let mut all_env = compiled.diagnostics.clone();
    all_env.extend(validate_claim_notion_resolution(
        &compiled.ir.ast,
        &compiled.ir,
    ));

    let mut has_admit = false;
    let mut has_failing_thm = false;
    let mut extra_diags = Vec::new();
    for thm in &mut prover_report.theorems {
        let thm_has_inconc = thm
            .hops
            .iter()
            .any(|h| h.status == HopStatus::Inconclusive);
        let thm_has_admit = thm.admit_count > 0
            || thm.hops.iter().any(|h| h.status == HopStatus::Admitted);
        if thm_has_admit {
            has_admit = true;
        }
        if thm_has_inconc {
            thm.verdict = promote_verdict(thm.verdict, OvenVerdict::Underbaked);
            prover_report.verdict = promote_verdict(prover_report.verdict, OvenVerdict::Underbaked);
            extra_diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNCHECKED_TACTIC",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    format!(
                        "Theorem `{}` retains inconclusive hop(s) that were not certified in WASM; security estimate is unverified.",
                        thm.theorem_name
                    ),
                )
                .with_cause(BurnCause::CapabilityGap),
            );
        }
        if is_failing_verdict(thm.verdict) {
            has_failing_thm = true;
        }
        if (thm_has_inconc || thm_has_admit || is_failing_verdict(thm.verdict))
            && let Some(est) = thm.complexity.as_mut()
        {
            est.meets_target = false;
        }
        extra_diags.extend(thm.diagnostics.clone());
    }

    let empty_usize = BTreeSet::new();
    let empty_strs = BTreeSet::new();
    let (omitted_diags, _) = collect_uncovered_security_target_diags(
        &compiled.ir.ast,
        &compiled.ir,
        &prover_report,
        &empty_usize,
        &empty_strs,
        &empty_strs,
    );
    let has_omitted_proof = !omitted_diags.is_empty();

    all_env.extend(prover_report.diagnostics.clone());
    all_env.extend(extra_diags);
    all_env.extend(omitted_diags);
    all_env = dedup_diagnostics(all_env);

    let mut wasm_diags = gate.diagnostics;
    let gate_codes: BTreeSet<(String, String, usize, usize)> = wasm_diags
        .iter()
        .map(|d| (d.code.clone(), d.message.clone(), d.line, d.col))
        .collect();
    for d in env_diags_to_wasm(source, &all_env) {
        if !gate_codes.contains(&(d.code.clone(), d.message.clone(), d.line, d.col)) {
            wasm_diags.push(d);
        }
    }

    let mut estimates: Vec<ComplexityEstimate> = prover_report
        .theorems
        .iter()
        .filter_map(|t| t.complexity.clone())
        .collect();
    let (folded_prover_verdict, has_any_err) = fold_error_diagnostics(prover_report.verdict, &all_env);
    let folded_verdict = promote_verdict(gate.verdict, folded_prover_verdict);
    if gate.failed || is_failing_verdict(folded_verdict) {
        for est in &mut estimates {
            est.meets_target = false;
        }
    }
    let any_below_target = estimates.iter().any(|e| !e.meets_target);
    let ok = !gate.failed
        && !has_any_err
        && !has_admit
        && !has_omitted_proof
        && !has_failing_thm
        && !any_below_target
        && !is_failing_verdict(folded_verdict)
        && folded_verdict != OvenVerdict::ParBaked;

    to_json(&EstimateResponse {
        ok,
        verdict: format!("{folded_verdict:?}"),
        provenance: wasm_provenance(),
        estimates: serde_json::to_value(&estimates).unwrap_or(serde_json::Value::Array(vec![])),
        diagnostics: wasm_diags,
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

pub(crate) fn cook_latex(source: &str, style: &str) -> String {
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

    let (_, has_s1_err) = fold_error_diagnostics(OvenVerdict::NoClaims, &compiled.diagnostics);
    match export_latex(&compiled.ir, latex_style, false) {
        Ok(bundle) => to_json(&CookLatexResponse {
            ok: !has_s1_err,
            tex: Some(bundle.tex),
            tikz: Some(bundle.tikz),
            bigo_table: Some(bundle.bigo_table),
            bibtex: Some(bundle.bibtex),
            diagnostics: env_diags_to_wasm(source, &compiled.diagnostics),
            error: if has_s1_err {
                Some("Static check failed; LaTeX output may be incomplete".to_string())
            } else {
                None
            },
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
