use super::soundness::MutantResultRow;
use super::source_ops::generate_source_mutants;
use crate::bake::{
    certify_prover_report, extract_security_claims, gate_analysis_against_claims,
    inject_legacy_primitive_protocol_witnesses, lower_and_check_with_level, Stage4CertOptions,
};
use crate::common::{dedup_diagnostics, emit_io_error, worst_diagnostic_verdict};
use crate::render::{make_table, render_card, RenderConfig};
use comfy_table::{Cell, Color};
use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_cryptanalysis::run_l1_falsifier;
use proofoven_ir::{check_adequacy, OvenVerdict, Severity};
use proofoven_prover::{prove_ir, ProverConfig};
use proofoven_syntax::Level;
use std::fs;
use std::path::Path;
use std::time::Instant;

fn evaluate_source_bake_verdict(
    source_text: &str,
    path_label: &str,
    stem: &str,
    lean_root_opt: Option<&Path>,
) -> (OvenVerdict, bool, Vec<String>, String) {
    let mut codes: Vec<String> = Vec::new();
    let ast = match proofoven_syntax::parse(source_text) {
        Ok(a) => a,
        Err(errs) => {
            for e in &errs {
                codes.push(e.code.clone());
            }
            let detail = errs
                .first()
                .map(|e| format!("parse error: {}", e.message))
                .unwrap_or_else(|| "parse error".to_string());
            return (OvenVerdict::Raw, false, codes, detail);
        }
    };

    // Stage 1: lower_and_check + Adequacy + Plugin schema
    let compiled = lower_and_check_with_level(ast.clone(), None);
    let mut static_diags = compiled.diagnostics;
    static_diags.extend(check_adequacy(&compiled.ir));
    static_diags.extend(DetectorRegistry::validate_oven_plugins(&ast));
    let static_diags = dedup_diagnostics(static_diags);
    for d in static_diags.iter().filter(|d| d.severity == Severity::Error) {
        codes.push(d.code.clone());
    }
    if let Some(worst) = worst_diagnostic_verdict(&static_diags)
        && matches!(worst, OvenVerdict::Raw | OvenVerdict::Underbaked)
    {
        let detail = static_diags
            .iter()
            .find(|d| d.severity == Severity::Error)
            .map(|d| d.message.clone())
            .unwrap_or_else(|| "Stage 1 static check failed".to_string());
        return (worst, false, codes, detail);
    }

    // Stage 2: L1 Falsifier + Legacy Primitive Guardrail (claim-gated)
    let mut analysis = run_l1_falsifier(&compiled.ir);
    inject_legacy_primitive_protocol_witnesses(&ast, &compiled.ir, &mut analysis, false);
    let claims = extract_security_claims(&ast, &compiled.ir);
    if claims.claims.is_empty() {
        return (
            OvenVerdict::NoClaims,
            false,
            vec!["W_BAKE_NO_CLAIMS".to_string()],
            "no security claims in file".to_string(),
        );
    }
    gate_analysis_against_claims(&claims, path_label, &mut analysis);
    for d in &analysis.diagnostics {
        if d.severity == Severity::Error {
            codes.push(d.code.clone());
        }
    }
    if matches!(
        analysis.verdict,
        OvenVerdict::Burnt | OvenVerdict::BurntWeak | OvenVerdict::Underbaked
    ) || analysis
        .witnesses
        .iter()
        .any(|w| w.diagnostic.verdict_impact == OvenVerdict::Burnt)
    {
        let v = if analysis
            .witnesses
            .iter()
            .any(|w| w.diagnostic.verdict_impact == OvenVerdict::Burnt)
        {
            OvenVerdict::Burnt
        } else {
            analysis.verdict
        };
        let detail = analysis
            .witnesses
            .first()
            .map(|w| format!("attack witness {}: {}", w.attack_id, w.summary))
            .unwrap_or_else(|| "Stage 2 falsifier rejected mutant".to_string());
        return (v, false, codes, detail);
    }

    // Stage 3: Game-Hop Prover & Bound Algebra
    let prover_cfg = ProverConfig {
        strict_l3: compiled.ir.level == Level::L3,
        ..ProverConfig::default()
    };
    let prover_report = prove_ir(&compiled.ir, &prover_cfg);
    for d in prover_report
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
    {
        codes.push(d.code.clone());
    }
    if prover_report.verdict != OvenVerdict::Baked {
        let detail = prover_report
            .diagnostics
            .iter()
            .find(|d| d.severity == Severity::Error)
            .map(|d| d.message.clone())
            .unwrap_or_else(|| format!("Stage 3 prover verdict: {:?}", prover_report.verdict));
        return (prover_report.verdict, false, codes, detail);
    }

    // Stage 4: V3 / Kernel Certification (live Lean 4 when lean_root is explicitly provided, R4-PRV-09)
    let use_lean_both = lean_root_opt.is_some();
    let s4_opts = Stage4CertOptions {
        export_lean: None,
        emit_cert: None,
        lean_root_override: lean_root_opt,
        certify_rust: !use_lean_both,
        certify_lean: false,
        certify_both: use_lean_both,
        strict: false,
        no_lean: false,
        no_certify: false,
        cert_v2: false,
    };
    match certify_prover_report(
        &compiled.ir,
        &prover_report,
        compiled.ir.level,
        stem,
        &s4_opts,
    ) {
        Ok(s4) => {
            for d in s4
                .diagnostics
                .iter()
                .filter(|d| d.severity == Severity::Error)
            {
                codes.push(d.code.clone());
            }
            let v3_live_lean_verified = !s4.v3_lean_results.is_empty()
                && s4
                    .v3_lean_results
                    .iter()
                    .all(|r| r.accepted && r.forbidden_axioms.is_empty());
            let mut verdict = OvenVerdict::Baked;
            if let Some(impact) = s4.verdict_impact
                && impact > verdict
            {
                verdict = impact;
            }
            if verdict == OvenVerdict::Baked
                && (!s4.v3_semantic_certified
                    || compiled.ir.level != Level::L3
                    || !v3_live_lean_verified)
            {
                verdict = OvenVerdict::Proofed;
            }
            let detail = s4
                .diagnostics
                .iter()
                .find(|d| d.severity == Severity::Error)
                .map(|d| d.message.clone())
                .unwrap_or(s4.lean_stage_note);
            (verdict, s4.v3_semantic_certified, codes, detail)
        }
        Err((_tgt, err)) => (
            OvenVerdict::Underbaked,
            false,
            vec!["E_IO_OR_CLI".to_string()],
            err,
        ),
    }
}

/// Source-level cryptographic mutation testing (`oven mutate --source <file.oven>`, Spec 15 §2).
pub fn cmd_mutate_source(
    source_path: &Path,
    require_kill_rate: f64,
    lean_root_opt: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
    let start = Instant::now();
    let source_text = match fs::read_to_string(source_path) {
        Ok(s) => s,
        Err(e) => {
            emit_io_error(&source_path.display().to_string(), &e.to_string(), cfg);
            return 1;
        }
    };
    let path_label = source_path.display().to_string();
    let stem = source_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");

    // 1. Confirm baseline passes V3 semantic certification (`Baked` with live Lean 4,
    // `Proofed` under fast Rust V3 pre-filter when `--lean-root` is omitted).
    let (base_verdict, base_v3_cert, base_codes, base_detail) =
        evaluate_source_bake_verdict(&source_text, &path_label, stem, lean_root_opt);
    let expected_baseline = if lean_root_opt.is_some() {
        OvenVerdict::Baked
    } else {
        OvenVerdict::Proofed
    };
    if base_verdict != expected_baseline || !base_v3_cert {
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        let req_label = if lean_root_opt.is_some() {
            "✓ BAKED via live Lean 4 V3"
        } else {
            "◌ PROOFED via Rust V3 pre-filter"
        };
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "mode": "source",
                "source": path_label,
                "baseline_verdict": base_verdict,
                "baseline_codes": base_codes,
                "error": format!(
                    "baseline `{}` did not pass V3 baseline (expected {req_label}, got {:?}: {})",
                    path_label, base_verdict, base_detail
                ),
                "elapsed_ms": elapsed_ms,
            }));
        } else {
            let lines = vec![
                format!("Source    {}", cfg.bold(&path_label)),
                format!("Baseline  {} (required: {req_label})", base_verdict.label()),
                format!("Reason    {base_detail}"),
            ];
            print!(
                "{}",
                render_card(
                    "ProofOven Source Mutation Testing — Baseline Failed",
                    "✗ BASELINE NOT BAKED",
                    &[lines],
                    cfg,
                    Some((239, 68, 68)),
                )
            );
        }
        return 1;
    }

    // 2. Apply all applicable Spec 15 §4.1 source-level mutation operators.
    let candidates = generate_source_mutants(&source_text);
    if candidates.is_empty() {
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "mode": "source",
                "source": path_label,
                "baseline_verdict": base_verdict,
                "total": 0,
                "killed": 0,
                "survived": 0,
                "kill_rate": 0.0,
                "error": "no source-level cryptographic mutation operators matched target file",
                "elapsed_ms": elapsed_ms,
            }));
        } else {
            emit_io_error(
                &path_label,
                "no source-level cryptographic mutation operators matched target file",
                cfg,
            );
        }
        return 1;
    }

    let mut rows: Vec<MutantResultRow> = Vec::with_capacity(candidates.len());
    for cand in candidates {
        let (verdict, mut_v3_cert, codes, detail) =
            evaluate_source_bake_verdict(&cand.mutated_source, &path_label, stem, lean_root_opt);
        // R4-PRV-09: Exclude Stage-1 parse/type `Raw` errors from semantic kill count.
        let killed = !matches!(verdict, OvenVerdict::Baked | OvenVerdict::Raw)
            && !(mut_v3_cert && verdict == OvenVerdict::Proofed);
        let observed_code = codes.first().cloned().unwrap_or_else(|| "NONE".to_string());
        rows.push(MutantResultRow {
            id: cand.id.to_string(),
            target: cand.target.to_string(),
            description: cand.description.to_string(),
            expected_codes: vec!["NOT_BAKED_NON_RAW".to_string()],
            observed_code,
            observed_verdict: verdict,
            killed,
            detail,
        });
    }

    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let total = rows.len();
    let killed_count = rows.iter().filter(|r| r.killed).count();
    let survived_count = total - killed_count;
    let kill_rate = (killed_count as f64) * 100.0 / (total as f64);
    let passed = killed_count == total && kill_rate + 1e-9 >= require_kill_rate;
    let exit_code = if passed { 0 } else { 1 };

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": passed,
            "mode": "source",
            "source": path_label,
            "baseline_verdict": base_verdict,
            "total": total,
            "killed": killed_count,
            "survived": survived_count,
            "kill_rate": kill_rate,
            "required_kill_rate": require_kill_rate,
            "elapsed_ms": elapsed_ms,
            "results": rows,
        }));
        return exit_code;
    }

    let mut table = make_table(
        &["Mutant ID", "Target", "Description", "Observed Code", "Verdict", "Status"],
        cfg,
    );
    for r in &rows {
        let status_str = if r.killed { "KILLED" } else { "SURVIVED" };
        let status_cell = if cfg.use_color {
            let rgb = if r.killed {
                Color::Rgb { r: 52, g: 211, b: 153 }
            } else {
                Color::Rgb { r: 239, g: 68, b: 68 }
            };
            Cell::new(status_str).fg(rgb)
        } else {
            Cell::new(status_str)
        };
        table.add_row(vec![
            Cell::new(&r.id),
            Cell::new(&r.target),
            Cell::new(&r.description),
            Cell::new(&r.observed_code),
            Cell::new(r.observed_verdict.label()),
            status_cell,
        ]);
    }

    let header = vec![
        format!("Source    {}", cfg.bold(&path_label)),
        format!("Baseline  {} (V3 semantic certified)", cfg.emerald("✓ BAKED")),
        format!(
            "Killed: {killed_count} / {total} ({kill_rate:.1}%)  (required: {require_kill_rate:.1}%, {elapsed_ms:.1}ms)"
        ),
    ];
    let table_lines: Vec<String> = table.to_string().lines().map(|l| l.to_string()).collect();
    let badge = if passed {
        cfg.emerald(&format!("✓ {killed_count}/{total} ({kill_rate:.1}%)"))
    } else {
        cfg.crimson(&format!("✗ {killed_count}/{total} ({kill_rate:.1}%)"))
    };
    let accent = if passed { (52, 211, 153) } else { (239, 68, 68) };

    print!(
        "{}",
        render_card(
            "ProofOven Source-Level Mutation Testing (Spec 15 §2)",
            &badge,
            &[header, table_lines],
            cfg,
            Some(accent),
        )
    );
    exit_code
}
