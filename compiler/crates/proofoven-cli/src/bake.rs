use crate::common::{
    emit_io_error, find_lean_root, level_name, metric_label, parse_and_lower_file, parse_level,
    short_digest, worst_diagnostic_verdict,
};
use crate::estimate::render_complexity_section;
use crate::render::{render_card, render_diagnostics, render_source_snippet, RenderConfig};
use crate::sarif::build_sarif;
use proofoven_cryptanalysis::{
    run_l1_falsifier, AnalysisReport, AttackWitness, EpistemicHorizonReceipt,
};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_lean_bridge::{emit_lean_certificate, verify_with_lean, LeanCertResult};
use proofoven_prover::{prove_ir, HopStatus, ProverConfig, SecurityMetric};
use proofoven_syntax::{Level, Span};
use std::fs;
use std::path::Path;
use std::time::Instant;

pub struct BakeOptions<'a> {
    pub level: Option<&'a str>,
    pub strict: bool,
    pub target_bits: f64,
    pub metric: SecurityMetric,
    pub quantum: bool,
    pub export_lean: Option<&'a Path>,
    pub no_lean: bool,
}

fn format_witness_lines(
    filename: &str,
    source: &str,
    idx: usize,
    w: &AttackWitness,
    cfg: &RenderConfig,
) -> Vec<String> {
    let accent = cfg.verdict_border_rgb(w.diagnostic.verdict_impact);
    let mut lines = Vec::new();
    lines.push(format!(
        "{} {} target=`{}` ({})",
        cfg.crimson(&format!("Defect #{}: [{}]", idx + 1, w.attack_id)),
        cfg.bold(&w.attack_class),
        cfg.cyan(&w.target_name),
        if w.reexecuted_verified {
            cfg.emerald("VERIFIED re-executed")
        } else {
            cfg.amber("unverified")
        }
    ));
    lines.push(format!("  Code    : {}", w.diagnostic.code));
    lines.push(format!("  Summary : {}", w.summary));
    if let Some(hop) = &w.diagnostic.failing_hop {
        lines.push(format!("  Hop     : {hop}"));
    }
    if let Some(cause) = &w.diagnostic.burn_cause {
        lines.push(format!("  Cause   : {cause:?}"));
    }
    if let Some(sec) = &w.recovered_secret {
        lines.push(format!("  Secret  : {}", cfg.orange(sec)));
    }
    if let Some(adv) = w.observed_advantage {
        if let Some(bound) = w.claimed_bound {
            lines.push(format!(
                "  Adv     : {:.4} (claimed bound: {:.4})",
                adv, bound
            ));
        } else {
            lines.push(format!("  Adv     : {:.4}", adv));
        }
    }
    if w.diagnostic.primary_span.line > 0
        || w.diagnostic.primary_span.end > w.diagnostic.primary_span.start
    {
        lines.extend(render_source_snippet(
            filename,
            source,
            w.diagnostic.primary_span,
            &w.attack_id,
            cfg,
            accent,
        ));
    }
    if !w.trace_steps.is_empty() {
        lines.push(format!("  {}", cfg.bold("Re-Executed Witness Trace:")));
        for step in &w.trace_steps {
            lines.push(format!("    → {step}"));
        }
    }
    if !w.repair_recipe.is_empty() {
        lines.push(format!("  {}", cfg.gold("Repair Recipe:")));
        for (i, tip) in w.repair_recipe.iter().enumerate() {
            lines.push(format!("    {}. {tip}", i + 1));
        }
    }
    lines
}

fn format_horizon_lines(horizon: &EpistemicHorizonReceipt, cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![
        cfg.bold("Epistemic Horizon Receipt"),
        format!("  Status  : {}", horizon.verdict_label),
        format!("  Bounds  : {}", horizon.horizon_bounds),
        format!("  Checked : {} attack class(es)", horizon.searched_attacks.len()),
        format!("  {}", cfg.dim("Unmodeled classes (NOT ruled out):")),
    ];
    for cls in &horizon.unmodeled_classes {
        lines.push(format!("    - {cls}"));
    }
    lines
}

fn render_burnt_card(
    title: &str,
    filename: &str,
    source: &str,
    report: &AnalysisReport,
    elapsed_ms: f64,
    cfg: &RenderConfig,
) -> String {
    let verdict = report.verdict;
    let header = vec![
        format!("Target   {}", cfg.bold(filename)),
        format!(
            "Verdict  {}  ({} verified witness(es), {:.1}ms)",
            cfg.verdict_badge(verdict),
            report.witnesses.len(),
            elapsed_ms
        ),
    ];
    let mut sections = vec![header];

    for (i, w) in report.witnesses.iter().enumerate() {
        sections.push(format_witness_lines(filename, source, i, w, cfg));
    }

    let extra_diags: Vec<&DiagnosticEnvelope> = report
        .diagnostics
        .iter()
        .filter(|d| {
            !report
                .witnesses
                .iter()
                .any(|w| w.diagnostic.code == d.code && w.diagnostic.message == d.message)
        })
        .collect();
    if !extra_diags.is_empty() {
        let owned: Vec<DiagnosticEnvelope> = extra_diags.into_iter().cloned().collect();
        let mut dsec = vec![cfg.bold("Additional Findings")];
        dsec.extend(render_diagnostics(filename, source, &owned, cfg));
        sections.push(dsec);
    }

    sections.push(format_horizon_lines(&report.horizon, cfg));
    render_card(
        title,
        &format!("{} [{:.0}ms]", cfg.verdict_badge(verdict), elapsed_ms),
        &sections,
        cfg,
        Some(cfg.verdict_border_rgb(verdict)),
    )
}

fn verdict_priority(v: OvenVerdict) -> u8 {
    match v {
        OvenVerdict::Baked => 0,
        OvenVerdict::ParBaked => 1,
        OvenVerdict::BurntWeak => 2,
        OvenVerdict::Underbaked => 3,
        OvenVerdict::Burnt => 4,
        OvenVerdict::Raw => 5,
    }
}

fn combine_verdict(a: OvenVerdict, b: OvenVerdict) -> OvenVerdict {
    if verdict_priority(b) > verdict_priority(a) {
        b
    } else {
        a
    }
}

fn hop_status_label(status: HopStatus) -> &'static str {
    match status {
        HopStatus::Verified => "✓ verified",
        HopStatus::Admitted => "◐ admitted",
        HopStatus::Failed => "✗ failed",
        HopStatus::Inconclusive => "? inconclusive",
    }
}

pub fn cmd_bake(file: &Path, opts: &BakeOptions<'_>, cfg: &RenderConfig) -> i32 {
    let start = Instant::now();
    let requested_level = match opts.level {
        Some(l) => match parse_level(l) {
            Ok(lv) => Some(lv),
            Err(e) => {
                emit_io_error("bake", &e, cfg);
                return 1;
            }
        },
        None => None,
    };

    // Stage 1: Pre-Heat (Parse + lower_and_check + Adequacy Gate)
    let loaded = match parse_and_lower_file(file, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };
    let ir = &loaded.ir;
    let eff_level = requested_level.unwrap_or(ir.level);
    let stem = file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");

    if let Some(worst) = worst_diagnostic_verdict(&loaded.diagnostics)
        && (worst == OvenVerdict::Raw || worst == OvenVerdict::Underbaked)
    {
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        let exit_code = worst.exit_code(opts.strict);
        if cfg.is_sarif() {
            cfg.print_json(&build_sarif("bake", &loaded.path, &loaded.source, &loaded.diagnostics));
            return exit_code;
        }
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "stage": "preheat",
                "verdict": worst,
                "exit_code": exit_code,
                "file": loaded.path,
                "level": level_name(eff_level),
                "blake3_digest": ir.blake3_digest,
                "elapsed_ms": elapsed_ms,
                "diagnostics": loaded.diagnostics,
            }));
            return exit_code;
        }
        let stage_msg = if worst == OvenVerdict::Raw {
            "Stage 1 (Pre-Heat) failed: syntax/type/static errors."
        } else {
            "Stage 1 (Adequacy Gate) blocked: model inadequacy or missing assumptions."
        };
        let mut sections = vec![vec![
            format!("Target  {}", cfg.bold(&loaded.path)),
            format!(
                "Level   {}  ·  BLAKE3: {}",
                level_name(eff_level),
                short_digest(&ir.blake3_digest)
            ),
            format!("Status  {stage_msg}"),
        ]];
        sections.push(render_diagnostics(
            &loaded.path,
            &loaded.source,
            &loaded.diagnostics,
            cfg,
        ));
        print!(
            "{}",
            render_card(
                "ProofOven Bake",
                &format!("{} [{:.0}ms]", cfg.verdict_badge(worst), elapsed_ms),
                &sections,
                cfg,
                Some(cfg.verdict_border_rgb(worst))
            )
        );
        return exit_code;
    }

    // Stage 2: L1 Falsifier & Cryptanalysis
    let analysis = run_l1_falsifier(ir);
    let has_burnt = analysis.verdict == OvenVerdict::Burnt
        || analysis
            .witnesses
            .iter()
            .any(|w| w.diagnostic.verdict_impact == OvenVerdict::Burnt);

    if has_burnt
        || analysis.verdict == OvenVerdict::BurntWeak
        || analysis.verdict == OvenVerdict::Underbaked
    {
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        let final_verdict = if has_burnt {
            OvenVerdict::Burnt
        } else {
            analysis.verdict
        };
        let exit_code = final_verdict.exit_code(opts.strict);
        if cfg.is_sarif() {
            let mut all_diags = loaded.diagnostics.clone();
            all_diags.extend(analysis.diagnostics.clone());
            cfg.print_json(&build_sarif("bake", &loaded.path, &loaded.source, &all_diags));
            return exit_code;
        }
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "stage": "falsifier",
                "verdict": final_verdict,
                "exit_code": exit_code,
                "file": loaded.path,
                "level": level_name(eff_level),
                "blake3_digest": ir.blake3_digest,
                "proof_pure_digest": ir.proof_pure_digest,
                "elapsed_ms": elapsed_ms,
                "report": analysis,
            }));
            return exit_code;
        }
        print!(
            "{}",
            render_burnt_card(
                "ProofOven Bake — Burnt Forensics",
                &loaded.path,
                &loaded.source,
                &analysis,
                elapsed_ms,
                cfg,
            )
        );
        return exit_code;
    }

    // Stage 3: Game-Hop Prover & Bound Algebra
    // Enforce L3 admit ban strictly when the source file itself declares `level L3`;
    // Phase 1 files declared at L0/L1/L2 keep PAR-BAKED (exit 2 under --strict) even
    // when invoked with `--profile camera-ready`.
    let prover_cfg = ProverConfig {
        target_bits: opts.target_bits,
        metric: opts.metric,
        quantum: opts.quantum,
        strict_l3: ir.level == Level::L3,
    };
    let prover_report = prove_ir(ir, &prover_cfg);
    let mut final_verdict = combine_verdict(
        if analysis.verdict == OvenVerdict::ParBaked {
            OvenVerdict::ParBaked
        } else {
            OvenVerdict::Baked
        },
        prover_report.verdict,
    );
    let mut all_diags = loaded.diagnostics.clone();
    all_diags.extend(prover_report.diagnostics.clone());

    let open_admits: usize = ir
        .theorem_items
        .iter()
        .map(|t| t.admit_count)
        .sum::<usize>()
        .max(prover_report.theorems.iter().map(|t| t.admit_count).sum());
    if open_admits > 0 && final_verdict == OvenVerdict::Baked {
        final_verdict = OvenVerdict::ParBaked;
    }

    // Stage 4: Live Lean 4 Kernel Certification & `#print axioms`
    let lean_root = find_lean_root(None);
    let mut emitted_lean_path: Option<String> = None;
    let mut lean_cert: Option<LeanCertResult> = None;
    let mut lean_stage_note: String;

    let should_emit_lean = !prover_report.theorems.is_empty()
        && (eff_level >= Level::L2 || opts.export_lean.is_some());
    if should_emit_lean {
        let cert_source = emit_lean_certificate(ir, &prover_report);
        if let Some(dir) = opts.export_lean {
            if let Err(e) = fs::create_dir_all(dir) {
                emit_io_error(
                    &dir.display().to_string(),
                    &format!("failed to create --export-lean directory: {e}"),
                    cfg,
                );
                return 1;
            }
            let out_file = dir.join(format!("{stem}.lean"));
            if let Err(e) = fs::write(&out_file, &cert_source) {
                emit_io_error(&out_file.display().to_string(), &e.to_string(), cfg);
                return 1;
            }
            emitted_lean_path = Some(out_file.display().to_string());
        }

        if eff_level == Level::L3 && !opts.no_lean && prover_report.verdict == OvenVerdict::Baked {
            if let Some(ref root) = lean_root {
                match verify_with_lean(ir, &prover_report, root) {
                    Ok(res) => {
                        if res.verified && res.axiom_audit_clean {
                            lean_stage_note = format!(
                                "Live Lean 4 kernel verified `{}` ({}ms, axioms: [{}])",
                                res.module_name,
                                res.elapsed_ms,
                                res.axioms_used.join(", ")
                            );
                        } else {
                            let code = if !res.axiom_audit_clean {
                                "E_LEAN_AXIOM_AUDIT_FAIL"
                            } else {
                                "E_LEAN_KERNEL_REJECT"
                            };
                            all_diags.push(DiagnosticEnvelope::error(
                                code,
                                OvenVerdict::Burnt,
                                Span::default(),
                                format!(
                                    "Lean 4 certificate `{}` failed verification: {}",
                                    res.module_name,
                                    res.stderr.trim()
                                ),
                            ));
                            final_verdict = combine_verdict(final_verdict, OvenVerdict::Burnt);
                            lean_stage_note = format!(
                                "Live Lean 4 verification FAILED ({code})"
                            );
                        }
                        lean_cert = Some(res);
                    }
                    Err(err) => {
                        all_diags.push(DiagnosticEnvelope::error(
                            "E_LEAN_BRIDGE_ERROR",
                            OvenVerdict::Burnt,
                            Span::default(),
                            format!("Lean 4 verification error: {err}"),
                        ));
                        final_verdict = combine_verdict(final_verdict, OvenVerdict::Burnt);
                        lean_stage_note = format!("Live Lean 4 invocation error: {err}");
                    }
                }
            } else {
                lean_stage_note = "Lean 4 workspace (`lean/`) not found; certificate emitted without live check".to_string();
            }
        } else if opts.no_lean {
            lean_stage_note = "Skipped live Lean 4 check (--no-lean)".to_string();
        } else if eff_level == Level::L3 && prover_report.verdict != OvenVerdict::Baked {
            lean_stage_note = "Skipped live Lean 4 check (Stage 3 did not reach BAKED)".to_string();
        } else {
            lean_stage_note = format!(
                "Lean 4 ProofCertificateV1 emitted (live kernel runs at L3; current level {})",
                level_name(eff_level)
            );
        }
    } else if opts.export_lean.is_some() {
        lean_stage_note = "No theorems in file to emit Lean 4 certificate".to_string();
    } else {
        lean_stage_note = "No Lean 4 certificate required for this level/file".to_string();
    }

    if let Some(ref p) = emitted_lean_path {
        lean_stage_note.push_str(&format!(" → {p}"));
    }

    // Stage 5: Concrete Bit-Security & Tightness Probe
    let complexities: Vec<_> = prover_report
        .theorems
        .iter()
        .filter_map(|t| t.complexity.clone())
        .collect();

    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let exit_code = final_verdict.exit_code(opts.strict);

    if cfg.is_sarif() {
        cfg.print_json(&build_sarif("bake", &loaded.path, &loaded.source, &all_diags));
        return exit_code;
    }

    if cfg.is_json() {
        let stage = match final_verdict {
            OvenVerdict::Burnt if lean_cert.as_ref().is_some_and(|c| !c.verified || !c.axiom_audit_clean) => "lean",
            OvenVerdict::Burnt | OvenVerdict::Underbaked => "prover",
            OvenVerdict::BurntWeak => "complexity",
            _ => "certify",
        };
        cfg.print_json(&serde_json::json!({
            "ok": exit_code == 0,
            "stage": stage,
            "verdict": final_verdict,
            "exit_code": exit_code,
            "strict": opts.strict,
            "file": loaded.path,
            "level": level_name(eff_level),
            "target_bits": opts.target_bits,
            "metric": metric_label(opts.metric),
            "quantum": opts.quantum,
            "blake3_digest": ir.blake3_digest,
            "proof_pure_digest": ir.proof_pure_digest,
            "open_admits": open_admits,
            "elapsed_ms": elapsed_ms,
            "diagnostics": all_diags,
            "prover": prover_report,
            "lean_cert": lean_cert,
            "exported_lean": emitted_lean_path,
            "complexity": complexities,
            "horizon": analysis.horizon,
        }));
        return exit_code;
    }

    let header = vec![
        format!(
            "Target   {}  ·  Level: {}  ·  Metric: {}  ·  Target: {:.1} b{}",
            cfg.bold(&loaded.path),
            level_name(eff_level),
            metric_label(opts.metric),
            opts.target_bits,
            if opts.quantum { " (quantum)" } else { "" }
        ),
        format!(
            "Digest   IR {}  ·  Proof-Pure {}",
            cfg.cyan(short_digest(&ir.blake3_digest)),
            cfg.dim(short_digest(&ir.proof_pure_digest))
        ),
        format!(
            "Counts   {} proto(s), {} theorem(s), {} cipher/alg item(s), {} open admit(s)",
            ir.proto_items.len(),
            ir.theorem_items.len(),
            ir.bitword_items.len() + ir.alglatq_items.len(),
            open_admits
        ),
    ];

    let mut fine_print = vec![
        cfg.bold("5-Stage Pipeline Receipt"),
        "  • Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed".to_string(),
        "  • Stage 2 (L1 Falsifier): 0 verified attack witnesses found".to_string(),
        format!(
            "  • Stage 3 (Game-Hop Prover): {} theorem(s)/lemma(s) → {}",
            prover_report.theorems.len(),
            prover_report.verdict.label()
        ),
        format!("  • Stage 4 (Lean 4 Kernel): {lean_stage_note}"),
        if complexities.is_empty() {
            "  • Stage 5 (Bit-Security Probe): no computational theorems refined".to_string()
        } else {
            format!(
                "  • Stage 5 (Bit-Security Probe): evaluated {} theorem(s) at {:.1} b ({})",
                complexities.len(),
                opts.target_bits,
                metric_label(opts.metric)
            )
        },
        "  • Scope: Bounded falsification does NOT claim unconditional security.".to_string(),
    ];

    if !prover_report.theorems.is_empty() {
        fine_print.push(cfg.bold("Proof & Bound Chain"));
        for thm in &prover_report.theorems {
            fine_print.push(format!(
                "  [{}] {}  claimed=`{}`  summed=`{}`  ({})",
                thm.verdict.label(),
                cfg.bold(&thm.theorem_name),
                thm.claimed_bound,
                thm.summed_hop_bound,
                if thm.bound_algebra_valid {
                    "bound valid"
                } else {
                    "bound INVALID"
                }
            ));
            for hop in &thm.hops {
                fine_print.push(format!(
                    "    {} {} ~> {} by {} | loss: {}",
                    hop_status_label(hop.status),
                    hop.from_game,
                    hop.to_game,
                    hop.strategy,
                    hop.loss_expr
                ));
            }
        }
    }

    let mut sections = vec![header, fine_print];

    if !complexities.is_empty() {
        let mut csec = vec![cfg.bold("Stage 5 — Concrete Bit-Security & Tightness Probe")];
        for est in &complexities {
            csec.extend(render_complexity_section(est, cfg));
        }
        sections.push(csec);
    }

    let errs: Vec<_> = all_diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .cloned()
        .collect();
    if !errs.is_empty() {
        let mut esec = vec![cfg.crimson("Diagnostics")];
        esec.extend(render_diagnostics(&loaded.path, &loaded.source, &errs, cfg));
        sections.push(esec);
    }

    let warnings: Vec<_> = all_diags
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .cloned()
        .collect();
    if !warnings.is_empty() && !cfg.quiet {
        let mut wsec = vec![cfg.amber("Warnings")];
        wsec.extend(render_diagnostics(&loaded.path, &loaded.source, &warnings, cfg));
        sections.push(wsec);
    }

    sections.push(format_horizon_lines(&analysis.horizon, cfg));

    let title = match final_verdict {
        OvenVerdict::BurntWeak => "ProofOven Bake — Weak Bit-Security",
        OvenVerdict::Burnt => "ProofOven Bake — Burnt Forensics",
        _ => "ProofOven Bake",
    };

    print!(
        "{}",
        render_card(
            title,
            &format!("{} [{:.0}ms]", cfg.verdict_badge(final_verdict), elapsed_ms),
            &sections,
            cfg,
            Some(cfg.verdict_border_rgb(final_verdict))
        )
    );
    exit_code
}

pub fn cmd_attack(file: &Path, cfg: &RenderConfig) -> i32 {
    let start = Instant::now();
    let loaded = match parse_and_lower_file(file, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };
    let report = run_l1_falsifier(&loaded.ir);
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let exit_code = if !report.witnesses.is_empty() || report.verdict == OvenVerdict::Burnt {
        OvenVerdict::Burnt.exit_code(false)
    } else {
        0
    };

    if cfg.is_sarif() {
        cfg.print_json(&build_sarif(
            "attack",
            &loaded.path,
            &loaded.source,
            &report.diagnostics,
        ));
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": exit_code == 0,
            "file": loaded.path,
            "elapsed_ms": elapsed_ms,
            "exit_code": exit_code,
            "report": report,
        }));
        return exit_code;
    }

    if !report.witnesses.is_empty() || report.verdict == OvenVerdict::Burnt {
        print!(
            "{}",
            render_burnt_card(
                "ProofOven Attack",
                &loaded.path,
                &loaded.source,
                &report,
                elapsed_ms,
                cfg,
            )
        );
    } else {
        let sections = vec![
            vec![
                format!("Target  {}", cfg.bold(&loaded.path)),
                format!("Digest  {}", cfg.cyan(short_digest(&loaded.ir.blake3_digest))),
                format!("Result  {}", cfg.emerald(&report.horizon.verdict_label)),
            ],
            format_horizon_lines(&report.horizon, cfg),
        ];
        print!(
            "{}",
            render_card(
                "ProofOven Attack",
                &format!("NO WITNESS [{:.0}ms]", elapsed_ms),
                &sections,
                cfg,
                Some((52, 211, 153))
            )
        );
    }
    exit_code
}
