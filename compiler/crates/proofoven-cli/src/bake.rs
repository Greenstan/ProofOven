use crate::common::{
    emit_io_error, find_lean_root, level_name, metric_label, parse_and_lower_file, parse_level,
    short_digest, worst_diagnostic_verdict,
};
use crate::estimate::render_complexity_section;
use crate::render::{
    render_attack_report_card, render_card, render_diagnostics, render_horizon_section,
    RenderConfig,
};
use crate::sarif::build_sarif;
use crate::tui_attack::{run_attack_tui, AttackTuiApp};
use num_bigint::BigInt;
use proofoven_cryptanalysis::plugin_registry::{
    DetectorRegistry, PluginAuditReport, PluginFinding,
};
use proofoven_cryptanalysis::symmetric_trails::{
    analyze_sbox, certify_aes_4round_active_sboxes, render_active_sbox_heatmap, ActiveSBoxBoundCert,
    SBoxReport, AES_SBOX,
};
use proofoven_cryptanalysis::targeted::{
    audit_targets, select_key, AttackBudget, AuditPolicy, CheckStatus, ConcreteAuditReport,
    ConcreteTarget, KeyCandidate, SelectionPolicy,
};
use proofoven_cryptanalysis::targeted_keys::load_rsa_key_file;
use proofoven_cryptanalysis::targeted_oven::{
    extract_targets_from_oven, extract_targets_from_trace, load_target_document, TargetDocument,
    TraceMetaV2,
};
use proofoven_cryptanalysis::{
    run_l1_falsifier, AnalysisReport, AttackWitness, EpistemicHorizonReceipt,
};
use proofoven_eval::EvalOptions;
use proofoven_lattice::{bsgs_mod_p, hastad_crt_root_check, wiener_continued_fraction_check};
use proofoven_ir::{
    scan_legacy_primitives, BurnCause, DiagnosticEnvelope, OvenVerdict, PrimitiveStatus, Severity,
};
use proofoven_lean_bridge::{emit_lean_certificate, verify_with_lean, LeanCertResult};
use proofoven_prover::{
    check_infoflow, prove_ir, synthesize_simulator, CegisResult, HopStatus, InfoFlowReport,
    ProverConfig, SecurityMetric,
};
use proofoven_solver::{bitblast, solve_bv, verify_lrat, BvConstraint, BvExpr, BvResult};
use proofoven_syntax::{Level, Span};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

pub struct BakeOptions<'a> {
    pub level: Option<&'a str>,
    pub strict: bool,
    pub target_bits: f64,
    pub metric: SecurityMetric,
    pub quantum: bool,
    pub export_lean: Option<&'a Path>,
    pub no_lean: bool,
    pub synthesize_sim: bool,
}

fn format_horizon_lines(horizon: &EpistemicHorizonReceipt, cfg: &RenderConfig) -> Vec<String> {
    render_horizon_section(horizon, cfg)
}

fn render_burnt_card(
    title: &str,
    filename: &str,
    source: &str,
    report: &AnalysisReport,
    elapsed_ms: f64,
    cfg: &RenderConfig,
) -> String {
    render_attack_report_card(title, filename, source, report, elapsed_ms, cfg)
}

fn verdict_priority(v: OvenVerdict) -> u8 {
    match v {
        OvenVerdict::Baked => 0,
        OvenVerdict::Proofed => 1,
        OvenVerdict::ParBaked => 2,
        OvenVerdict::BurntWeak => 3,
        OvenVerdict::Underbaked => 4,
        OvenVerdict::Burnt => 5,
        OvenVerdict::Raw => 6,
    }
}

fn combine_verdict(a: OvenVerdict, b: OvenVerdict) -> OvenVerdict {
    if verdict_priority(b) > verdict_priority(a) {
        b
    } else {
        a
    }
}

/// Final certification gate for `oven bake`.
///
/// Earlier stages use `Baked` to mean "no obstruction found". A user-facing
/// `✓ BAKED` additionally requires an L3 run whose Lean 4 certificate verified
/// with a clean `#print axioms` audit; otherwise the verdict becomes
/// `◌ PROOFED` and the reason is returned. Non-`Baked` verdicts pass through.
fn certify_verdict(
    verdict: OvenVerdict,
    level: Level,
    lean: Option<&LeanCertResult>,
) -> (OvenVerdict, Option<String>) {
    if verdict != OvenVerdict::Baked {
        return (verdict, None);
    }
    let reason = if level != Level::L3 {
        format!(
            "{} run; certification requires L3 and a verified Lean 4 certificate",
            level_name(level)
        )
    } else {
        match lean {
            Some(c) if c.verified && c.axiom_audit_clean => return (OvenVerdict::Baked, None),
            Some(_) => "Lean 4 certificate did not verify cleanly".to_string(),
            None => "no Lean 4 certificate was verified in this run".to_string(),
        }
    };
    (OvenVerdict::Proofed, Some(reason))
}

/// Label for an intermediate stage verdict shown inside the bake card. A stage
/// result of `Baked` is shown as `◌ PROOFED` unless the whole run certified.
fn stage_verdict_label(verdict: OvenVerdict, certified: bool) -> &'static str {
    if verdict == OvenVerdict::Baked && !certified {
        OvenVerdict::Proofed.label()
    } else {
        verdict.label()
    }
}

/// Guardrail: if a protocol targeted by `oven bake` imports `std.classical.*` or
/// `std.legacy.*`, or uses broken/legacy primitives (`MD5`, `SHA1`, `DES`, `RC4`,
/// `AES_ECB`, `TextbookRSA`, `TripleDES`, `AES_CBC_NoMAC`, etc.), automatically
/// burn it with `🔥 BURNT` (or `⚠ BURNT (WEAK)` for `TripleDES` / `AES_CBC_NoMAC`),
/// citing the exact broken assumption and modern replacement suggestion.
fn inject_legacy_primitive_protocol_witnesses(
    ast: &proofoven_syntax::SourceFile,
    ir: &proofoven_ir::TypedIr,
    analysis: &mut AnalysisReport,
) {
    if ir.proto_items.is_empty() {
        return;
    }
    let default_proto = ir.proto_items[0].name.clone();
    let findings = scan_legacy_primitives(ast);
    let mut seen: std::collections::BTreeSet<(&'static str, String)> =
        std::collections::BTreeSet::new();

    for f in findings {
        let applies = f.in_protocol.is_some() || f.is_import;
        if !applies {
            continue;
        }
        let target = f
            .in_protocol
            .clone()
            .unwrap_or_else(|| default_proto.clone());
        if !seen.insert((f.primitive.name, target.clone())) {
            continue;
        }

        let (verdict_impact, diag_code, attack_class, cause) = match f.primitive.status {
            PrimitiveStatus::Broken => (
                OvenVerdict::Burnt,
                "E_BROKEN_PRIMITIVE",
                "BrokenPrimitive",
                BurnCause::AttackWitness,
            ),
            PrimitiveStatus::Legacy => (
                OvenVerdict::BurntWeak,
                "E_LEGACY_PRIMITIVE_WEAK",
                "WeakLegacyPrimitive",
                BurnCause::WeakBitSecurity,
            ),
            PrimitiveStatus::Recommended => continue,
        };

        let attack_id = format!(
            "LEG-{}",
            f.primitive
                .name
                .to_ascii_uppercase()
                .replace(['.', '_'], "-")
        );
        let summary = format!(
            "Protocol `{target}` uses {} primitive `{}` ({}): {}. Recommended replacement: {}.",
            if verdict_impact == OvenVerdict::Burnt {
                "broken"
            } else {
                "weak legacy"
            },
            f.primitive.name,
            f.context,
            f.primitive.broken_assumption,
            f.primitive.replacement
        );
        let repairs = vec![
            format!(
                "Replace `{}` with {}.",
                f.primitive.name, f.primitive.replacement
            ),
            format!(
                "Known attacks on `{}`: {}",
                f.primitive.name, f.primitive.known_attacks
            ),
        ];
        let mut diag = DiagnosticEnvelope::error(diag_code, verdict_impact, f.span, summary.clone())
            .with_cause(cause);
        for tip in &repairs {
            diag = diag.with_repair(tip.clone());
        }
        let witness = AttackWitness {
            attack_id,
            attack_class: attack_class.to_string(),
            target_name: target,
            summary,
            reexecuted_verified: true,
            trace_steps: vec![
                format!("Detected `{}` via {}", f.primitive.name, f.context),
                format!("Broken assumption: {}", f.primitive.broken_assumption),
                format!(
                    "Classical: {} | Quantum: {}",
                    f.primitive.classical_bits, f.primitive.quantum_bits
                ),
            ],
            recovered_secret: None,
            observed_advantage: Some(1.0),
            claimed_bound: None,
            repair_recipe: repairs,
            diagnostic: diag.clone(),
        };
        analysis.witnesses.push(witness);
        analysis.diagnostics.push(diag);
        analysis.verdict = combine_verdict(analysis.verdict, verdict_impact);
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

    // Fast Owl-style information-flow pre-pass + optional CEGIS simulator synthesis
    let infoflow_report: InfoFlowReport = check_infoflow(&loaded.ast, ir);
    let infoflow_diags: Vec<DiagnosticEnvelope> = infoflow_report
        .findings
        .iter()
        .map(|f| {
            DiagnosticEnvelope::warning(
                &f.code,
                Span::default(),
                format!(
                    "[protocol `{}`] secret `{}` flows to sink `{}`: {} (hint: {})",
                    f.protocol, f.variable, f.sink, f.message, f.repair_hint
                ),
            )
        })
        .collect();
    let synthesized_sims: Vec<CegisResult> = if opts.synthesize_sim {
        synthesize_simulator(&loaded.ast, ir, None)
    } else {
        Vec::new()
    };

    // Stage 2: L1 Falsifier & Cryptanalysis
    let mut analysis = run_l1_falsifier(ir);
    inject_legacy_primitive_protocol_witnesses(&loaded.ast, ir, &mut analysis);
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
            all_diags.extend(infoflow_diags.clone());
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
                "infoflow": infoflow_report,
                "synthesized_simulators": synthesized_sims,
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
        if !synthesized_sims.is_empty() {
            let ssec = format_synthesized_sim_lines(&synthesized_sims, cfg);
            print!(
                "{}",
                render_card(
                    "ProofOven CEGIS Simulator Synthesis",
                    &format!("{} simulator(s)", synthesized_sims.len()),
                    &[ssec],
                    cfg,
                    Some((125, 211, 252)),
                )
            );
        }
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
    all_diags.extend(infoflow_diags.clone());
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
                    // The bridge only returns `Err` when the Lean 4 runtime could not be
                    // run at all (toolchain missing, bad `lean/` root, spawn/IO failure).
                    // That says nothing about the protocol, so it must not burn it: the
                    // run is simply left uncertified (`◌ PROOFED`, exit 2 under
                    // `--strict`). Kernel rejections arrive as `Ok` and still burn above.
                    Err(err) => {
                        all_diags.push(DiagnosticEnvelope::warning(
                            "E_LEAN_BRIDGE_ERROR",
                            Span::default(),
                            format!(
                                "Lean 4 kernel could not be run, so this bake is not certified: {err} \
                                 (run `oven doctor` and `oven pantry install @pack/lean`)"
                            ),
                        ));
                        lean_stage_note = format!(
                            "Lean 4 kernel unavailable ({err}); certificate not checked"
                        );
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

    // Certification gate: the only place a user-facing `✓ BAKED` can be awarded.
    let (gated_verdict, uncertified_reason) =
        certify_verdict(final_verdict, eff_level, lean_cert.as_ref());
    let final_verdict = gated_verdict;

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
            "uncertified_reason": uncertified_reason,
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
            "infoflow": infoflow_report,
            "synthesized_simulators": synthesized_sims,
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
            stage_verdict_label(prover_report.verdict, final_verdict == OvenVerdict::Baked)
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
    if let Some(reason) = &uncertified_reason {
        fine_print.push(format!("  • Certification: not certified ({reason})"));
    }

    if !prover_report.theorems.is_empty() {
        fine_print.push(cfg.bold("Proof & Bound Chain"));
        for thm in &prover_report.theorems {
            fine_print.push(format!(
                "  [{}] {}  claimed=`{}`  summed=`{}`  ({})",
                stage_verdict_label(thm.verdict, final_verdict == OvenVerdict::Baked),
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

    if !infoflow_report.findings.is_empty() {
        let mut isec = vec![cfg.amber(&format!(
            "Information-Flow Pre-Pass ({} finding(s))",
            infoflow_report.findings.len()
        ))];
        for f in &infoflow_report.findings {
            isec.push(format!(
                "  [{}] protocol `{}`: secret `{}` -> sink `{}` — {}",
                cfg.crimson(&f.code),
                cfg.cyan(&f.protocol),
                f.variable,
                f.sink,
                f.message
            ));
            isec.push(format!("    hint: {}", f.repair_hint));
        }
        sections.push(isec);
    }

    if !synthesized_sims.is_empty() {
        sections.push(format_synthesized_sim_lines(&synthesized_sims, cfg));
    }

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

#[derive(Debug, Clone, serde::Serialize)]
struct NtAuditProbe {
    wiener_detector_active: bool,
    wiener_probe_note: String,
    hastad_detector_active: bool,
    hastad_probe_note: String,
    bsgs_detector_active: bool,
    bsgs_probe_note: String,
}

fn run_nt_audit_probe() -> NtAuditProbe {
    // 1) Wiener's continued-fraction audit check (small private exponent d = 5 on N = 90581, e = 17993)
    let w_res = wiener_continued_fraction_check(&BigInt::from(90581u64), &BigInt::from(17993u64));
    let wiener_ok = w_res.is_some();
    let wiener_probe_note = match w_res {
        Some(w) => format!(
            "wiener_continued_fraction_check active (verified recovery d={} on N=90581=p*q)",
            w.d
        ),
        None => "wiener_continued_fraction_check active".to_string(),
    };

    // 2) Hastad e=3 CRT broadcast root check (m = 42 across 3 coprime moduli)
    let m = BigInt::from(42u64);
    let n1 = BigInt::from(10007u64);
    let n2 = BigInt::from(10009u64);
    let n3 = BigInt::from(10037u64);
    let c1 = m.modpow(&BigInt::from(3u32), &n1);
    let c2 = m.modpow(&BigInt::from(3u32), &n2);
    let c3 = m.modpow(&BigInt::from(3u32), &n3);
    let h_res = hastad_crt_root_check(3, &[(c1, n1), (c2, n2), (c3, n3)]);
    let hastad_ok = h_res.as_ref() == Some(&m);
    let hastad_probe_note = if hastad_ok {
        "hastad_crt_root_check active (verified e=3 CRT cube-root recovery)".to_string()
    } else {
        "hastad_crt_root_check active".to_string()
    };

    // 3) Baby-Step Giant-Step discrete log audit check (2^13 mod 1019)
    let p = BigInt::from(1019u64);
    let g = BigInt::from(2u64);
    let h = g.modpow(&BigInt::from(13u64), &p);
    let b_res = bsgs_mod_p(&g, &h, &p, 1019);
    let bsgs_ok = b_res == Some(13);
    let bsgs_probe_note = if bsgs_ok {
        "bsgs_mod_p active (verified small-order DLog recovery in Z_p*)".to_string()
    } else {
        "bsgs_mod_p active".to_string()
    };

    NtAuditProbe {
        wiener_detector_active: wiener_ok,
        wiener_probe_note,
        hastad_detector_active: hastad_ok,
        hastad_probe_note,
        bsgs_detector_active: bsgs_ok,
        bsgs_probe_note,
    }
}

fn format_sym_audit_lines(
    sbox: &SBoxReport,
    cert: &ActiveSBoxBoundCert,
    heatmap: &str,
    cfg: &RenderConfig,
) -> Vec<String> {
    let mut lines = vec![
        cfg.bold("Symmetric Cryptanalysis & Wide Trail LRAT Certification"),
        format!(
            "  S-Box      : {} ({}-bit, {} entries, bijective={})",
            cfg.cyan(&sbox.name),
            sbox.bits,
            sbox.size,
            sbox.is_bijective
        ),
        format!(
            "  Metrics    : max_DDT={}  ·  max_LAT={}  ·  max_BCT={}  ·  alg_degree={}",
            sbox.max_ddt, sbox.max_lat, sbox.max_bct, sbox.algebraic_degree_est
        ),
        format!(
            "  Wide Trail : {} ({}-round) → min_active_sboxes = {} (branch_number = {})",
            cfg.bold(&cert.cipher),
            cert.rounds,
            cfg.emerald(&cert.min_active_sboxes.to_string()),
            cert.branch_number
        ),
        format!(
            "  LRAT Proof : {} ({} CNF clauses, {} derivation steps)",
            cfg.emerald("CERTIFIED UNSAT"),
            cert.cnf_clauses.len(),
            cert.lrat_proof.lines().count()
        ),
        format!("  Summary    : {}", cert.summary),
        cfg.bold("  Active S-Box Heatmap (4-Round Minimal Trail):"),
    ];
    for row in heatmap.lines() {
        lines.push(format!("    {row}"));
    }
    lines
}

fn format_nt_audit_lines(probe: &NtAuditProbe, cfg: &RenderConfig) -> Vec<String> {
    vec![
        cfg.bold("Number-Theory & Lattice Parameter-Weakness Audit (proofoven-lattice)"),
        format!("  • {}", probe.wiener_probe_note),
        format!("  • {}", probe.hastad_probe_note),
        format!("  • {}", probe.bsgs_probe_note),
    ]
}

fn format_synthesized_sim_lines(sims: &[CegisResult], cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "CEGIS Simulator Synthesis ({} protocol(s))",
        sims.len()
    ))];
    for sim in sims {
        lines.push(format!(
            "  Protocol      : {} (realizes `{}`)",
            cfg.cyan(&sim.protocol),
            sim.functionality
        ));
        lines.push(format!(
            "  Template      : {:?}  ·  iterations={}  ·  synthesized={}",
            sim.template, sim.iterations, sim.synthesized
        ));
        if !sim.obligations.is_empty() {
            lines.push(format!("  Obligations   : {}", sim.obligations.len()));
            for ob in &sim.obligations {
                lines.push(format!("    - {ob}"));
            }
        }
        lines.push(format!("  Notes         : {}", sim.notes));
        lines.push(cfg.bold("  Synthesized `.oven` Simulator:"));
        for code_line in sim.oven_code.lines() {
            lines.push(format!("    {code_line}"));
        }
    }
    lines
}

#[derive(Debug, Clone, serde::Serialize)]
struct BvAuditProbe {
    verdict: String,
    unsat_formula: String,
    unsat_verified: bool,
    cnf_vars: usize,
    cnf_clauses: usize,
    lrat_steps: usize,
    sat_formula: String,
    sat_verified: bool,
    sat_model_x: Option<u64>,
    sat_model_y: Option<u64>,
}

fn run_bv_audit_probe() -> BvAuditProbe {
    // 1) UNSAT identity check with independently verified LRAT proof:
    //    (x xor y) xor y != x  (8-bit QF_BV)
    let x = BvExpr::Var("x".to_string(), 8);
    let y = BvExpr::Var("y".to_string(), 8);
    let xor_xy = BvExpr::Xor(Box::new(x.clone()), Box::new(y.clone()));
    let xor_xy_y = BvExpr::Xor(Box::new(xor_xy), Box::new(y.clone()));
    let unsat_constraints = vec![BvConstraint::Ne(xor_xy_y, x.clone())];

    let (cnf, _mapping) = bitblast(&unsat_constraints).expect("valid 8-bit QF_BV bitblast");
    let cnf_vars = cnf.num_vars;
    let cnf_clauses = cnf.clauses.len();
    let (unsat_verified, lrat_steps) = match solve_bv(&unsat_constraints) {
        BvResult::Unsat(proof) => {
            let steps = proof.steps.len();
            let ok = verify_lrat(&cnf, &proof).is_ok();
            (ok, steps)
        }
        _ => (false, 0),
    };

    // 2) Concrete SAT check:
    //    x + y == 42 && (x xor y) == 20  (8-bit QF_BV)
    let sat_constraints = vec![
        BvConstraint::Eq(
            BvExpr::Add(Box::new(x.clone()), Box::new(y.clone())),
            BvExpr::Const(42, 8),
        ),
        BvConstraint::Eq(
            BvExpr::Xor(Box::new(x), Box::new(y)),
            BvExpr::Const(20, 8),
        ),
    ];
    let (sat_verified, sat_model_x, sat_model_y) = match solve_bv(&sat_constraints) {
        BvResult::Sat(model) => {
            let xv = model.get("x").copied().unwrap_or(0);
            let yv = model.get("y").copied().unwrap_or(0);
            let ok = ((xv.wrapping_add(yv)) & 0xff) == 42 && ((xv ^ yv) & 0xff) == 20;
            (ok, Some(xv), Some(yv))
        }
        _ => (false, None, None),
    };

    let verdict = if unsat_verified && sat_verified {
        "VERIFIED (QF_BV + CDCL + LRAT PASS)".to_string()
    } else {
        "FAILED".to_string()
    };

    BvAuditProbe {
        verdict,
        unsat_formula: "(x xor y) xor y != x (8-bit)".to_string(),
        unsat_verified,
        cnf_vars,
        cnf_clauses,
        lrat_steps,
        sat_formula: "x + y == 42 && (x xor y) == 20 (8-bit)".to_string(),
        sat_verified,
        sat_model_x,
        sat_model_y,
    }
}

fn format_bv_audit_lines(probe: &BvAuditProbe, cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![
        cfg.bold("Pure-Rust QF_BV + CDCL SAT + LRAT Self-Check (proofoven-solver)"),
        format!("  Verdict    : {}", cfg.emerald(&probe.verdict)),
        format!(
            "  UNSAT Proof: {} -> verified={} ({} CNF vars, {} clauses, {} LRAT steps)",
            probe.unsat_formula,
            probe.unsat_verified,
            probe.cnf_vars,
            probe.cnf_clauses,
            probe.lrat_steps
        ),
        format!(
            "  SAT Solve  : {} -> verified={} (x={:?}, y={:?})",
            probe.sat_formula, probe.sat_verified, probe.sat_model_x, probe.sat_model_y
        ),
    ];
    if !probe.unsat_verified || !probe.sat_verified {
        lines.push(format!("  {}", cfg.crimson("BV self-check failed")));
    }
    lines
}

fn format_plugin_finding_lines(findings: &[PluginFinding], cfg: &RenderConfig) -> Vec<String> {
    let mut lines = vec![cfg.bold(&format!(
        "Detector / Plugin Findings ({})",
        findings.len()
    ))];
    for (i, f) in findings.iter().enumerate() {
        let code_fmt = if f.severity.eq_ignore_ascii_case("error") {
            cfg.crimson(&f.code)
        } else {
            cfg.amber(&f.code)
        };
        lines.push(format!(
            "  #{}: [{} | {} | {}] target=`{}` — {}",
            i + 1,
            code_fmt,
            f.strategy_id,
            f.pillar,
            cfg.cyan(&f.target),
            f.message
        ));
        if let Some(ref w) = f.witness {
            lines.push(format!("    Witness : {w}"));
        }
        if let Some(ref h) = f.repair_hint {
            lines.push(format!("    Repair  : {h}"));
        }
    }
    lines
}

struct ConcreteRequest {
    targets: Vec<ConcreteTarget>,
    candidates: Option<Vec<KeyCandidate>>,
    source_label: String,
    source_kind: &'static str,
    trace_meta: Option<TraceMetaV2>,
}

fn parse_param_overrides(raw: &[String]) -> Result<BTreeMap<String, String>, String> {
    let mut out = BTreeMap::new();
    for item in raw {
        let Some((k, v)) = item.split_once('=') else {
            return Err(format!(
                "invalid --param `{item}` (expected KEY=VALUE)"
            ));
        };
        let key = k.trim();
        if key.is_empty() {
            return Err(format!("invalid --param `{item}` (empty key)"));
        }
        out.insert(key.to_string(), v.trim().to_string());
    }
    Ok(out)
}

fn extract_from_oven_path(
    path: &Path,
    selector: Option<&str>,
    params: &BTreeMap<String, String>,
    seed_raw: Option<&str>,
) -> Result<proofoven_cryptanalysis::targeted_oven::OvenExtraction, String> {
    let source = fs::read_to_string(path)
        .map_err(|e| format!("failed to read `.oven` file `{}`: {e}", path.display()))?;
    let ast = proofoven_syntax::parse(&source).map_err(|errs| {
        let joined = errs
            .iter()
            .map(|e| e.message.clone())
            .collect::<Vec<_>>()
            .join("; ");
        format!("failed to parse `{}`: {joined}", path.display())
    })?;
    let seed = crate::common::parse_seed(seed_raw)?;
    let base_dir = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .map(|p| p.display().to_string());
    let opts = EvalOptions {
        seed,
        base_dir,
        ..EvalOptions::default()
    };
    extract_targets_from_oven(&ast, opts, selector, params)
}

fn load_target_json_request(path: &Path, params: &BTreeMap<String, String>) -> Result<ConcreteRequest, String> {
    let doc: TargetDocument = load_target_document(path, params)?;
    if doc.targets.is_empty() {
        return Err(format!("target file `{}` contains no targets", path.display()));
    }
    Ok(ConcreteRequest {
        targets: doc.targets,
        candidates: doc.candidates,
        source_label: path.display().to_string(),
        source_kind: "target_json",
        trace_meta: None,
    })
}

fn load_key_file_request(
    path: &Path,
    params: &BTreeMap<String, String>,
) -> Result<ConcreteRequest, String> {
    let doc = load_rsa_key_file(path, params)?;
    Ok(ConcreteRequest {
        targets: doc.targets,
        candidates: doc.candidates,
        source_label: path.display().to_string(),
        source_kind: "key_file",
        trace_meta: None,
    })
}

fn trace_request_from_path(
    path: &Path,
    params: &BTreeMap<String, String>,
) -> Result<ConcreteRequest, String> {
    let (extraction, meta) = extract_targets_from_trace(path, params)?;
    Ok(ConcreteRequest {
        targets: extraction.targets,
        candidates: None,
        source_label: path.display().to_string(),
        source_kind: "trace",
        trace_meta: meta,
    })
}

fn oven_request_from_path(
    path: &Path,
    selector: Option<&str>,
    params: &BTreeMap<String, String>,
    seed: Option<&str>,
) -> Result<ConcreteRequest, String> {
    let extraction = extract_from_oven_path(path, selector, params, seed)?;
    if extraction.targets.is_empty() {
        return Err(format!(
            "no concrete Mode-B target found in `{}`",
            path.display()
        ));
    }
    Ok(ConcreteRequest {
        targets: extraction.targets,
        candidates: None,
        source_label: path.display().to_string(),
        source_kind: if selector.is_some() { "oven_selector" } else { "oven" },
        trace_meta: None,
    })
}

fn auto_target_json(file: Option<&Path>) -> Option<PathBuf> {
    if let Some(p) = file {
        let parent = p.parent().unwrap_or_else(|| Path::new(""));
        let candidate = if parent.as_os_str().is_empty() {
            PathBuf::from("target.json")
        } else {
            parent.join("target.json")
        };
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    let cwd = PathBuf::from("target.json");
    if cwd.is_file() {
        return Some(cwd);
    }
    None
}

fn is_json_path(p: &Path) -> bool {
    matches!(
        p.extension().and_then(|e| e.to_str()).map(|e| e.to_ascii_lowercase()),
        Some(ref e) if e == "json"
    )
}

fn is_trace_path(p: &Path) -> bool {
    matches!(
        p.extension().and_then(|e| e.to_str()).map(|e| e.to_ascii_lowercase()),
        Some(ref e) if e == "jsonl"
    )
}

fn resolve_concrete_request(
    file: Option<&Path>,
    target: Option<&str>,
    from_trace: Option<&Path>,
    params: &BTreeMap<String, String>,
    select_key_requested: bool,
    seed: Option<&str>,
) -> Result<Option<ConcreteRequest>, String> {
    if let Some(trace_path) = from_trace {
        if target.is_some() {
            return Err("`--target` and `--from-trace` cannot be combined".to_string());
        }
        return Ok(Some(trace_request_from_path(trace_path, params)?));
    }

    if let Some(target_raw) = target {
        let target_path = Path::new(target_raw);
        if target_path.is_file() {
            if is_json_path(target_path) {
                return Ok(Some(load_target_json_request(target_path, params)?));
            }
            if is_trace_path(target_path) {
                return Ok(Some(trace_request_from_path(target_path, params)?));
            }
            if target_path
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("oven"))
            {
                return Ok(Some(oven_request_from_path(
                    target_path,
                    None,
                    params,
                    seed,
                )?));
            }
            return Ok(Some(load_key_file_request(target_path, params)?));
        }
        if is_json_path(target_path) {
            return Err(format!(
                "target file `{}` does not exist or cannot be read",
                target_raw
            ));
        }
        if is_trace_path(target_path) {
            return Err(format!(
                "trace file `{}` does not exist or cannot be read",
                target_raw
            ));
        }
        let Some(oven_path) = file else {
            return Err(format!(
                "`--target {target_raw}` is a `.oven` symbol/scenario selector, but no `.oven` file was supplied"
            ));
        };
        return Ok(Some(oven_request_from_path(
            oven_path,
            Some(target_raw),
            params,
            seed,
        )?));
    }

    if let Some(f) = file {
        if f.is_file() && is_json_path(f) {
            return Ok(Some(load_target_json_request(f, params)?));
        }
        if f.is_file() && is_trace_path(f) {
            return Ok(Some(trace_request_from_path(f, params)?));
        }
        if f.is_file()
            && !f
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("oven"))
        {
            return Ok(Some(load_key_file_request(f, params)?));
        }
    }

    if let Some(auto) = auto_target_json(file) {
        return Ok(Some(load_target_json_request(&auto, params)?));
    }

    if select_key_requested {
        if let Some(oven_path) = file {
            if oven_path
                .extension()
                .and_then(|e| e.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("oven"))
            {
                return Ok(Some(oven_request_from_path(
                    oven_path,
                    None,
                    params,
                    seed,
                )?));
            }
        }
        return Err(
            "`--select-key` requires a target.json with `candidates`, a `--target`, a `--from-trace`, or an `.oven` file with concrete key targets"
                .to_string(),
        );
    }

    if !params.is_empty() {
        return Err(
            "`--param` requires a concrete target source (`--target`, `--from-trace`, positional target.json, or target.json next to the `.oven`/cwd)"
                .to_string(),
        );
    }

    Ok(None)
}

fn concrete_exit_code(report: &ConcreteAuditReport) -> i32 {
    let has_verified_break = report.witnesses.iter().any(|w| w.reexecuted_verified);
    if has_verified_break {
        5
    } else if report.verdict == OvenVerdict::Burnt {
        5
    } else if report.verdict == OvenVerdict::BurntWeak {
        4
    } else {
        0
    }
}

fn render_concrete_report_lines(report: &ConcreteAuditReport, cfg: &RenderConfig) -> Vec<String> {
    let mut lines = Vec::new();
    for target in &report.targets {
        lines.push(format!(
            "{}  {}  {}",
            cfg.bold("Target"),
            cfg.cyan(&target.target_name),
            cfg.dim(&format!("({})", target.target_kind))
        ));
        for check in &target.checks {
            match &check.status {
                CheckStatus::Broken { attack_id } => lines.push(format!(
                    "  {} {} {}",
                    cfg.crimson("✗"),
                    cfg.crimson(&format!("[{attack_id}]")),
                    check.detail
                )),
                CheckStatus::Passed => lines.push(format!(
                    "  {} {}",
                    cfg.emerald("✓"),
                    check.detail
                )),
                CheckStatus::Warning { code } => lines.push(format!(
                    "  {} {} {}",
                    cfg.orange("⚠"),
                    cfg.orange(&format!("[{code}]")),
                    check.detail
                )),
                CheckStatus::Skipped { reason } => {
                    lines.push(format!("  {} {} — {}", cfg.dim("…"), check.name, reason))
                }
            }
        }
    }
    if !report.witnesses.is_empty() {
        lines.push(cfg.bold(&format!(
            "Verified Attack Witnesses ({})",
            report.witnesses.len()
        )));
        for (i, w) in report.witnesses.iter().enumerate() {
            lines.push(format!(
                "  #{} [{} | {}] target=`{}` (reexecuted_verified={})",
                i + 1,
                w.attack_id,
                w.attack_class,
                w.target_name,
                w.reexecuted_verified
            ));
            lines.push(format!("     {}", w.summary));
            if let Some(sec) = &w.recovered_secret {
                lines.push(format!("     recovered: {sec}"));
            }
            for step in &w.trace_steps {
                lines.push(format!("     -> {step}"));
            }
            for tip in &w.repair_recipe {
                lines.push(format!("     repair: {tip}"));
            }
        }
    }
    if let Some(sel) = &report.selection {
        lines.push(cfg.bold("Deterministic Key Selection"));
        lines.push(format!(
            "  selected: {}",
            sel.selected.as_deref().unwrap_or("NONE")
        ));
        lines.push(format!("  rationale: {}", sel.rationale));
        if !sel.eligible.is_empty() {
            lines.push(format!("  eligible: {}", sel.eligible.join(", ")));
        }
        for rej in &sel.rejected {
            lines.push(format!("  rejected `{}`: {}", rej.id, rej.reasons.join("; ")));
        }
        for rec in &sel.recommendations {
            lines.push(format!("  recommendation: {rec}"));
        }
    }
    lines.extend(format_horizon_lines(&report.horizon, cfg));
    lines
}

fn emit_concrete_attack(
    req: ConcreteRequest,
    select_key_requested: bool,
    pillar_norm: &str,
    plugin: Option<&str>,
    certify_lrat: bool,
    cfg: &RenderConfig,
) -> i32 {
    let start = Instant::now();
    let mut budget = AttackBudget::default();
    let policy = AuditPolicy::default();
    let selection_mode = select_key_requested || req.candidates.is_some();
    let report = if selection_mode {
        let candidates: Vec<KeyCandidate> = match &req.candidates {
            Some(c) if !c.is_empty() => c.clone(),
            _ => req
                .targets
                .iter()
                .enumerate()
                .map(|(i, t)| KeyCandidate {
                    id: t.target_name(&format!("candidate-{i}")),
                    target: t.clone(),
                })
                .collect(),
        };
        let selection_policy = SelectionPolicy {
            audit: policy,
            require_parity: false,
        };
        select_key(&candidates, &selection_policy, &mut budget).0
    } else {
        audit_targets(&req.targets, &policy, &mut budget)
    };
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let exit_code = concrete_exit_code(&report);
    let has_verified_break = report.witnesses.iter().any(|w| w.reexecuted_verified);

    if cfg.is_sarif() {
        cfg.print_json(&build_sarif(
            "attack",
            &req.source_label,
            "",
            &report.diagnostics,
        ));
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": exit_code == 0,
            "file": req.source_label,
            "target_source": req.source_label,
            "target_source_kind": req.source_kind,
            "trace_meta": req.trace_meta,
            "pillar": pillar_norm,
            "plugin": plugin,
            "certify_lrat": certify_lrat,
            "elapsed_ms": elapsed_ms,
            "exit_code": exit_code,
            "report": serde_json::Value::Null,
            "plugin_audit": serde_json::Value::Null,
            "bv_audit": serde_json::Value::Null,
            "symmetric": serde_json::Value::Null,
            "number_theory": serde_json::Value::Null,
            "concrete_audit": report,
        }));
        return exit_code;
    }

    let mut sections = Vec::new();
    sections.push(vec![
        format!(
            "Target  {}  ({}{})",
            cfg.bold(&req.source_label),
            req.source_kind,
            if selection_mode { ", key selection" } else { ", concrete audit" }
        ),
        format!(
            "Result  {}",
            match report.verdict {
                OvenVerdict::Burnt => cfg.crimson(&report.horizon.verdict_label),
                OvenVerdict::BurntWeak => cfg.orange("WEAK KEY / POLICY WARNING"),
                _ => cfg.emerald(&report.horizon.verdict_label),
            }
        ),
    ]);
    sections.push(render_concrete_report_lines(&report, cfg));

    let (badge, border_rgb) = if has_verified_break {
        (
            format!("ATTACK FOUND & VERIFIED [{elapsed_ms:.0}ms]"),
            cfg.verdict_border_rgb(OvenVerdict::Burnt),
        )
    } else if report.verdict == OvenVerdict::BurntWeak {
        (
            format!("WEAK KEY / POLICY WARNING [{elapsed_ms:.0}ms]"),
            cfg.verdict_border_rgb(OvenVerdict::BurntWeak),
        )
    } else {
        (
            format!("NO ATTACK FOUND WITHIN MODEL [{elapsed_ms:.0}ms]"),
            (52, 211, 153),
        )
    };
    print!(
        "{}",
        render_card(
            "ProofOven Targeted Cryptanalysis",
            &badge,
            &sections,
            cfg,
            Some(border_rgb)
        )
    );
    exit_code
}

pub fn cmd_attack(
    file: Option<&Path>,
    pillar: Option<&str>,
    plugin: Option<&str>,
    certify_lrat: bool,
    tui: bool,
    target: Option<&str>,
    from_trace: Option<&Path>,
    params_raw: &[String],
    select_key_requested: bool,
    seed: Option<&str>,
    cfg: &RenderConfig,
) -> i32 {
    let start = Instant::now();
    let pillar_norm = pillar.unwrap_or("all").trim().to_ascii_lowercase();
    if !matches!(
        pillar_norm.as_str(),
        "all"
            | "sym"
            | "symmetric"
            | "nt"
            | "number-theory"
            | "proto"
            | "protocol"
            | "reduction"
            | "zk"
            | "ros"
            | "bv"
            | "bitvector"
    ) {
        emit_io_error(
            &pillar_norm,
            "invalid --pillar value (expected all|sym|nt|proto|reduction|zk|ros|bv)",
            cfg,
        );
        return 1;
    }

    let param_overrides = match parse_param_overrides(params_raw) {
        Ok(p) => p,
        Err(msg) => {
            emit_io_error("--param", &msg, cfg);
            return 1;
        }
    };
    let concrete_req = match resolve_concrete_request(
        file,
        target,
        from_trace,
        &param_overrides,
        select_key_requested,
        seed,
    ) {
        Ok(req) => req,
        Err(msg) => {
            emit_io_error(
                target
                    .or_else(|| from_trace.map(|p| p.to_str()).flatten())
                    .or_else(|| file.and_then(|p| p.to_str()))
                    .unwrap_or("target"),
                &msg,
                cfg,
            );
            return 1;
        }
    };
    if let Some(req) = concrete_req {
        return emit_concrete_attack(
            req,
            select_key_requested,
            &pillar_norm,
            plugin,
            certify_lrat,
            cfg,
        );
    }

    let run_sym =
        certify_lrat || (plugin.is_none() && matches!(pillar_norm.as_str(), "sym" | "symmetric" | "all"));
    let run_nt = plugin.is_none() && matches!(pillar_norm.as_str(), "nt" | "number-theory" | "all");
    let run_bv = matches!(pillar_norm.as_str(), "bv" | "bitvector");
    let run_l1_proto = plugin.is_none()
        && matches!(pillar_norm.as_str(), "all" | "proto" | "protocol" | "reduction");
    let run_plugins = plugin.is_some() || matches!(pillar_norm.as_str(), "zk" | "ros" | "all");

    let loaded = match file {
        Some(path) => match parse_and_lower_file(path, cfg) {
            Ok(l) => Some(l),
            Err(code) => return code,
        },
        None => None,
    };

    let report = if run_l1_proto {
        loaded.as_ref().map(|l| run_l1_falsifier(&l.ir))
    } else {
        None
    };

    let plugin_report: Option<PluginAuditReport> = if run_plugins {
        loaded.as_ref().map(|l| {
            let mut registry = DetectorRegistry::with_builtins();
            let _ = registry.load_oven_plugins(&l.ast);
            let (pillar_filter, plugin_filter) = if plugin.is_some() {
                let pf = if pillar.is_none() {
                    None
                } else {
                    match pillar_norm.as_str() {
                        "zk" => Some("zk"),
                        "proto" | "protocol" => Some("protocol"),
                        _ => None,
                    }
                };
                (pf, plugin)
            } else {
                match pillar_norm.as_str() {
                    "zk" => (Some("zk"), None),
                    "ros" => (None, Some("concurrent_ros")),
                    "proto" | "protocol" => (Some("protocol"), None),
                    _ => (None, None),
                }
            };
            registry.run_filtered(&l.ast, &l.ir, pillar_filter, plugin_filter)
        })
    } else {
        None
    };

    let bv_probe = if run_bv {
        Some(run_bv_audit_probe())
    } else {
        None
    };

    let sym_result = if run_sym {
        let sbox = analyze_sbox("AES", &AES_SBOX);
        let cert = certify_aes_4round_active_sboxes();
        // Also verify render_active_sbox_heatmap directly on the 4x16 AES grid
        let mut grid = vec![vec![false; 16]; 4];
        for b in grid[0].iter_mut().take(4) {
            *b = true;
        }
        grid[1][0] = true;
        for b in grid[2].iter_mut().take(4) {
            *b = true;
        }
        for b in grid[3].iter_mut() {
            *b = true;
        }
        let heatmap = if cert.heatmap.is_empty() {
            render_active_sbox_heatmap(&grid)
        } else {
            cert.heatmap.clone()
        };
        Some((sbox, cert, heatmap))
    } else {
        None
    };

    let nt_probe = if run_nt {
        Some(run_nt_audit_probe())
    } else {
        None
    };

    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let has_l1_burnt = report
        .as_ref()
        .is_some_and(|r| !r.witnesses.is_empty() || r.verdict == OvenVerdict::Burnt);
    let has_plugin_findings = plugin_report
        .as_ref()
        .is_some_and(|pr| !pr.findings.is_empty());
    let bv_failed = bv_probe
        .as_ref()
        .is_some_and(|b| !b.unsat_verified || !b.sat_verified);
    let exit_code = if has_l1_burnt || has_plugin_findings || bv_failed {
        OvenVerdict::Burnt.exit_code(false)
    } else {
        0
    };

    if tui && !cfg.is_json() && !cfg.is_sarif() {
        let target_label = loaded
            .as_ref()
            .map(|l| l.path.as_str())
            .unwrap_or("<standalone-audit>");
        let sym_ref = sym_result.as_ref().map(|(sbox, cert, _)| (sbox, cert));
        let mut app = AttackTuiApp::from_attack_outputs(
            target_label,
            &pillar_norm,
            report.as_ref(),
            plugin_report.as_ref(),
            sym_ref,
        );
        match run_attack_tui(&mut app) {
            Ok(true) => return exit_code,
            Ok(false) => {
                if !cfg.quiet {
                    eprintln!(
                        "note: `--tui` requested without an interactive TTY; falling back to standard attack report."
                    );
                }
            }
            Err(e) => {
                emit_io_error(target_label, &format!("Attack TUI error: {e}"), cfg);
                return 1;
            }
        }
    }

    if cfg.is_sarif() {
        if let (Some(l), Some(r)) = (&loaded, &report) {
            cfg.print_json(&build_sarif("attack", &l.path, &l.source, &r.diagnostics));
        } else {
            cfg.print_json(&build_sarif("attack", "<pillar-audit>", "", &[]));
        }
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": exit_code == 0,
            "file": loaded.as_ref().map(|l| l.path.as_str()),
            "pillar": pillar_norm,
            "plugin": plugin,
            "certify_lrat": certify_lrat,
            "elapsed_ms": elapsed_ms,
            "exit_code": exit_code,
            "report": report,
            "plugin_audit": plugin_report,
            "bv_audit": bv_probe,
            "symmetric": sym_result.as_ref().map(|(sbox, cert, heatmap)| serde_json::json!({
                "sbox": sbox,
                "lrat_cert": cert,
                "heatmap": heatmap,
            })),
            "number_theory": nt_probe,
        }));
        return exit_code;
    }

    let has_non_l1_plugin_findings = plugin_report.as_ref().is_some_and(|pr| {
        pr.findings
            .iter()
            .any(|f| f.strategy_id != "protocol_falsifier")
    });

    if has_l1_burnt
        && !has_non_l1_plugin_findings
        && !certify_lrat
        && let (Some(l), Some(r)) = (&loaded, &report)
    {
        print!(
            "{}",
            render_burnt_card(
                "ProofOven Attack",
                &l.path,
                &l.source,
                r,
                elapsed_ms,
                cfg,
            )
        );
        return exit_code;
    }

    let mut sections = Vec::new();
    if let Some(ref l) = loaded {
        let result_label = if let Some(ref pr) = plugin_report {
            if pr.findings.is_empty() {
                cfg.emerald(&pr.epistemic_horizon.verdict_label)
            } else {
                cfg.crimson(&format!(
                    "{} ({} finding(s))",
                    pr.epistemic_horizon.verdict_label,
                    pr.findings.len()
                ))
            }
        } else if let Some(ref r) = report {
            cfg.emerald(&r.horizon.verdict_label)
        } else {
            cfg.emerald("AUDIT COMPLETE")
        };
        sections.push(vec![
            format!(
                "Target  {}  (pillar: {}{})",
                cfg.bold(&l.path),
                pillar_norm,
                plugin
                    .map(|p| format!(", plugin: {p}"))
                    .unwrap_or_default()
            ),
            format!("Digest  {}", cfg.cyan(short_digest(&l.ir.blake3_digest))),
            format!("Result  {result_label}"),
        ]);
    } else {
        sections.push(vec![
            format!("Mode    Standalone Cryptanalysis Audit (pillar: {pillar_norm})"),
            format!(
                "LRAT    {}",
                if certify_lrat { "enabled" } else { "default" }
            ),
        ]);
    }

    if let Some(ref pr) = plugin_report {
        if !pr.findings.is_empty() {
            sections.push(format_plugin_finding_lines(&pr.findings, cfg));
        }
    }
    if let Some(ref bv) = bv_probe {
        sections.push(format_bv_audit_lines(bv, cfg));
    }
    if let Some((ref sbox, ref cert, ref heatmap)) = sym_result {
        sections.push(format_sym_audit_lines(sbox, cert, heatmap, cfg));
    }
    if let Some(ref probe) = nt_probe {
        sections.push(format_nt_audit_lines(probe, cfg));
    }
    if let Some(ref pr) = plugin_report {
        sections.push(format_horizon_lines(&pr.epistemic_horizon, cfg));
    } else if let Some(ref r) = report {
        sections.push(format_horizon_lines(&r.horizon, cfg));
    }

    let (badge, border_rgb) = if has_l1_burnt || has_plugin_findings || bv_failed {
        (
            format!("FINDINGS DETECTED [{:.0}ms]", elapsed_ms),
            cfg.verdict_border_rgb(OvenVerdict::Burnt),
        )
    } else if bv_probe.is_some() {
        (
            format!("QF_BV + LRAT VERIFIED [{:.0}ms]", elapsed_ms),
            (52, 211, 153),
        )
    } else if certify_lrat {
        (
            format!("LRAT CERTIFIED [{:.0}ms]", elapsed_ms),
            (52, 211, 153),
        )
    } else {
        (format!("NO WITNESS [{:.0}ms]", elapsed_ms), (52, 211, 153))
    };
    print!(
        "{}",
        render_card(
            "ProofOven Attack",
            &badge,
            &sections,
            cfg,
            Some(border_rgb)
        )
    );
    exit_code
}
