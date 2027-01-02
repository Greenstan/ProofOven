use crate::common::{LoadedFile, level_name, metric_label, short_digest};
use crate::estimate::render_complexity_section;
use crate::render::{RenderConfig, render_card, render_diagnostics};
use proofoven_cryptanalysis::AnalysisReport;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_lean_bridge::V3AnyCert;
use proofoven_prover::{CegisResult, InfoFlowReport, ProverReport};
use proofoven_syntax::Level;
use super::certify_types::{
    Stage4CertOutcome,
    format_v3_concrete_bits,
    honest_v3_trusted_base,
    v3_cert_assumptions,
};
use super::options::{
    BakeOptions,
    format_horizon_lines,
    hop_status_label,
    sanitize_diags_for_display,
    stage_verdict_label,
    theorem_linkage_note,
};
use super::probes::format_synthesized_sim_lines;
use super::symbolic::{SymbolicEnginePassOutput, render_diagnostics_exit6_aware};
use super::symbolic_format::format_symbolic_engine_lines;

pub(super) struct BakeCardCtx<'a> {
    pub(super) loaded: &'a LoadedFile,
    pub(super) opts: &'a BakeOptions<'a>,
    pub(super) eff_level: Level,
    pub(super) final_verdict: OvenVerdict,
    pub(super) exit_code: i32,
    pub(super) elapsed_ms: f64,
    pub(super) open_admits: usize,
    pub(super) prover_report: &'a ProverReport,
    pub(super) stage4: &'a Stage4CertOutcome,
    pub(super) all_diags: &'a [DiagnosticEnvelope],
    pub(super) infoflow_report: &'a InfoFlowReport,
    pub(super) synthesized_sims: &'a [CegisResult],
    pub(super) analysis: &'a AnalysisReport,
    pub(super) claims: &'a proofoven_pipeline::ClaimSet,
    pub(super) l3_correct: &'a crate::scheme_correct::L3CorrectnessStore,
    pub(super) symbolic_pass: &'a Option<SymbolicEnginePassOutput>,
    pub(super) sym_exit6: Option<&'static str>,
    pub(super) auto_wiring: &'a Option<crate::resolve::AutoResolveWiring>,
    pub(super) suggested_primitives: &'a Option<Vec<crate::resolve::ResolvedStubJson>>,
    pub(super) property_seed_notice: &'a Option<String>,
    pub(super) complexities: &'a [proofoven_prover::ComplexityEstimate],
    pub(super) uncertified_reason: Option<&'a str>,
    pub(super) certification_backend: &'static str,
    pub(super) cfg: &'a RenderConfig,
}

pub(super) fn render_bake_card(ctx: BakeCardCtx<'_>) -> i32 {
    let BakeCardCtx {
        loaded,
        opts,
        eff_level,
        final_verdict,
        exit_code,
        elapsed_ms,
        open_admits,
        prover_report,
        stage4,
        all_diags,
        infoflow_report,
        synthesized_sims,
        analysis,
        claims,
        l3_correct,
        symbolic_pass,
        sym_exit6,
        auto_wiring,
        suggested_primitives,
        property_seed_notice,
        complexities,
        uncertified_reason,
        certification_backend,
        cfg,
    } = ctx;
    let ir = &loaded.ir;
    let v3_semantic_certified = stage4.v3_semantic_certified;
    let v3_outcomes = &stage4.v3_outcomes;
    let v3_lean_verified_indices = &stage4.v3_lean_verified_indices;
    let lean_stage_note = &stage4.lean_stage_note;
    let mut header = vec![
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
    for notion in &claims.checked_default_notions {
        header.push(format!("Claims   {notion}"));
    }

    let l1_inconclusive_targets = analysis
        .diagnostics
        .iter()
        .filter(|d| d.code == "W_ATTACK_INCONCLUSIVE")
        .count();
    let l1_suspected = analysis
        .witnesses
        .iter()
        .filter(|w| !w.reexecuted_verified)
        .count();
    let l1_verified = analysis
        .witnesses
        .iter()
        .filter(|w| w.reexecuted_verified)
        .count();
    let stage2_receipt = if l1_inconclusive_targets > 0 {
        format!(
            "  • Stage 2 (L1 Falsifier): UNKNOWN (INCONCLUSIVE) ({l1_inconclusive_targets} target(s) hit a budget/evaluator limit; not counted as no-attack)"
        )
    } else if l1_verified > 0 {
        format!("  • Stage 2 (L1 Falsifier): {l1_verified} verified attack witness(es) found")
    } else if l1_suspected > 0 {
        format!("  • Stage 2 (L1 Falsifier): 0 verified attack witnesses; {l1_suspected} suspected static finding(s) (non-burning)")
    } else {
        "  • Stage 2 (L1 Falsifier): 0 verified attack witnesses found".to_string()
    };
    let mut fine_print = vec![
        cfg.bold("5-Stage Pipeline Receipt"),
        "  • Stage 1 (Pre-Heat): Syntax, Typecheck & Model Adequacy Gate (1–5) passed".to_string(),
        stage2_receipt,
        format!(
            "  • Stage 3 (Game-Hop Prover): {} theorem(s)/lemma(s) → {}",
            prover_report.theorems.len(),
            stage_verdict_label(prover_report.verdict, final_verdict == OvenVerdict::Baked)
        ),
        if stage4.cert_schema_version == 3 {
            format!("  • Stage 4 (ProofCertificateV3 · CoreV3 Semantic Kernel): {lean_stage_note}")
        } else if opts.cert_v2 {
            format!("  • Stage 4 (ProofCertificateV2 · GameIr + pRHL Kernel): {lean_stage_note}")
        } else {
            format!("  • Stage 4 (Lean 4 Kernel): {lean_stage_note}")
        },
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
    if let Some(reason) = uncertified_reason {
        fine_print.push(format!("  • Certification: not certified ({reason})"));
    } else if final_verdict == OvenVerdict::Baked {
        fine_print.push(format!("  • Certification: {certification_backend}"));
    }

    if let Some(sp) = symbolic_pass.as_ref() {
        fine_print.extend(format_symbolic_engine_lines(sp, cfg));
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
            if let Some(note) = theorem_linkage_note(
                thm,
                &prover_report.diagnostics,
                prover_report.theorems.len(),
            ) {
                fine_print.push(format!("    Linkage: {note}"));
            }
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

    if v3_semantic_certified && matches!(final_verdict, OvenVerdict::Baked | OvenVerdict::Proofed) {
        let heading = if final_verdict == OvenVerdict::Baked {
            "Semantic Certificate Verdict (CoreV3 · Spec 15 §3.4)"
        } else {
            "Semantic Certificate Pre-Filter (CoreV3 · Rust mirror; Lean 4 not invoked)"
        };
        let mut v3_sec = vec![cfg.emerald(heading)];
        for item in v3_outcomes {
            if let Some(ref cert) = item.outcome.certificate {
                let est = prover_report
                    .theorems
                    .iter()
                    .find(|t| t.theorem_name == item.theorem_name)
                    .and_then(|t| t.complexity.as_ref());
                let concrete_bits = match cert {
                    V3AnyCert::Simulation(_) if est.is_none() => "∞ (IT)".to_string(),
                    _ => format_v3_concrete_bits(est, opts.quantum),
                };
                let assump_list = v3_cert_assumptions(cert);
                let assump_str = if assump_list.is_empty() {
                    "none (information-theoretic)".to_string()
                } else {
                    assump_list.join(", ")
                };
                if let Some(ref stmt) = item.outcome.proved_statement {
                    v3_sec.push(format!("  Proved        : {stmt}"));
                }
                let honest_tb = honest_v3_trusted_base(
                    &item.outcome.trusted_base,
                    v3_lean_verified_indices.contains(&item.theorem_index),
                );
                v3_sec.push(format!("  Trusted base  : {}", honest_tb.join("; ")));
                v3_sec.push(format!("  Assumptions   : {assump_str}"));
                v3_sec.push("  Gaps          : none".to_string());
                v3_sec.push(format!("  Concrete bits : {concrete_bits}"));
            }
        }
        sections.push(v3_sec);
    }

    if let Some(w) = auto_wiring.as_ref()
        && !w.banner_lines.is_empty()
    {
        let mut asec = vec![cfg.cyan("Auto-Resolved Stub Bindings (Pillar 6.6)")];
        for b in &w.banner_lines {
            asec.push(format!("  {b}"));
        }
        sections.push(asec);
    }

    if let Some(entries) = suggested_primitives.as_ref()
        && !entries.is_empty()
    {
        let mut ssec = vec![cfg.bold("Suggested Primitives (Pillar 6.6)")];
        for entry_lines in crate::resolve::format_resolve_sections(entries, cfg) {
            ssec.extend(entry_lines);
        }
        sections.push(ssec);
    }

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
        sections.push(format_synthesized_sim_lines(synthesized_sims, cfg));
    }

    if !l3_correct.is_empty() {
        let mut csec = vec![cfg.cyan("Phase 11 Step 7 — L3 Scheme Correctness (CoreV3Correct)")];
        csec.extend(l3_correct.plain_lines());
        sections.push(csec);
    }

    if !complexities.is_empty() {
        let mut csec = vec![cfg.bold("Stage 5 — Concrete Bit-Security & Tightness Probe")];
        for est in complexities {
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
        let display_errs = sanitize_diags_for_display(&errs, final_verdict);
        esec.extend(render_diagnostics_exit6_aware(&loaded.path, &loaded.source, &display_errs, cfg));
        sections.push(esec);
    }

    let warnings: Vec<_> = all_diags
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .cloned()
        .collect();
    if !warnings.is_empty() && !cfg.quiet {
        let mut wsec = vec![cfg.amber("Warnings")];
        let display_warnings = sanitize_diags_for_display(&warnings, final_verdict);
        wsec.extend(render_diagnostics(&loaded.path, &loaded.source, &display_warnings, cfg));
        sections.push(wsec);
    }

    if let Some(notice) = property_seed_notice.as_ref() {
        sections.push(vec![format!("Seed     {notice}")]);
    }
    sections.push(format_horizon_lines(&analysis.horizon, cfg));

    let sym_exit6_title = sym_exit6.map(|lbl| format!("ProofOven Bake — {lbl}"));
    let title = if let Some(ref t) = sym_exit6_title {
        t.as_str()
    } else {
        match final_verdict {
            OvenVerdict::BurntWeak => "ProofOven Bake — Weak Bit-Security",
            OvenVerdict::Burnt => "ProofOven Bake — Burnt Forensics",
            _ => "ProofOven Bake",
        }
    };
    let badge = if let Some(lbl) = sym_exit6 {
        format!("{lbl} [{:.0}ms]", elapsed_ms)
    } else {
        format!("{} [{:.0}ms]", cfg.verdict_badge(final_verdict), elapsed_ms)
    };

    print!(
        "{}",
        render_card(
            title,
            &badge,
            &sections,
            cfg,
            Some(cfg.verdict_border_rgb(final_verdict))
        )
    );
    exit_code
}
