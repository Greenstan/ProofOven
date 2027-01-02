use crate::common::{LoadedFile, level_name, short_digest};
use crate::render::{RenderConfig, render_card, render_diagnostics};
use crate::sarif::build_sarif;
use proofoven_cryptanalysis::{AnalysisReport, AttackWitness};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_pipeline::{
    combine_verdict,
    dedup_diagnostics,
    fold_error_verdict,
    format_unclaimed_witness_warning,
    has_untyped_scheme_param,
    is_strict_blocking_security_warning,
    reconcile_horizon_label,
    strip_witness_error_diags,
};
use proofoven_prover::InfoFlowReport;
use proofoven_syntax::{Level, Span};
use std::time::Instant;
use super::options::{BakeOptions, format_horizon_lines, sanitize_diags_for_display};
use super::symbolic::{
    SymbolicEnginePassOutput,
    render_diagnostics_exit6_aware,
    symbolic_exit6_label,
};
use super::symbolic_format::format_symbolic_engine_lines;

pub(super) struct BakeNoClaimsCtx<'a> {
    pub(super) loaded: &'a LoadedFile,
    pub(super) opts: &'a BakeOptions<'a>,
    pub(super) eff_level: Level,
    pub(super) stem: &'a str,
    pub(super) start: Instant,
    pub(super) infoflow_report: &'a InfoFlowReport,
    pub(super) infoflow_diags: &'a [DiagnosticEnvelope],
    pub(super) roundtrip_diags: &'a [DiagnosticEnvelope],
    pub(super) analysis: &'a mut AnalysisReport,
    pub(super) unclaimed_witnesses: &'a [AttackWitness],
    pub(super) claims: &'a proofoven_pipeline::ClaimSet,
    pub(super) l3_correct: &'a crate::scheme_correct::L3CorrectnessStore,
    pub(super) symbolic_pass: &'a Option<SymbolicEnginePassOutput>,
    pub(super) sym_explicit: bool,
    pub(super) auto_wiring: &'a Option<crate::resolve::AutoResolveWiring>,
    pub(super) suggested_primitives: &'a Option<Vec<crate::resolve::ResolvedStubJson>>,
    pub(super) property_seed_notice: &'a Option<String>,
    pub(super) has_attack_inconclusive: bool,
    pub(super) cfg: &'a RenderConfig,
}

pub(super) fn emit_bake_no_claims(ctx: BakeNoClaimsCtx<'_>) -> i32 {
    let BakeNoClaimsCtx {
        loaded,
        opts,
        eff_level,
        stem,
        start,
        infoflow_report,
        infoflow_diags,
        roundtrip_diags,
        analysis,
        unclaimed_witnesses,
        claims,
        l3_correct,
        symbolic_pass,
        sym_explicit,
        auto_wiring,
        suggested_primitives,
        property_seed_notice,
        has_attack_inconclusive,
        cfg,
    } = ctx;
    let ir = &loaded.ir;
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let mut all_diags = loaded.diagnostics.clone();
    all_diags.extend(infoflow_diags.iter().cloned());
    all_diags.extend(roundtrip_diags.iter().cloned());
    let mut stage2_diags = analysis.diagnostics.clone();
    // Match Case B (`gate_analysis_against_claims`): unclaimed witnesses are demoted to
    // `W_UNCLAIMED_ATTACK_FOUND` warnings, so remove their raw `Severity::Error` entries.
    strip_witness_error_diags(&mut stage2_diags, unclaimed_witnesses);
    all_diags.extend(stage2_diags);
    let has_infoflow_error = infoflow_diags
        .iter()
        .any(|d| d.severity == Severity::Error);
    let has_case_a_error = all_diags.iter().any(|d| d.severity == Severity::Error);
    let has_untestable_user_scheme = !crate::scheme_correct::is_embedded_self_hosted_stdlib(ir)
        && roundtrip_diags
            .iter()
            .any(|d| d.code == "W_SCHEME_ROUNDTRIP_UNTESTABLE")
        && has_untyped_scheme_param(&loaded.ast.items);
    if !has_attack_inconclusive
        && !has_infoflow_error
        && !has_case_a_error
        && !has_untestable_user_scheme
    {
        all_diags.push(
            DiagnosticEnvelope::warning(
                "W_BAKE_NO_CLAIMS",
                Span::default(),
                "No security claims found to bake (no theorem/lemma claim, protocol with security headers, or zk_tx contract).",
            )
            .with_repair(
                "Declare a `theorem` / `lemma` with a security claim (for example `claim: S is IND_CPA`), a `protocol` with security headers (`threat`, `realizes`, `assuming`, `requires`), or a `zk_tx` contract.",
            )
            .with_repair(format!(
                "Run `oven attack {}` to inspect full cryptanalysis witnesses.",
                loaded.path
            )),
        );
    }
    for w in unclaimed_witnesses {
        all_diags.push(format_unclaimed_witness_warning(w, &loaded.path));
    }
    let mut all_diags = dedup_diagnostics(all_diags);

    // S17-A-07, RT-W14-22, R5-VRD-04 & RT-H2: `W_ATTACK_INCONCLUSIVE`, untestable user schemes
    // with untyped parameters, and any `Severity::Error` (including `E_INFOFLOW_SECRET_LEAK`)
    // must NEVER exit 0 with `○ NO CLAIMS`. Under `--strict`, blocking security warnings
    // escalate to `Severity::Error` + `Underbaked`.
    let strict_warn_blocked = opts.strict
        && all_diags
            .iter()
            .any(is_strict_blocking_security_warning);
    if strict_warn_blocked {
        for d in &mut all_diags {
            if is_strict_blocking_security_warning(d) && d.severity != Severity::Error {
                d.severity = Severity::Error;
                d.verdict_impact = combine_verdict(d.verdict_impact, OvenVerdict::Underbaked);
            }
        }
    }
    let base_verdict = if has_attack_inconclusive
        || has_infoflow_error
        || has_untestable_user_scheme
        || strict_warn_blocked
    {
        OvenVerdict::Underbaked
    } else {
        OvenVerdict::NoClaims
    };
    let final_verdict = fold_error_verdict(base_verdict, &all_diags);
    let sym_exit_override = symbolic_pass.as_ref().and_then(|sp| {
        if sp.disagreement_or_replay_failed {
            Some(6)
        } else if sp.unavailable && sym_explicit {
            Some(3)
        } else if sp.model_illformed && sym_explicit {
            Some(1)
        } else {
            None
        }
    });
    let exit_code = sym_exit_override.unwrap_or_else(|| final_verdict.exit_code(opts.strict));
    let sym_exit6 = if exit_code == 6 {
        symbolic_pass.as_ref().map(symbolic_exit6_label)
    } else {
        None
    };
    reconcile_horizon_label(
        &mut analysis.horizon,
        final_verdict,
        has_attack_inconclusive,
        !unclaimed_witnesses.is_empty()
            || all_diags.iter().any(|d| d.severity == Severity::Error),
    );
    if let Some(lbl) = sym_exit6 {
        analysis.horizon.verdict_label = lbl.to_string();
    } else if exit_code == 3 && symbolic_pass.as_ref().is_some_and(|sp| sp.unavailable) {
        analysis.horizon.verdict_label = "ENGINE UNAVAILABLE".to_string();
    }

    let (nc_lean, nc_cert) = crate::scheme_correct::apply_correctness_artifacts(
        l3_correct,
        true,
        stem,
        opts.emit_cert,
        opts.export_lean,
        None,
        None,
    );

    if cfg.is_sarif() {
        cfg.print_json(&build_sarif("bake", &loaded.path, &loaded.source, &all_diags));
        return exit_code;
    }
    let error_diags: Vec<_> = all_diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .cloned()
        .collect();
    let has_case_a_errors = !error_diags.is_empty();
    if cfg.is_json() {
        let json_verdict = match sym_exit6 {
            Some(lbl) => serde_json::Value::String(lbl.to_string()),
            None => serde_json::to_value(final_verdict).unwrap_or(serde_json::Value::Null),
        };
        cfg.print_json(&serde_json::json!({
            "ok": exit_code == 0,
            "stage": if sym_exit6.is_some() {
                "symbolic_engines"
            } else if has_infoflow_error {
                "infoflow"
            } else if has_attack_inconclusive {
                "falsifier"
            } else {
                "no_claims"
            },
            "verdict": json_verdict,
            "reason_class": if has_attack_inconclusive { serde_json::Value::String("INCONCLUSIVE".to_string()) } else { serde_json::Value::Null },
            "certification_backend": "Uncertified",
            "uncertified_reason": if has_infoflow_error {
                "information-flow secret leak(s) detected"
            } else if has_attack_inconclusive {
                "UNKNOWN (INCONCLUSIVE): Stage 2 attack probe hit a budget/step limit"
            } else if has_case_a_errors {
                "blocking error diagnostic(s) detected"
            } else if has_untestable_user_scheme {
                "user-defined scheme has untyped parameters and cannot be auto-tested for round-trip correctness"
            } else if strict_warn_blocked {
                "high-severity security warning blocked under --strict"
            } else {
                "no security claims (no theorem/lemma claim, protocol with security headers, or zk_tx contract) found to bake"
            },
            "exit_code": exit_code,
            "strict": opts.strict,
            "file": loaded.path,
            "level": level_name(eff_level),
            "blake3_digest": ir.blake3_digest,
            "proof_pure_digest": ir.proof_pure_digest,
            "open_admits": 0,
            "elapsed_ms": elapsed_ms,
            "checked_default_notions": claims.checked_default_notions,
            "unclaimed_witnesses": unclaimed_witnesses,
            "scheme_correctness": l3_correct.to_json(),
            "exported_lean": nc_lean,
            "emitted_cert": nc_cert,
            "diagnostics": all_diags,
            "infoflow": infoflow_report,
            "symbolic_engines": symbolic_pass,
            "horizon": analysis.horizon,
            "auto_resolved": auto_wiring.as_ref().map(|w| &w.bindings),
            "suggested_primitives": suggested_primitives,
            "property_seed_notice": property_seed_notice,
        }));
        return exit_code;
    }

    let header = vec![
        format!(
            "Target   {}  ·  Level: {}",
            cfg.bold(&loaded.path),
            level_name(eff_level)
        ),
        format!(
            "Digest   IR {}  ·  Proof-Pure {}",
            cfg.cyan(short_digest(&ir.blake3_digest)),
            cfg.dim(short_digest(&ir.proof_pure_digest))
        ),
        if has_infoflow_error {
            "Status   Blocked by information-flow secret leak(s).".to_string()
        } else if has_attack_inconclusive {
            "Status   UNKNOWN (INCONCLUSIVE): attack stage hit a budget/evaluator limit; cannot exit clean.".to_string()
        } else if has_case_a_errors {
            format!(
                "Status   Blocked by {} error diagnostic(s).",
                error_diags.len()
            )
        } else if has_untestable_user_scheme {
            "Status   User-defined scheme has untyped parameters (W_SCHEME_ROUNDTRIP_UNTESTABLE).".to_string()
        } else if strict_warn_blocked {
            "Status   Blocked under --strict due to high-severity security warning(s).".to_string()
        } else {
            format!(
                "Status   No security claims found to bake ({} unclaimed cryptanalysis witness(es) noted as warnings).",
                unclaimed_witnesses.len()
            )
        },
        if has_infoflow_error {
            "Hint     Fix the information-flow secret leak(s) below, or declare a `theorem` proving simulator security (`CoreV3Sim`).".to_string()
        } else {
            format!(
                "Hint     Run `oven attack {}` for full cryptanalysis, or declare a `theorem` claim (for example `claim: S is IND_CPA`) or a protocol with security headers.",
                loaded.path
            )
        },
    ];
    let mut sections = vec![header];
    if let Some(w) = auto_wiring
        && !w.banner_lines.is_empty()
    {
        let mut asec = vec![cfg.cyan("Auto-Resolved Stub Bindings (Pillar 6.6)")];
        for b in &w.banner_lines {
            asec.push(format!("  {b}"));
        }
        sections.push(asec);
    }
    if let Some(entries) = suggested_primitives
        && !entries.is_empty()
    {
        let mut ssec = vec![cfg.bold("Suggested Primitives (Pillar 6.6)")];
        for entry_lines in crate::resolve::format_resolve_sections(entries, cfg) {
            ssec.extend(entry_lines);
        }
        sections.push(ssec);
    }
    if !error_diags.is_empty() {
        let mut esec = vec![cfg.crimson("Diagnostics")];
        let display_errors = sanitize_diags_for_display(&error_diags, final_verdict);
        esec.extend(render_diagnostics_exit6_aware(
            &loaded.path,
            &loaded.source,
            &display_errors,
            cfg,
        ));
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
    if let Some(notice) = property_seed_notice {
        sections.push(vec![format!("Seed     {notice}")]);
    }
    if let Some(sp) = symbolic_pass {
        sections.push(format_symbolic_engine_lines(sp, cfg));
    }
    sections.push(format_horizon_lines(&analysis.horizon, cfg));
    let sym_exit6_title = sym_exit6.map(|lbl| format!("ProofOven Bake — {lbl}"));
    let card_title = if let Some(ref t) = sym_exit6_title {
        t.as_str()
    } else if has_infoflow_error {
        "ProofOven Bake — Information-Flow Leak"
    } else if has_attack_inconclusive {
        "ProofOven Bake — UNKNOWN (INCONCLUSIVE)"
    } else if has_case_a_errors {
        match final_verdict {
            OvenVerdict::Burnt => "ProofOven Bake — Burnt",
            OvenVerdict::Raw => "ProofOven Bake — Static Error",
            _ => "ProofOven Bake — Underbaked",
        }
    } else if has_untestable_user_scheme {
        "ProofOven Bake — Untestable Scheme"
    } else if strict_warn_blocked {
        "ProofOven Bake — Strict Security Gate"
    } else {
        "ProofOven Bake — No Security Claims"
    };
    let card_badge = if let Some(lbl) = sym_exit6 {
        format!("{lbl} [{:.0}ms]", elapsed_ms)
    } else if has_attack_inconclusive {
        format!("UNKNOWN (INCONCLUSIVE) [{:.0}ms]", elapsed_ms)
    } else {
        format!("{} [{:.0}ms]", cfg.verdict_badge(final_verdict), elapsed_ms)
    };
    print!(
        "{}",
        render_card(
            card_title,
            &card_badge,
            &sections,
            cfg,
            Some(cfg.verdict_border_rgb(final_verdict)),
        )
    );
    return exit_code;
}
