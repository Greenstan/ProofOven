use crate::common::{emit_io_error, parse_level};
use crate::render::RenderConfig;
use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_engines::EngineSelection;
use proofoven_ir::{OvenVerdict, Severity};
use proofoven_ir::audit_types::{StageAudit, StageRunStatus};
use proofoven_pipeline::{
    PurePipelineConfig,
    combine_verdict,
    dedup_diagnostics,
    gate_analysis_against_claims,
    is_protocol_reduction_or_legacy_witness,
    run_pure_stage1b_infoflow,
    run_pure_stage2_core,
    run_pure_stage2_gate,
    validate_claim_notion_resolution,
};
use proofoven_prover::{CegisResult, InfoFlowReport, synthesize_simulator};
use proofoven_syntax::Level;
use std::path::Path;
use std::time::Instant;
use super::bake_budgets::{
    attack_options_for_seed,
    discover_bake_budgets,
    run_inline_tests_for_bake,
    run_l1_falsifier_with_budget,
};
use super::bake_checks::{run_scheme_roundtrip_checks_for_bake, run_user_plugins_for_bake};
use super::bake_emit_json::{BakeFinalCtx, emit_bake_final};
use super::bake_no_claims::{BakeNoClaimsCtx, emit_bake_no_claims};
use super::bake_stage1_emit::{emit_auto_resolve_block, emit_stage1_failure};
use super::bake_stage2_burnt::{BakeStage2BurntCtx, emit_bake_stage2_burnt};
use super::bake_stage34::run_bake_stage3_and_4;
use super::options::{BakeOptions, parse_and_lower_file_with_level};
use super::symbolic::parse_engine_selection;
use super::symbolic_run::run_symbolic_engines_for_file;
use super::symbolic_witness::symbolic_results_to_witnesses;

pub fn cmd_bake(file: &Path, opts: &BakeOptions<'_>, cfg: &RenderConfig) -> i32 {
    let start = Instant::now();
    if !crate::common::validate_target_bits("bake", opts.target_bits, cfg) {
        return 1;
    }
    let attack_opts = match attack_options_for_seed(opts.seed) {
        Ok(o) => o,
        Err(e) => {
            emit_io_error("bake", &e, cfg);
            return 1;
        }
    };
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

    // Stage 1: Pre-Heat (Parse + level-enforced lower_and_check + Adequacy Gate + Plugin Schema)
    let mut loaded = match parse_and_lower_file_with_level(file, requested_level, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };
    loaded
        .diagnostics
        .extend(DetectorRegistry::validate_oven_plugins(&loaded.ast));
    loaded
        .diagnostics
        .extend(validate_claim_notion_resolution(&loaded.ast, &loaded.ir));
    loaded.diagnostics = dedup_diagnostics(loaded.diagnostics);
    let eff_level = loaded.ir.level;
    let stem = file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");

    // Pillar 6.6: `--auto-resolve` (with L3 strict pinning gate) & `--suggest-primitives`
    let auto_wiring = if opts.auto_resolve {
        let wiring = crate::resolve::run_auto_resolve(
            &loaded.ast,
            eff_level,
            opts.strict,
            opts.quantum,
            false,
            &[],
        );
        if !wiring.diagnostics.is_empty() {
            let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
            return emit_auto_resolve_block(
                &loaded,
                eff_level,
                opts.strict,
                &wiring,
                elapsed_ms,
                cfg,
            );
        }
        if !cfg.is_json() && !cfg.is_sarif() && !cfg.quiet {
            for line in &wiring.banner_lines {
                eprintln!("{line}");
            }
        }
        Some(wiring)
    } else {
        None
    };

    let suggested_primitives = if opts.suggest_primitives {
        let res = crate::resolve::resolve_ast_full(
            &loaded.ast,
            false,
            opts.quantum,
            false,
            false,
            false,
        );
        Some(res.json.entries)
    } else {
        None
    };

    if opts.strict && matches!(eff_level, Level::L2 | Level::L3) {
        for d in &mut loaded.diagnostics {
            if d.code == "W_ADEQ_MISSING_PARTIES" {
                d.severity = Severity::Error;
                d.verdict_impact = OvenVerdict::Underbaked;
            }
        }
    }

    let allowed_key_reuse = loaded
        .diagnostics
        .iter()
        .any(|d| d.code == "W_TYPE_KEY_REUSE_ALLOWED");
    // R3-INV-01: Fold ALL Stage 1 `Severity::Error` diagnostics (including `Burnt` such as
    // `E_TYPE_NONCE_REUSE` and `BurntWeak`) via the worst-wins lattice so Stage 1 errors can
    // NEVER leak into `◌ PROOFED` / `✓ BAKED` (`rc=0`).
    let mut worst_loaded: Option<OvenVerdict> = None;
    for d in &loaded.diagnostics {
        if d.severity == Severity::Error {
            let impact = match d.verdict_impact {
                OvenVerdict::Baked
                | OvenVerdict::Proofed
                | OvenVerdict::NoClaims
                | OvenVerdict::ParBaked => OvenVerdict::Raw,
                other => other,
            };
            worst_loaded = Some(worst_loaded.map_or(impact, |cur| combine_verdict(cur, impact)));
        }
    }
    if worst_loaded.is_none() && allowed_key_reuse {
        worst_loaded = Some(OvenVerdict::Underbaked);
    }
    if let Some(worst) = worst_loaded
        && matches!(
            worst,
            OvenVerdict::Raw
                | OvenVerdict::Burnt
                | OvenVerdict::BurntWeak
                | OvenVerdict::Underbaked
        )
    {
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        return emit_stage1_failure(&loaded, eff_level, opts.strict, worst, elapsed_ms, cfg);
    }

    let ir = &loaded.ir;
    // Shared pure pipeline configuration & audit trail (D-4 MEDIUM #8).
    let pure_cfg = PurePipelineConfig {
        level_override: requested_level,
        strict: opts.strict,
        run_adequacy: true,
        run_zk_checks: true,
        run_infoflow: true,
        run_falsifier: true,
        run_prover: true,
        strict_l3_auto: true,
        prover_config_override: None,
        attack_opts,
    };
    let mut stage_audits: Vec<StageAudit> = vec![StageAudit {
        stage: "stage1_parse_lower_check".to_string(),
        status: StageRunStatus::Ran,
        digest: Some(ir.blake3_digest.clone()),
        elapsed_ms: None,
    }];

    // Stage 1b: Fast Owl-style information-flow pre-pass + optional CEGIS simulator synthesis.
    let (infoflow_report_opt, infoflow_diags) =
        run_pure_stage1b_infoflow(&loaded.ast, ir, &pure_cfg, &mut stage_audits);
    let infoflow_report: InfoFlowReport =
        infoflow_report_opt.expect("pure_cfg.run_infoflow is true");
    let synthesized_sims: Vec<CegisResult> = if opts.synthesize_sim {
        synthesize_simulator(&loaded.ast, ir, None)
    } else {
        Vec::new()
    };

    // AUD-ROB-1: Resolve manifest budgets (`falsify_budget_secs`, `max_steps`, `exec.property_trials`) for `oven bake`.
    let (falsify_budget_secs, manifest_max_steps, manifest_property_trials) =
        discover_bake_budgets(file);
    let eff_property_trials = opts.property_trials.or(manifest_property_trials);
    let auto_using: &[String] = auto_wiring
        .as_ref()
        .map_or(&[], |w| w.using_args.as_slice());

    // Stage 2: Budgeted L1 Falsifier routed through `run_pure_stage2_core` (legacy witnesses + AC4/ZK checks).
    let budgeted_analysis = run_l1_falsifier_with_budget(ir, attack_opts, falsify_budget_secs);
    let mut analysis = run_pure_stage2_core(
        &loaded.ast,
        ir,
        Some(budgeted_analysis),
        &pure_cfg,
        &mut stage_audits,
    );
    // Wave W5: Reference Symbolic Protocol Engines (`tamarin 1.12.0` + `proverif 2.05` + native replay).
    let (sym_sel, sym_explicit, sym_label) = match parse_engine_selection(opts.engine) {
        Ok(v) => v,
        Err(e) => {
            emit_io_error("bake", &e, cfg);
            return 1;
        }
    };
    let symbolic_pass = run_symbolic_engines_for_file(
        &loaded.ast,
        ir,
        sym_sel,
        sym_explicit,
        opts.shadow,
        &sym_label,
        true,
    );
    if let Some(ref sp) = symbolic_pass {
        let (sw, sd) = symbolic_results_to_witnesses(sp, Some(ir), sym_explicit);
        if !sw.is_empty() {
            analysis.verdict = combine_verdict(analysis.verdict, OvenVerdict::Burnt);
            analysis.witnesses.extend(sw);
        }
        for d in &sd {
            if d.severity == Severity::Error {
                analysis.verdict = combine_verdict(analysis.verdict, d.verdict_impact);
            }
        }
        analysis.diagnostics.extend(sd);
    }
    // R3-BRG-09: Execute declared user `detector` / `attack_model` plugins during `bake`.
    run_user_plugins_for_bake(&loaded.ast, ir, attack_opts, &mut analysis);

    // R5-VRD-03: Execute declared inline `test` / `property` blocks during `oven bake`.
    let inline_test_diags = run_inline_tests_for_bake(
        &loaded.ast,
        file,
        manifest_max_steps,
        opts.seed,
        eff_property_trials,
        auto_using,
    );
    let has_inline_test_failure = inline_test_diags
        .iter()
        .any(|d| d.severity == Severity::Error);
    if !inline_test_diags.is_empty() {
        for d in &inline_test_diags {
            if d.severity == Severity::Error {
                analysis.verdict = combine_verdict(analysis.verdict, d.verdict_impact);
            }
        }
        analysis.diagnostics.extend(inline_test_diags);
    }

    // Spec 13 Step 3 / Wave 4 Stage B: L1+ Scheme Auto-Correctness Falsifier Integration.
    let (roundtrip_diags, roundtrip_witnesses, property_seed_notice) =
        run_scheme_roundtrip_checks_for_bake(
            &loaded.ast,
            ir,
            file,
            &loaded.path,
            manifest_max_steps,
            opts.seed,
            eff_property_trials,
            auto_using,
        );

    // Phase 11 Step 7 (Wave 7): L3 scheme correctness gate (`E_L3_ADMIT_FORBIDDEN`).
    let l3_correct = crate::scheme_correct::l3_bake_gate(
        ir,
        eff_level,
        opts.no_lean,
        opts.certify_lean,
        opts.certify_both,
        opts.strict,
        &mut analysis.diagnostics,
        &mut analysis.verdict,
    );

    // Stage 2 claim gate via `proofoven_pipeline::run_pure_stage2_gate` (AFTER symbolic engines,
    // plugins, inline tests, roundtrips, and L3 correctness gate).
    let pre_gate_verdict = analysis.verdict;
    let (claims, mut unclaimed_witnesses) =
        run_pure_stage2_gate(&loaded.ast, ir, &loaded.path, &mut analysis);

    let case_witnesses = if claims.claims.is_empty() {
        unclaimed_witnesses.as_slice()
    } else {
        analysis.witnesses.as_slice()
    };

    // Case A — Zero security claims in file -> `OvenVerdict::NoClaims` (unless a scheme failed
    // concrete round-trip correctness, an inline test failed, an unconditional
    // broken-primitive/plugin/ZK error fired, or L1 falsification was INCONCLUSIVE).
    let has_stage2_hard_error = has_inline_test_failure
        || analysis.diagnostics.iter().any(|d| {
            d.severity == Severity::Error
                && (d.code == "E_BROKEN_PRIMITIVE"
                    || d.code == "E_LEGACY_PRIMITIVE_WEAK"
                    || d.code == "E_SCHEME_ROUNDTRIP_FAILED"
                    || matches!(
                        d.code.as_str(),
                        "E_ENGINE_DISAGREEMENT" | "E_ENGINE_REPLAY_FAILED"
                    )
                    || (d.code == "E_ENGINE_UNAVAILABLE" && sym_explicit)
                    || (sym_explicit
                        && sym_sel == EngineSelection::Native
                        && d.code == "E_CA_ATTACK_VERIFIED"
                        && d.message.contains("[EXPERIMENTAL-NATIVE-MSR]"))
                    || d.code
                        .strip_prefix("E_")
                        .is_some_and(|rest| rest.starts_with("ZK_") || rest.starts_with("POLICY_")))
        })
        || symbolic_pass
            .as_ref()
            .is_some_and(|sp| sp.model_illformed && sym_explicit)
        || case_witnesses.iter().any(|w| {
            w.diagnostic.severity == Severity::Error
                && (is_protocol_reduction_or_legacy_witness(w)
                    || (sym_explicit
                        && sym_sel == EngineSelection::Native
                        && w.attack_id.starts_with("SYM-NATIVE-MSR-")
                        && w.diagnostic.code == "E_CA_ATTACK_VERIFIED"))
        });
    let has_attack_inconclusive = analysis
        .diagnostics
        .iter()
        .any(|d| d.code == "W_ATTACK_INCONCLUSIVE");
    if claims.claims.is_empty()
        && roundtrip_witnesses.is_empty()
        && l3_correct.accepted()
        && !has_stage2_hard_error
    {
        return emit_bake_no_claims(BakeNoClaimsCtx {
            loaded: &loaded,
            opts,
            eff_level,
            stem,
            start,
            infoflow_report: &infoflow_report,
            infoflow_diags: &infoflow_diags,
            roundtrip_diags: &roundtrip_diags,
            analysis: &mut analysis,
            unclaimed_witnesses: &unclaimed_witnesses,
            claims: &claims,
            l3_correct: &l3_correct,
            symbolic_pass: &symbolic_pass,
            sym_explicit,
            auto_wiring: &auto_wiring,
            suggested_primitives: &suggested_primitives,
            property_seed_notice: &property_seed_notice,
            has_attack_inconclusive,
            cfg,
        });
    }

    // Case B — Claims exist (already gated by `run_pure_stage2_gate`), OR Case A fell through
    // due to a hard error / roundtrip failure / L3 correctness failure (restore unclaimed
    // witnesses & pre-gate verdict before gating so behavior matches Case B identically).
    if claims.claims.is_empty() {
        analysis.witnesses = std::mem::take(&mut unclaimed_witnesses);
        analysis.verdict = pre_gate_verdict;
        gate_analysis_against_claims(&claims, &loaded.path, &mut analysis);
    }

    // Concrete scheme round-trip correctness failures unconditionally burn (never claim-gated).
    if !roundtrip_witnesses.is_empty() {
        analysis.witnesses.extend(roundtrip_witnesses);
        analysis.diagnostics.extend(roundtrip_diags.clone());
        analysis.verdict = combine_verdict(analysis.verdict, OvenVerdict::Burnt);
    }

    let has_burnt = analysis.verdict == OvenVerdict::Burnt
        || analysis
            .witnesses
            .iter()
            .any(|w| w.diagnostic.verdict_impact == OvenVerdict::Burnt);

    if has_burnt
        || has_inline_test_failure
        || analysis.verdict == OvenVerdict::Raw
        || analysis.verdict == OvenVerdict::BurntWeak
        || analysis.verdict == OvenVerdict::Underbaked
    {
        return emit_bake_stage2_burnt(BakeStage2BurntCtx {
            loaded: &loaded,
            opts,
            eff_level,
            start,
            has_burnt,
            has_inline_test_failure,
            infoflow_report: &infoflow_report,
            infoflow_diags: &infoflow_diags,
            synthesized_sims: &synthesized_sims,
            analysis: &mut analysis,
            claims: &claims,
            l3_correct: &l3_correct,
            symbolic_pass: &symbolic_pass,
            sym_explicit,
            cfg,
        });
    }

    // Stages 3 & 4
    let s34 = match run_bake_stage3_and_4(
        &loaded,
        opts,
        eff_level,
        stem,
        &pure_cfg,
        &mut stage_audits,
        &infoflow_report,
        &infoflow_diags,
        &roundtrip_diags,
        &analysis,
        &claims,
        &l3_correct,
        &symbolic_pass,
        sym_sel,
        sym_explicit,
        cfg,
    ) {
        Ok(res) => res,
        Err(rc) => return rc,
    };

    emit_bake_final(BakeFinalCtx {
        loaded: &loaded,
        opts,
        eff_level,
        start,
        infoflow_report: &infoflow_report,
        synthesized_sims: &synthesized_sims,
        analysis: &mut analysis,
        claims: &claims,
        l3_correct: &l3_correct,
        symbolic_pass: &symbolic_pass,
        sym_explicit,
        auto_wiring: &auto_wiring,
        suggested_primitives: &suggested_primitives,
        property_seed_notice: &property_seed_notice,
        stage_audits: &mut stage_audits,
        s34,
        cfg,
    })
}
