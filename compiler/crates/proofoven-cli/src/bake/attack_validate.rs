use crate::common::LoadedFile;
use crate::render::{RenderConfig, render_card, render_diagnostics};
use crate::sarif::build_sarif;
use proofoven_cryptanalysis::AttackOptions;
use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_pipeline::{combine_verdict, dedup_diagnostics};
use std::time::Instant;
use super::options::sanitize_diags_for_display;

pub(super) fn validate_attack_plugins_or_exit(
    loaded: &Option<LoadedFile>,
    pillar_norm: &str,
    plugins: &[String],
    attack_opts: AttackOptions,
    sym_explicit: bool,
    start: Instant,
    cfg: &RenderConfig,
) -> Option<i32> {
if let Some(l) = loaded {
    let schema_diags = DetectorRegistry::validate_oven_plugins(&l.ast);
    if !schema_diags.is_empty() {
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        let exit_code = OvenVerdict::Raw.exit_code(false);
        if cfg.is_sarif() {
            cfg.print_json(&build_sarif("attack", &l.path, &l.source, &schema_diags));
            return Some(exit_code);
        }
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "verdict": OvenVerdict::Raw,
                "file": l.path,
                "pillar": pillar_norm,
                "plugin": plugins.first(),
                "plugins": plugins,
                "elapsed_ms": elapsed_ms,
                "exit_code": exit_code,
                "diagnostics": schema_diags,
            }));
            return Some(exit_code);
        }
        let sections = vec![
            vec![
                format!("Target  {}", cfg.bold(&l.path)),
                "Status  Invalid `detector` / `attack_model` plugin schema (E_PLUGIN_INVALID_SCHEMA)."
                    .to_string(),
            ],
            render_diagnostics(&l.path, &l.source, &schema_diags, cfg),
        ];
        print!(
            "{}",
            render_card(
                "ProofOven Attack — Invalid Plugin Schema",
                &format!(
                    "{} [{:.0}ms]",
                    cfg.verdict_badge(OvenVerdict::Raw),
                    elapsed_ms
                ),
                &sections,
                cfg,
                Some(cfg.verdict_border_rgb(OvenVerdict::Raw)),
            )
        );
        return Some(exit_code);
    }

    // DS:EXT-GW5-140 & AUD-CLI-2: Collect ALL Stage-1 `Severity::Error` diagnostics
    // (not just `verdict_impact == OvenVerdict::Raw`), compute worst failing verdict
    // (promoting non-failing impacts to `Raw`), emit plain/JSON/SARIF, and exit with
    // that verdict's exit code (`rc=1`/`3`/`4`/`5`). When an explicit symbolic engine
    // was requested alongside a non-`Raw` error (e.g. `--engine tamarin` on nonce reuse),
    // continue into the unified `AttackFinalOutcome` ladder so `ModelIllformed` still
    // takes precedence while preserving Stage-1 diagnostics across all formats.
    let stage1_errors: Vec<DiagnosticEnvelope> = dedup_diagnostics(l.diagnostics.clone())
        .into_iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    if !stage1_errors.is_empty() {
        let mut worst = OvenVerdict::Raw;
        let mut first = true;
        for d in &stage1_errors {
            let impact = match d.verdict_impact {
                OvenVerdict::Baked
                | OvenVerdict::Proofed
                | OvenVerdict::NoClaims
                | OvenVerdict::ParBaked => OvenVerdict::Raw,
                other => other,
            };
            worst = if first {
                first = false;
                impact
            } else {
                combine_verdict(worst, impact)
            };
        }
        if worst == OvenVerdict::Raw || !sym_explicit {
            let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
            let exit_code = worst.exit_code(false);
            if cfg.is_sarif() {
                cfg.print_json(&build_sarif("attack", &l.path, &l.source, &stage1_errors));
                return Some(exit_code);
            }
            if cfg.is_json() {
                cfg.print_json(&serde_json::json!({
                    "ok": false,
                    "verdict": worst,
                    "file": l.path,
                    "pillar": pillar_norm,
                    "plugin": plugins.first(),
                    "plugins": plugins,
                    "elapsed_ms": elapsed_ms,
                    "exit_code": exit_code,
                    "seed": format!("0x{:016x}", attack_opts.seed),
                    "seed_source": if attack_opts.deterministic { "deterministic" } else { "os" },
                    "diagnostics": stage1_errors,
                    "stage1_diagnostics": stage1_errors,
                    "report": {
                        "verdict": worst,
                        "witnesses": [],
                        "diagnostics": stage1_errors,
                    },
                }));
                return Some(exit_code);
            }
            let (card_title, status_msg) = match worst {
                OvenVerdict::Burnt => (
                    "ProofOven Attack — Static Security Error",
                    "Stage 1 static security check BURNT; fix errors before running `oven attack`.",
                ),
                OvenVerdict::BurntWeak => (
                    "ProofOven Attack — Weak Security Parameter",
                    "Stage 1 static security check flagged weak parameters or legacy primitive error.",
                ),
                OvenVerdict::Underbaked => (
                    "ProofOven Attack — Model Adequacy Error",
                    "Stage 1 adequacy gate blocked; fix errors before running `oven attack`.",
                ),
                _ => (
                    "ProofOven Attack — Static Check Error",
                    "Stage 1 static/type check failed; fix errors before running `oven attack`.",
                ),
            };
            let display_errs = sanitize_diags_for_display(&stage1_errors, worst);
            let sections = vec![
                vec![
                    format!("Target  {}", cfg.bold(&l.path)),
                    format!("Status  {status_msg}"),
                ],
                render_diagnostics(&l.path, &l.source, &display_errs, cfg),
            ];
            print!(
                "{}",
                render_card(
                    card_title,
                    &format!("{} [{:.0}ms]", cfg.verdict_badge(worst), elapsed_ms),
                    &sections,
                    cfg,
                    Some(cfg.verdict_border_rgb(worst)),
                )
            );
            return Some(exit_code);
        }
    }
}
    None
}
