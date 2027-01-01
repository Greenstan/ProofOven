use crate::common::{LoadedFile, level_name, short_digest, worst_diagnostic_verdict};
use crate::render::{RenderConfig, render_card, render_diagnostics};
use crate::sarif::build_sarif;
use proofoven_ir::OvenVerdict;
use proofoven_syntax::Level;
use super::options::sanitize_diags_for_display;

pub(super) fn emit_auto_resolve_block(
    loaded: &LoadedFile,
    eff_level: Level,
    strict: bool,
    wiring: &crate::resolve::AutoResolveWiring,
    elapsed_ms: f64,
    cfg: &RenderConfig,
) -> i32 {
    let ir = &loaded.ir;
    let worst = worst_diagnostic_verdict(&wiring.diagnostics)
        .unwrap_or(OvenVerdict::Underbaked);
    let exit_code = worst.exit_code(strict).max(1);
    if cfg.is_sarif() {
        cfg.print_json(&build_sarif(
            "bake",
            &loaded.path,
            &loaded.source,
            &wiring.diagnostics,
        ));
        return exit_code;
    }
    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": false,
            "stage": "resolve",
            "verdict": worst,
            "exit_code": exit_code,
            "file": loaded.path,
            "level": level_name(eff_level),
            "blake3_digest": ir.blake3_digest,
            "elapsed_ms": elapsed_ms,
            "auto_resolved": wiring.bindings,
            "diagnostics": wiring.diagnostics,
        }));
        return exit_code;
    }
    let mut sections = vec![vec![
        format!("Target  {}", cfg.bold(&loaded.path)),
        format!(
            "Level   {}  ·  BLAKE3: {}",
            level_name(eff_level),
            short_digest(&ir.blake3_digest)
        ),
        "Status  Pillar 6.6 `--auto-resolve` blocked.".to_string(),
    ]];
    let display_diags = sanitize_diags_for_display(&wiring.diagnostics, worst);
    sections.push(render_diagnostics(
        &loaded.path,
        &loaded.source,
        &display_diags,
        cfg,
    ));
    print!(
        "{}",
        render_card(
            "ProofOven Bake — Auto-Resolve Gate",
            &format!("{} [{:.0}ms]", cfg.verdict_badge(worst), elapsed_ms),
            &sections,
            cfg,
            Some(cfg.verdict_border_rgb(worst))
        )
    );
    exit_code
}

pub(super) fn emit_stage1_failure(
    loaded: &LoadedFile,
    eff_level: Level,
    strict: bool,
    worst: OvenVerdict,
    elapsed_ms: f64,
    cfg: &RenderConfig,
) -> i32 {
    let ir = &loaded.ir;
    let exit_code = worst.exit_code(strict);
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
    let stage_msg = match worst {
        OvenVerdict::Raw => "Stage 1 (Pre-Heat) failed: syntax/type/static errors.",
        OvenVerdict::Burnt => {
            "Stage 1 (Pre-Heat) BURNT: static security error (e.g. nonce/one-time pad reuse)."
        }
        OvenVerdict::BurntWeak => {
            "Stage 1 (Pre-Heat) BURNT-WEAK: weak security parameter or legacy primitive error."
        }
        _ => "Stage 1 (Adequacy Gate) blocked: model inadequacy or missing assumptions.",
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
    let display_diags = sanitize_diags_for_display(&loaded.diagnostics, worst);
    sections.push(render_diagnostics(
        &loaded.path,
        &loaded.source,
        &display_diags,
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
    exit_code
}
