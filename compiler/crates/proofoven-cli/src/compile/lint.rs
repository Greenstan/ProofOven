use crate::common::{
    check_status_badge, dedup_diagnostics, parse_and_lower_file, problem_verdict,
    worst_diagnostic_verdict, CheckStatus,
};
use crate::render::{render_card, render_diagnostics, RenderConfig};
use crate::sarif::build_sarif;
use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_ir::{check_adequacy, OvenVerdict, Severity};
use std::path::Path;

pub fn cmd_lint(file: &Path, deny_warnings: bool, cfg: &RenderConfig) -> i32 {
    let loaded = match parse_and_lower_file(file, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };
    let diags = dedup_diagnostics(
        loaded
            .diagnostics
            .into_iter()
            .chain(check_adequacy(&loaded.ir))
            .chain(DetectorRegistry::validate_oven_plugins(&loaded.ast))
            .chain(crate::bake::validate_claim_notion_resolution(
                &loaded.ast,
                &loaded.ir,
            ))
            .collect(),
    );
    let errors = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .count();
    let warnings = diags
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .count();
    let failed = errors > 0 || (deny_warnings && warnings > 0);
    let worst = worst_diagnostic_verdict(&diags);
    // Exit codes are unchanged: a failure with no error diagnostic (only denied
    // warnings) still exits as UNDERBAKED (3).
    let exit_code = if failed {
        match worst.unwrap_or(OvenVerdict::Underbaked) {
            OvenVerdict::Raw => 1,
            OvenVerdict::Underbaked => 3,
            OvenVerdict::BurntWeak => 4,
            OvenVerdict::Burnt => 5,
            _ => 1,
        }
    } else {
        0
    };
    let problem = problem_verdict(worst);
    let status = if failed {
        CheckStatus::Failed
    } else if warnings > 0 {
        CheckStatus::Warnings
    } else {
        CheckStatus::Ok
    };

    if cfg.is_sarif() {
        cfg.print_json(&build_sarif("lint", &loaded.path, &loaded.source, &diags));
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": !failed,
            "status": status,
            // Deprecated: problem verdict only (`null` when clean); use `status`.
            "verdict": problem,
            "file": loaded.path,
            "errors": errors,
            "warnings": warnings,
            "diagnostics": diags,
        }));
        return exit_code;
    }

    let mut sections = vec![vec![format!(
        "File  {}  ·  {} error(s), {} warning(s)",
        cfg.bold(&loaded.path),
        errors,
        warnings
    )]];
    if !diags.is_empty() {
        sections.push(render_diagnostics(&loaded.path, &loaded.source, &diags, cfg));
    } else {
        sections.push(vec![cfg.emerald("✓ No lint or adequacy issues found.")]);
    }
    let (badge, border) = check_status_badge(status, problem, errors, warnings, cfg);
    print!(
        "{}",
        render_card("ProofOven Lint", &badge, &sections, cfg, Some(border))
    );
    exit_code
}
