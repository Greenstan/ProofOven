use crate::common::{
    check_status_badge, dedup_diagnostics, parse_and_lower_file, problem_verdict, short_digest,
    worst_diagnostic_verdict, CheckStatus,
};
use crate::render::{render_card, render_diagnostics, RenderConfig};
use crate::sarif::build_sarif;
use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_ir::{check_adequacy, OvenVerdict, Severity};
use std::fs;
use std::path::Path;

pub fn cmd_check(file: &Path, cfg: &RenderConfig) -> i32 {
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
    let problem = problem_verdict(worst_diagnostic_verdict(&diags));
    let exit_code = match problem {
        Some(OvenVerdict::Raw) => 1,
        Some(OvenVerdict::Underbaked) => 3,
        Some(OvenVerdict::BurntWeak) => 4,
        Some(OvenVerdict::Burnt) => 5,
        _ => 0,
    };
    let errors = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .count();
    let warnings = diags
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .count();
    let status = if exit_code != 0 {
        CheckStatus::Failed
    } else if warnings > 0 {
        CheckStatus::Warnings
    } else {
        CheckStatus::Ok
    };

    if cfg.is_sarif() {
        cfg.print_json(&build_sarif("check", &loaded.path, &loaded.source, &diags));
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": exit_code == 0,
            "exit_code": exit_code,
            "status": status,
            // Deprecated: problem verdict only (`null` when clean); use `status`.
            "verdict": problem,
            "file": loaded.path,
            "blake3_digest": loaded.ir.blake3_digest,
            "elapsed_ms": loaded.elapsed_ms,
            "diagnostics": diags,
        }));
        return exit_code;
    }

    let mut sections = vec![vec![
        format!(
            "File    {}  ({:.1}ms)",
            cfg.bold(&loaded.path),
            loaded.elapsed_ms
        ),
        format!(
            "Digest  {}  ·  {} error(s), {} warning(s)",
            cfg.cyan(short_digest(&loaded.ir.blake3_digest)),
            errors,
            warnings
        ),
    ]];
    if !diags.is_empty() {
        sections.push(render_diagnostics(&loaded.path, &loaded.source, &diags, cfg));
    }
    let (badge, border) = check_status_badge(status, problem, errors, warnings, cfg);
    print!(
        "{}",
        render_card("ProofOven Check", &badge, &sections, cfg, Some(border))
    );
    exit_code
}

pub fn cmd_check_watch(file: &Path, watch_cycles: Option<usize>, cfg: &RenderConfig) -> i32 {
    let mut cycle = 1usize;
    let mut last_mtime = fs::metadata(file).and_then(|m| m.modified()).ok();
    let mut last_code = cmd_check(file, cfg);
    if !cfg.is_json() && !cfg.quiet {
        eprintln!(
            "{} [watch cycle {cycle}] watching `{}` (poll 200ms)",
            cfg.cyan("watch:"),
            file.display()
        );
    }

    loop {
        if let Some(limit) = watch_cycles
            && cycle >= limit
        {
            return last_code;
        }
        std::thread::sleep(std::time::Duration::from_millis(200));
        cycle += 1;
        let cur_mtime = fs::metadata(file).and_then(|m| m.modified()).ok();
        if cur_mtime != last_mtime {
            last_mtime = cur_mtime;
            last_code = cmd_check(file, cfg);
            if !cfg.is_json() && !cfg.quiet {
                eprintln!(
                    "{} [watch cycle {cycle}] change detected in `{}` (exit {last_code})",
                    cfg.cyan("watch:"),
                    file.display()
                );
            }
        }
    }
}
