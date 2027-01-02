use crate::common::{
    apply_eval_overrides, build_eval_options, emit_io_error, parse_and_lower_file, short_digest,
    validate_bench_vary_ranges,
};
use crate::kitchen::ResolvedConfig;
use crate::render::{render_bench_table, render_bigo_table, render_card, RenderConfig};
use proofoven_eval::run_benches;
use proofoven_ir::{analyze_bigo, Severity};
use std::path::Path;

#[allow(clippy::too_many_arguments)]
pub fn cmd_bigo(
    file: &Path,
    empirical: bool,
    device: &str,
    seed: Option<&str>,
    resolved: &ResolvedConfig,
    manifest_dir: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
    let loaded = match parse_and_lower_file(file, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };

    let estimates = analyze_bigo(&loaded.ir);
    let bigo_warnings: Vec<_> = loaded
        .diagnostics
        .iter()
        .filter(|d| d.code == "W_BIGO_MISMATCH" || (d.severity == Severity::Warning && d.code.contains("BIGO")))
        .collect();

    let empirical_outcomes = if empirical {
        let mut opts = match build_eval_options(seed, device, &[]) {
            Ok(o) => o,
            Err(e) => {
                emit_io_error(&loaded.path, &e, cfg);
                return 1;
            }
        };
        if let Err(e) = apply_eval_overrides(
            &mut opts,
            Some(file),
            resolved,
            manifest_dir,
            None,
            &[],
            None,
            false,
            false,
        ) {
            emit_io_error(&loaded.path, &e, cfg);
            return 1;
        }
        if let Err(e) = validate_bench_vary_ranges(&loaded.ast) {
            emit_io_error(&loaded.path, &e, cfg);
            return 1;
        }
        match run_benches(&loaded.ast, opts) {
            Ok(b) => Some(b),
            Err(e) => {
                emit_io_error(&loaded.path, &format!("empirical bench failed: {e}"), cfg);
                return 1;
            }
        }
    } else {
        None
    };

    if cfg.is_sarif() {
        let owned_warnings: Vec<_> = bigo_warnings.into_iter().cloned().collect();
        cfg.print_json(&crate::sarif::build_sarif(
            "bigo",
            &loaded.path,
            &loaded.source,
            &owned_warnings,
        ));
        return 0;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "file": loaded.path,
            "blake3_digest": loaded.ir.blake3_digest,
            "estimates": estimates,
            "warnings": bigo_warnings,
            "empirical": empirical_outcomes,
        }));
        return 0;
    }

    let mut sections = vec![vec![format!(
        "{}    {}  {} {}{}",
        cfg.dim("File"),
        cfg.bold(&loaded.path),
        cfg.dim("(BLAKE3:"),
        cfg.cyan(short_digest(&loaded.ir.blake3_digest)),
        cfg.dim(")")
    )]];

    if estimates.is_empty() {
        sections.push(vec!["No functions or protocols found for Big-O analysis.".to_string()]);
    } else {
        sections.push(
            render_bigo_table(&estimates, cfg)
                .lines()
                .map(|l| l.to_string())
                .collect(),
        );
    }

    if !bigo_warnings.is_empty() {
        let mut wsec = vec![cfg.amber("Declared Cost Mismatches:")];
        for w in bigo_warnings {
            wsec.push(format!("  ⚠ [{}] {}", w.code, w.message));
        }
        sections.push(wsec);
    }

    if let Some(ref outcomes) = empirical_outcomes {
        let mut esec = vec![cfg.bold("Empirical Op-Count / Bench Sweep")];
        if outcomes.is_empty() {
            esec.push("  (no `bench` blocks declared in file)".to_string());
        } else {
            esec.extend(
                render_bench_table(outcomes, cfg)
                    .lines()
                    .map(|l| l.to_string()),
            );
        }
        sections.push(esec);
    }

    let badge = if empirical {
        format!("{} targets · empirical", estimates.len())
    } else {
        format!("{} targets · static", estimates.len())
    };
    print!(
        "{}",
        render_card("ProofOven Big-O", &badge, &sections, cfg, Some((125, 211, 252)))
    );
    0
}
