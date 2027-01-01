use super::soundness::run_soundness_mutant_suite;
use super::v2_suite::run_v2_soundness_mutant_suite;
use crate::common::emit_io_error;
use crate::render::{make_table, render_card, RenderConfig};
use comfy_table::{Cell, Color};
use std::path::Path;
use std::time::Instant;

pub fn cmd_mutate(
    suite_name: &str,
    require_kill_rate: f64,
    lean_root_opt: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
    let start = Instant::now();
    let rows = if suite_name.eq_ignore_ascii_case("soundness") {
        let (v1_rows, _lean_root) = run_soundness_mutant_suite(lean_root_opt, true);
        v1_rows
    } else if suite_name.eq_ignore_ascii_case("v2-soundness") {
        run_v2_soundness_mutant_suite()
    } else if suite_name.eq_ignore_ascii_case("all") {
        let (mut all_rows, _lean_root) = run_soundness_mutant_suite(lean_root_opt, true);
        all_rows.extend(run_v2_soundness_mutant_suite());
        all_rows
    } else {
        emit_io_error(
            suite_name,
            "unsupported --suite value (expected `soundness`, `v2-soundness`, or `all`)",
            cfg,
        );
        return 1;
    };

    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let total = rows.len();
    let killed_count = rows.iter().filter(|r| r.killed).count();
    let survived_count = total - killed_count;
    let kill_rate = if total == 0 {
        0.0
    } else {
        (killed_count as f64) * 100.0 / (total as f64)
    };
    let passed = kill_rate + 1e-9 >= require_kill_rate;
    let exit_code = if passed { 0 } else { 5 };

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": passed,
            "suite": suite_name,
            "total": total,
            "killed": killed_count,
            "survived": survived_count,
            "kill_rate": kill_rate,
            "required_kill_rate": require_kill_rate,
            "elapsed_ms": elapsed_ms,
            "results": rows,
        }));
        return exit_code;
    }

    let mut table = make_table(
        &[
            "Mutant ID",
            "Target",
            "Expected Code",
            "Observed Code",
            "Verdict",
            "Status",
        ],
        cfg,
    );
    for r in &rows {
        let status_str = if r.killed { "KILLED" } else { "SURVIVED" };
        let status_cell = if cfg.use_color {
            let rgb = if r.killed {
                Color::Rgb { r: 52, g: 211, b: 153 }
            } else {
                Color::Rgb { r: 239, g: 68, b: 68 }
            };
            Cell::new(status_str).fg(rgb)
        } else {
            Cell::new(status_str)
        };
        table.add_row(vec![
            Cell::new(&r.id),
            Cell::new(&r.target),
            Cell::new(r.expected_codes.join(" | ")),
            Cell::new(&r.observed_code),
            Cell::new(r.observed_verdict.label()),
            status_cell,
        ]);
    }

    let header = vec![
        format!("Suite      {} ({} mandatory operator(s))", cfg.bold(suite_name), total),
        format!(
            "Kill Rate  {}/{} = {:.1}%  (required: {:.1}%, {:.1}ms)",
            killed_count, total, kill_rate, require_kill_rate, elapsed_ms
        ),
    ];
    let table_lines: Vec<String> = table.to_string().lines().map(|l| l.to_string()).collect();
    let badge = if passed {
        cfg.emerald(&format!("✓ {killed_count}/{total} ({kill_rate:.1}%)"))
    } else {
        cfg.crimson(&format!("✗ {killed_count}/{total} ({kill_rate:.1}%)"))
    };
    let accent = if passed { (52, 211, 153) } else { (239, 68, 68) };

    print!(
        "{}",
        render_card(
            "ProofOven Soundness Mutant Kill Matrix",
            &badge,
            &[header, table_lines],
            cfg,
            Some(accent),
        )
    );
    exit_code
}
