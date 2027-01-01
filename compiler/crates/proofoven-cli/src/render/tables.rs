use super::config::{OutputFormat, RenderConfig};
use comfy_table::presets::{ASCII_HORIZONTAL_ONLY, UTF8_FULL_CONDENSED};
use comfy_table::{Cell, Color, ContentArrangement, Table};
use proofoven_eval::{BenchOutcome, PartyView, TestOutcome, TraceEvent};
use proofoven_ir::BigOEstimate;
use std::collections::BTreeMap;


pub fn make_table(headers: &[&str], cfg: &RenderConfig) -> Table {
    let mut table = Table::new();
    table.set_content_arrangement(ContentArrangement::Dynamic);
    if cfg.format == OutputFormat::Plain {
        table.load_preset(ASCII_HORIZONTAL_ONLY);
    } else {
        table.load_preset(UTF8_FULL_CONDENSED);
    }
    let header_cells: Vec<Cell> = headers
        .iter()
        .map(|h| {
            if cfg.use_color {
                Cell::new(*h).fg(Color::Rgb {
                    r: 245,
                    g: 180,
                    b: 65,
                })
            } else {
                Cell::new(*h)
            }
        })
        .collect();
    table.set_header(header_cells);
    table
}

pub fn render_party_views(views: &BTreeMap<String, PartyView>, cfg: &RenderConfig) -> String {
    let mut table = make_table(
        &[
            "Party",
            "Inputs",
            "Outputs",
            "Sent",
            "Received",
            "RO Queries",
            "Aborted",
        ],
        cfg,
    );

    for (name, pv) in views {
        let inputs = if pv.inputs.is_empty() {
            "—".to_string()
        } else {
            pv.inputs
                .iter()
                .map(|(k, v)| format!("{k}={}", truncate(v, 28)))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let outputs = if pv.outputs.is_empty() {
            "—".to_string()
        } else {
            pv.outputs
                .iter()
                .map(|o| truncate(o, 28))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let sent = if pv.sent.is_empty() {
            "—".to_string()
        } else {
            pv.sent
                .iter()
                .map(|(r, to, m)| format!("r{r}→{to}: {}", truncate(m, 20)))
                .collect::<Vec<_>>()
                .join("\n")
        };
        let recv = if pv.received.is_empty() {
            "—".to_string()
        } else {
            pv.received
                .iter()
                .map(|(r, from, m)| format!("r{r}←{from}: {}", truncate(m, 20)))
                .collect::<Vec<_>>()
                .join("\n")
        };
        let ro = if pv.ro_queries.is_empty() {
            "0".to_string()
        } else {
            format!(
                "{} ({})",
                pv.ro_queries.len(),
                pv.ro_queries
                    .iter()
                    .take(2)
                    .map(|(o, _, _)| o.as_str())
                    .collect::<Vec<_>>()
                    .join(",")
            )
        };
        let aborted = pv.aborted.as_deref().unwrap_or("no").to_string();
        let abort_cell = if cfg.use_color && pv.aborted.is_some() {
            Cell::new(aborted).fg(Color::Rgb {
                r: 239,
                g: 68,
                b: 68,
            })
        } else if cfg.use_color {
            Cell::new(aborted).fg(Color::Rgb {
                r: 52,
                g: 211,
                b: 153,
            })
        } else {
            Cell::new(aborted)
        };
        table.add_row(vec![
            Cell::new(name),
            Cell::new(inputs),
            Cell::new(outputs),
            Cell::new(sent),
            Cell::new(recv),
            Cell::new(ro),
            abort_cell,
        ]);
    }

    table.to_string()
}

pub fn render_bigo_table(estimates: &[BigOEstimate], cfg: &RenderConfig) -> String {
    let mut table = make_table(
        &[
            "Target", "Time", "Rounds", "Queries", "Space", "Declared", "Status",
        ],
        cfg,
    );

    for est in estimates {
        let declared = est.declared_cost.as_deref().unwrap_or("—");
        let status = if est.declared_cost.is_none() {
            "inferred"
        } else if est.matches_declared {
            "✓ match"
        } else {
            "⚠ mismatch"
        };
        let status_cell = if cfg.use_color {
            let color = if est.matches_declared {
                Color::Rgb {
                    r: 52,
                    g: 211,
                    b: 153,
                }
            } else {
                Color::Rgb {
                    r: 245,
                    g: 194,
                    b: 66,
                }
            };
            Cell::new(status).fg(color)
        } else {
            Cell::new(status)
        };
        table.add_row(vec![
            Cell::new(&est.target),
            Cell::new(&est.time),
            Cell::new(&est.rounds),
            Cell::new(&est.queries),
            Cell::new(&est.space),
            Cell::new(declared),
            status_cell,
        ]);
    }

    table.to_string()
}

pub fn render_trace_table(trace: &[TraceEvent], cfg: &RenderConfig) -> String {
    let mut table = make_table(&["Step", "Round", "Party", "Kind", "Detail"], cfg);
    for ev in trace {
        table.add_row(vec![
            Cell::new(ev.step.to_string()),
            Cell::new(ev.round.to_string()),
            Cell::new(ev.party.as_deref().unwrap_or("—")),
            Cell::new(&ev.kind),
            Cell::new(truncate(&ev.detail, 64)),
        ]);
    }
    table.to_string()
}

pub fn render_test_table(rows: &[(String, TestOutcome)], cfg: &RenderConfig) -> String {
    let mut table = make_table(
        &["File", "Test / Property", "Kind", "Trials", "Time (ms)", "Status", "Detail"],
        cfg,
    );
    for (file, o) in rows {
        let kind = if o.is_property { "property" } else { "test" };
        let status = if o.passed {
            "✓ PASS"
        } else if o.inconclusive {
            "? INCONCLUSIVE"
        } else {
            "✗ FAIL"
        };
        let status_cell = if cfg.use_color {
            let c = if o.passed {
                Color::Rgb {
                    r: 52,
                    g: 211,
                    b: 153,
                }
            } else if o.inconclusive {
                Color::Rgb {
                    r: 245,
                    g: 194,
                    b: 66,
                }
            } else {
                Color::Rgb {
                    r: 239,
                    g: 68,
                    b: 68,
                }
            };
            Cell::new(status).fg(c)
        } else {
            Cell::new(status)
        };
        let mut detail = String::new();
        if let Some(err) = &o.error {
            detail.push_str(err);
        }
        if let Some(ce) = &o.shrunk_counterexample {
            if !detail.is_empty() {
                detail.push_str(" | ");
            }
            detail.push_str(&format!("shrunk: {ce}"));
        }
        if detail.is_empty() {
            detail.push('—');
        }
        table.add_row(vec![
            Cell::new(file),
            Cell::new(&o.name),
            Cell::new(kind),
            Cell::new(o.trials.to_string()),
            Cell::new(format!("{:.2}", o.duration_ms)),
            status_cell,
            Cell::new(truncate(&detail, 60)),
        ]);
    }
    table.to_string()
}

pub fn render_bench_table(outcomes: &[BenchOutcome], cfg: &RenderConfig) -> String {
    let mut table = make_table(
        &["Benchmark", "Kind", "Device", "ns/op", "Empirical Big-O", "Summary"],
        cfg,
    );
    for b in outcomes {
        table.add_row(vec![
            Cell::new(&b.name),
            Cell::new(&b.kind),
            Cell::new(&b.device),
            Cell::new(
                b.ns_per_op
                    .map(|v| format!("{v:.2}"))
                    .unwrap_or_else(|| "—".to_string()),
            ),
            Cell::new(b.empirical_bigo.as_deref().unwrap_or("—")),
            Cell::new(truncate(&b.summary, 52)),
        ]);
    }
    table.to_string()
}

pub fn truncate(s: &str, max_chars: usize) -> String {
    let clean = s.replace('\n', " ");
    let count = clean.chars().count();
    if count <= max_chars {
        clean
    } else {
        let prefix: String = clean.chars().take(max_chars.saturating_sub(1)).collect();
        format!("{prefix}…")
    }
}
