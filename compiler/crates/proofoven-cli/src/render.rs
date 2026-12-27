use comfy_table::presets::{ASCII_HORIZONTAL_ONLY, UTF8_FULL_CONDENSED};
use comfy_table::{Cell, Color, ContentArrangement, Table};
use owo_colors::OwoColorize;
use proofoven_eval::{BenchOutcome, PartyView, TestOutcome, TraceEvent};
use proofoven_ir::{BigOEstimate, DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_syntax::{ParseError, Span};
use std::collections::BTreeMap;
use std::io::IsTerminal;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OutputFormat {
    Rich,
    Plain,
    Json,
    Sarif,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ColorMode {
    Auto,
    Always,
    Never,
}

#[derive(Debug, Clone)]
pub struct RenderConfig {
    pub format: OutputFormat,
    pub color: ColorMode,
    pub quiet: bool,
    pub verbose: bool,
    pub use_color: bool,
}

impl RenderConfig {
    pub fn new(format: OutputFormat, color: ColorMode, quiet: bool, verbose: bool) -> Self {
        let no_color_env = std::env::var("NO_COLOR")
            .ok()
            .is_some_and(|v| !v.is_empty());
        let use_color = match format {
            OutputFormat::Json | OutputFormat::Plain | OutputFormat::Sarif => false,
            OutputFormat::Rich => match color {
                ColorMode::Never => false,
                ColorMode::Always => !no_color_env || std::env::var("NO_COLOR").is_err(),
                ColorMode::Auto => !no_color_env && std::io::stdout().is_terminal(),
            },
        };
        // Strictly honor NO_COLOR even if user explicitly passes --color always.
        let use_color = if no_color_env { false } else { use_color };
        Self {
            format,
            color,
            quiet,
            verbose,
            use_color,
        }
    }

    pub fn is_json(&self) -> bool {
        self.format == OutputFormat::Json
    }

    pub fn is_sarif(&self) -> bool {
        self.format == OutputFormat::Sarif
    }

    pub fn paint_rgb(&self, text: &str, r: u8, g: u8, b: u8) -> String {
        if self.use_color {
            format!("{}", text.truecolor(r, g, b))
        } else {
            text.to_string()
        }
    }

    pub fn bold_rgb(&self, text: &str, r: u8, g: u8, b: u8) -> String {
        if self.use_color {
            format!("{}", text.truecolor(r, g, b).bold())
        } else {
            text.to_string()
        }
    }

    pub fn bold(&self, text: &str) -> String {
        if self.use_color {
            format!("{}", text.bold())
        } else {
            text.to_string()
        }
    }

    pub fn dim(&self, text: &str) -> String {
        if self.use_color {
            format!("{}", text.dimmed())
        } else {
            text.to_string()
        }
    }

    pub fn gold(&self, text: &str) -> String {
        self.bold_rgb(text, 245, 180, 65)
    }

    pub fn cyan(&self, text: &str) -> String {
        self.paint_rgb(text, 125, 211, 252)
    }

    pub fn emerald(&self, text: &str) -> String {
        self.bold_rgb(text, 52, 211, 153)
    }

    pub fn amber(&self, text: &str) -> String {
        self.bold_rgb(text, 245, 194, 66)
    }

    pub fn orange(&self, text: &str) -> String {
        self.bold_rgb(text, 249, 115, 22)
    }

    pub fn crimson(&self, text: &str) -> String {
        self.bold_rgb(text, 239, 68, 68)
    }

    pub fn bright_red(&self, text: &str) -> String {
        self.bold_rgb(text, 255, 85, 85)
    }

    pub fn border(&self, text: &str) -> String {
        self.paint_rgb(text, 120, 115, 108)
    }

    pub fn verdict_badge(&self, verdict: OvenVerdict) -> String {
        let label = verdict.label();
        match verdict {
            OvenVerdict::Baked => self.emerald(label),
            OvenVerdict::ParBaked => self.amber(label),
            OvenVerdict::Underbaked => self.bold_rgb(label, 56, 189, 248),
            OvenVerdict::BurntWeak => self.orange(label),
            OvenVerdict::Burnt => self.crimson(label),
            OvenVerdict::Raw => self.bright_red(label),
        }
    }

    pub fn verdict_border_rgb(&self, verdict: OvenVerdict) -> (u8, u8, u8) {
        match verdict {
            OvenVerdict::Baked => (52, 211, 153),
            OvenVerdict::ParBaked => (245, 194, 66),
            OvenVerdict::Underbaked => (56, 189, 248),
            OvenVerdict::BurntWeak => (249, 115, 22),
            OvenVerdict::Burnt => (239, 68, 68),
            OvenVerdict::Raw => (255, 85, 85),
        }
    }

    pub fn print_json<T: serde::Serialize>(&self, value: &T) {
        match serde_json::to_string_pretty(value) {
            Ok(s) => println!("{s}"),
            Err(e) => eprintln!("failed to serialize JSON output: {e}"),
        }
    }
}

/// Strip ANSI escape sequences for width calculations.
pub fn strip_ansi(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\x1b' && chars.peek() == Some(&'[') {
            chars.next();
            for c in chars.by_ref() {
                if c.is_ascii_alphabetic() {
                    break;
                }
            }
        } else {
            out.push(ch);
        }
    }
    out
}

/// Approximate terminal column width of a string (ANSI-insensitive).
pub fn display_width(s: &str) -> usize {
    let clean = strip_ansi(s);
    clean
        .chars()
        .map(|c| {
            let cp = c as u32;
            // Common wide emoji used in verdicts / banners
            if (0x1F300..=0x1FAFF).contains(&cp) {
                2
            } else if c == '\u{fe0f}' || c == '\u{200d}' {
                0
            } else {
                1
            }
        })
        .sum()
}

fn pad_right_visible(s: &str, target_width: usize) -> String {
    let w = display_width(s);
    if w >= target_width {
        s.to_string()
    } else {
        format!("{s}{}", " ".repeat(target_width - w))
    }
}

fn wrap_plain_line(s: &str, max_width: usize) -> Vec<String> {
    if display_width(s) <= max_width || s.contains('\x1b') {
        return vec![s.to_string()];
    }
    let indent_len = s.chars().take_while(|c| *c == ' ').count().min(10);
    let cont_indent = " ".repeat(indent_len);
    let mut out = Vec::new();
    let mut current = String::new();
    let mut cur_w = 0usize;
    for word in s.split_whitespace() {
        let ww = display_width(word);
        if cur_w == 0 {
            let prefix = &s[..indent_len];
            current.push_str(prefix);
            current.push_str(word);
            cur_w = indent_len + ww;
        } else if cur_w + 1 + ww <= max_width {
            current.push(' ');
            current.push_str(word);
            cur_w += 1 + ww;
        } else {
            out.push(current);
            current = format!("{cont_indent}{word}");
            cur_w = indent_len + ww;
        }
    }
    if !current.is_empty() {
        out.push(current);
    }
    if out.is_empty() {
        out.push(String::new());
    }
    out
}

/// Render a Unicode box-drawing card with optional accent border color.
pub fn render_card(
    title: &str,
    badge: &str,
    sections: &[Vec<String>],
    cfg: &RenderConfig,
    accent: Option<(u8, u8, u8)>,
) -> String {
    if cfg.format == OutputFormat::Plain {
        let mut out = String::new();
        if badge.is_empty() {
            out.push_str(&format!("== {title} ==\n"));
        } else {
            out.push_str(&format!("== {title} [{badge}] ==\n"));
        }
        for (i, sec) in sections.iter().enumerate() {
            if sec.is_empty() {
                continue;
            }
            if i > 0 {
                out.push_str("----------------------------------------------------------------------------\n");
            }
            for line in sec {
                out.push_str(line);
                out.push('\n');
            }
        }
        return out;
    }

    let min_inner = 74usize;
    let mut inner = min_inner;
    let header_min = display_width(title) + display_width(badge) + if badge.is_empty() { 4 } else { 7 };
    inner = inner.max(header_min);
    for sec in sections {
        for line in sec {
            inner = inner.max(display_width(line) + 2);
        }
    }
    // Cap card width gently while wrapping plain lines inside closed borders
    inner = inner.min(116);

    let (br, bg, bb) = accent.unwrap_or((120, 115, 108));
    let b = |s: &str| cfg.paint_rgb(s, br, bg, bb);
    let title_styled = cfg.bold_rgb(title, 245, 180, 65);

    let mut out = String::new();
    // Top border: ╭─ Title ───────── Badge ─╮
    let top_fill = inner
        .saturating_sub(display_width(title) + display_width(badge) + if badge.is_empty() { 2 } else { 4 });
    let top = if badge.is_empty() {
        format!(
            "{} {} {} {}",
            b("╭─"),
            title_styled,
            b(&"─".repeat(top_fill)),
            b("╮")
        )
    } else {
        format!(
            "{} {} {} {} {}",
            b("╭─"),
            title_styled,
            b(&"─".repeat(top_fill.saturating_sub(1))),
            badge,
            b("─╮")
        )
    };
    out.push_str(&top);
    out.push('\n');

    let mut emitted_section = false;
    for sec in sections {
        if sec.is_empty() {
            continue;
        }
        if emitted_section {
            out.push_str(&format!(
                "{}{}{}\n",
                b("├"),
                b(&"─".repeat(inner + 2)),
                b("┤")
            ));
        }
        emitted_section = true;
        for raw_line in sec {
            for wrapped in wrap_plain_line(raw_line, inner) {
                if display_width(&wrapped) > inner {
                    out.push_str(&format!("{} {}\n", b("│"), wrapped));
                } else {
                    out.push_str(&format!(
                        "{} {} {}\n",
                        b("│"),
                        pad_right_visible(&wrapped, inner),
                        b("│")
                    ));
                }
            }
        }
    }

    out.push_str(&format!(
        "{}{}{}\n",
        b("╰"),
        b(&"─".repeat(inner + 2)),
        b("╯")
    ));
    out
}

/// Convert a byte offset in `source` into 1-indexed `(line, col)`.
pub fn offset_to_line_col(source: &str, offset: usize) -> (usize, usize) {
    let clamped = offset.min(source.len());
    let mut line = 1usize;
    let mut col = 1usize;
    for (idx, ch) in source.char_indices() {
        if idx >= clamped {
            break;
        }
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

/// Render an annotated source-line snippet pointing at `span` with `^^^`.
pub fn render_source_snippet(
    filename: &str,
    source: &str,
    span: Span,
    label: &str,
    cfg: &RenderConfig,
    accent: (u8, u8, u8),
) -> Vec<String> {
    let lines: Vec<&str> = source.lines().collect();
    if lines.is_empty() {
        return Vec::new();
    }

    let (line_no, col_no) = if span.line > 0 {
        (span.line, span.col.max(1))
    } else {
        offset_to_line_col(source, span.start)
    };

    let idx = line_no.saturating_sub(1).min(lines.len().saturating_sub(1));
    let actual_line_no = idx + 1;
    let gutter_w = (actual_line_no + 1).to_string().len().max(2);
    let mut out = Vec::new();

    out.push(format!(
        "  {}{}[{filename}:{actual_line_no}:{col_no}]",
        cfg.dim("╭─"),
        "",
    ));

    if idx > 0 {
        let prev = lines[idx - 1];
        out.push(format!(
            "  {} {}",
            cfg.dim(&format!("{:>gutter_w$}│", actual_line_no - 1)),
            cfg.dim(prev)
        ));
    }

    let target_line = lines[idx];
    out.push(format!(
        "  {} {}",
        cfg.cyan(&format!("{actual_line_no:>gutter_w$}│")),
        target_line
    ));

    let line_chars = target_line.chars().count();
    let caret_start = col_no.saturating_sub(1).min(line_chars);
    let raw_len = if span.end > span.start {
        span.end - span.start
    } else {
        1
    };
    let caret_len = raw_len.max(1).min(line_chars.saturating_sub(caret_start).max(1)).min(60);
    let carets = "^".repeat(caret_len);
    let styled_carets = cfg.bold_rgb(&carets, accent.0, accent.1, accent.2);
    let suffix = if label.is_empty() {
        String::new()
    } else {
        format!(" {}", cfg.paint_rgb(label, accent.0, accent.1, accent.2))
    };
    out.push(format!(
        "  {} {}{}{}",
        cfg.dim(&format!("{:>gutter_w$}│", "")),
        " ".repeat(caret_start),
        styled_carets,
        suffix
    ));
    out.push(format!("  {}", cfg.dim("╰─")));
    out
}

pub fn render_parse_errors(
    filename: &str,
    source: &str,
    errors: &[ParseError],
    cfg: &RenderConfig,
) -> String {
    let mut sec = vec![format!(
        "Parse failed on `{filename}` ({} error(s)):",
        errors.len()
    )];
    for err in errors {
        sec.push(format!(
            "  {} {}",
            cfg.bright_red(&format!("[{}]", err.code)),
            err.message
        ));
        sec.extend(render_source_snippet(
            filename,
            source,
            err.span,
            err.hint.as_deref().unwrap_or(""),
            cfg,
            (255, 85, 85),
        ));
    }
    render_card(
        "ProofOven Raw",
        &cfg.verdict_badge(OvenVerdict::Raw),
        &[sec],
        cfg,
        Some(cfg.verdict_border_rgb(OvenVerdict::Raw)),
    )
}

pub fn render_diagnostics(
    filename: &str,
    source: &str,
    diags: &[DiagnosticEnvelope],
    cfg: &RenderConfig,
) -> Vec<String> {
    let mut out = Vec::new();
    for d in diags {
        let (sev_label, accent) = match d.severity {
            Severity::Error => ("error", cfg.verdict_border_rgb(d.verdict_impact)),
            Severity::Warning => ("warning", (245, 194, 66)),
            Severity::Note => ("note", (125, 211, 252)),
        };
        out.push(format!(
            "{} {} {}",
            cfg.bold_rgb(&format!("[{}]", d.code), accent.0, accent.1, accent.2),
            cfg.dim(&format!("({sev_label} · {})", d.verdict_impact.label())),
            d.message
        ));
        if let Some(hop) = &d.failing_hop {
            out.push(format!("  Failing hop: {}", cfg.bold(hop)));
        }
        if d.primary_span.line > 0 || d.primary_span.end > d.primary_span.start {
            out.extend(render_source_snippet(
                filename,
                source,
                d.primary_span,
                "",
                cfg,
                accent,
            ));
        }
        for (sspan, smsg) in &d.secondary_spans {
            if sspan.line > 0 || sspan.end > sspan.start {
                out.extend(render_source_snippet(filename, source, *sspan, smsg, cfg, (125, 211, 252)));
            }
        }
        if !d.repair_recipe.is_empty() {
            out.push(format!("  {}", cfg.gold("Repair:")));
            for (i, tip) in d.repair_recipe.iter().enumerate() {
                out.push(format!("    {}. {tip}", i + 1));
            }
        }
    }
    out
}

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
        let status = if o.passed { "✓ PASS" } else { "✗ FAIL" };
        let status_cell = if cfg.use_color {
            let c = if o.passed {
                Color::Rgb {
                    r: 52,
                    g: 211,
                    b: 153,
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
