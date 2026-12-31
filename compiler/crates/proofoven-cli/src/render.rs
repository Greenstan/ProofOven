use comfy_table::presets::{ASCII_HORIZONTAL_ONLY, UTF8_FULL_CONDENSED};
use comfy_table::{Cell, Color, ContentArrangement, Table};
use owo_colors::OwoColorize;
use proofoven_cryptanalysis::{AnalysisReport, AttackWitness, EpistemicHorizonReceipt};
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
            OvenVerdict::Proofed => self.bold_rgb(label, 214, 196, 160),
            OvenVerdict::NoClaims => self.bold_rgb(label, 148, 163, 184),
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
            OvenVerdict::Proofed => (214, 196, 160),
            OvenVerdict::NoClaims => (148, 163, 184),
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

    pub fn brand_wordmark(&self) -> String {
        if !self.use_color {
            return "ProofOven".to_string();
        }
        // Warm hearth gradient matching website/public/og-image.svg (#FFF1A8 -> #FF781F)
        let chars = ['P', 'r', 'o', 'o', 'f', 'O', 'v', 'e', 'n'];
        let colors: [(u8, u8, u8); 9] = [
            (255, 241, 168),
            (255, 224, 128),
            (255, 206, 94),
            (255, 185, 51),
            (255, 168, 42),
            (255, 152, 36),
            (255, 136, 32),
            (255, 124, 30),
            (232, 74, 20),
        ];
        let mut out = String::new();
        for (ch, (r, g, b)) in chars.iter().zip(colors.iter()) {
            out.push_str(&format!("{}", ch.truecolor(*r, *g, *b).bold()));
        }
        out
    }

    pub fn prompt(&self, text: &str) -> String {
        self.bold_rgb(text, 255, 168, 42)
    }
}

/// Renders the compact ProofOven hearth + chimney smoke-key logo banner
/// (inspired by modern TUI developer tools like Claude Code / Antigravity).
pub fn render_logo_banner(cfg: &RenderConfig, subtitle: &str, hint: Option<&str>) -> String {
    let version = env!("CARGO_PKG_VERSION");
    let smoke = |s: &str| cfg.paint_rgb(s, 150, 156, 168);
    let chimney = |s: &str| cfg.paint_rgb(s, 234, 159, 83);
    let dome = |s: &str| cfg.paint_rgb(s, 247, 229, 197);
    let flame_hi = |s: &str| cfg.bold_rgb(s, 255, 241, 168);
    let flame_mid = |s: &str| cfg.bold_rgb(s, 255, 157, 46);
    let flame_lo = |s: &str| cfg.bold_rgb(s, 232, 74, 20);
    let base = |s: &str| cfg.bold_rgb(s, 200, 114, 46);

    let line1 = format!(
        "      {}   {}  {}",
        smoke("o─┬┬"),
        cfg.brand_wordmark(),
        cfg.dim(&format!("v{version}"))
    );
    let line2 = format!(
        "      {}      {}",
        smoke("·"),
        cfg.paint_rgb(subtitle, 196, 186, 174)
    );
    let line3 = match hint {
        Some(h) => format!("    {}      {}", chimney("▄█▄"), cfg.dim(h)),
        None => format!("    {}", chimney("▄█▄")),
    };
    let line4 = format!(
        "  {}{}{}   {}",
        dome("▄█████"),
        chimney("█"),
        dome("▄"),
        cfg.dim("────────────────────────────────────────")
    );
    let line5 = format!(
        " {}{}{}{}{}",
        dome("███"),
        chimney("▄"),
        flame_hi("▲"),
        chimney("▄"),
        dome("███")
    );
    let line6 = format!(
        " {}{}{}{}{}{}",
        dome("██"),
        chimney("█"),
        flame_lo("("),
        flame_mid("●"),
        flame_lo(")"),
        format!("{}{}", chimney("█"), dome("██"))
    );
    let line7 = format!(" {}", base("▀▀▀▀▀▀▀▀▀"));

    format!("\n{line1}\n{line2}\n{line3}\n{line4}\n{line5}\n{line6}\n{line7}\n\n")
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
        let sev_badge = match d.severity {
            Severity::Error => format!("({sev_label} · {})", d.verdict_impact.label()),
            Severity::Warning | Severity::Note => format!("({sev_label})"),
        };
        out.push(format!(
            "{} {} {}",
            cfg.bold_rgb(&format!("[{}]", d.code), accent.0, accent.1, accent.2),
            cfg.dim(&sev_badge),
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

/// A deduplicated presentation entry for an `AttackWitness`, optionally absorbing
/// trivial zero-key inverse helper witnesses into `also_affected`.
#[derive(Debug, Clone)]
pub struct DeduplicatedWitness<'a> {
    pub primary: &'a AttackWitness,
    pub also_affected: Vec<String>,
    pub has_grouped_repair: bool,
}

/// Presentation-layer deduplicated view over a slice of `AttackWitness` findings.
#[derive(Debug, Clone)]
pub struct DeduplicatedAttackView<'a> {
    pub items: Vec<DeduplicatedWitness<'a>>,
    pub folded_count: usize,
    /// Shared repair recipes appearing across 2+ primary witnesses:
    /// `(attack_ids_or_targets, repair_tips)`.
    pub grouped_repairs: Vec<(Vec<String>, Vec<String>)>,
}

fn is_trivial_zero_secret(secret: Option<&str>) -> bool {
    let Some(raw) = secret else {
        return false;
    };
    let norm = raw.trim().to_ascii_lowercase();
    matches!(norm.as_str(), "k=0" | "shift=0" | "key=0" | "0")
}

fn has_nontrivial_secret(w: &AttackWitness) -> bool {
    w.recovered_secret
        .as_deref()
        .is_some_and(|s| !is_trivial_zero_secret(Some(s)))
}

fn is_inverse_helper_name(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    low.ends_with("_dec")
        || low.ends_with("_decrypt")
        || low.starts_with("decrypt")
        || low.starts_with("inv_")
        || low.ends_with("_inv")
        || low.ends_with("_sub")
}

fn inverse_helper_stem(name: &str) -> Option<String> {
    let low = name.to_ascii_lowercase();
    for suffix in ["_decrypt", "_dec", "_inv", "_sub"] {
        if let Some(stem) = low.strip_suffix(suffix)
            && !stem.is_empty()
        {
            return Some(stem.to_string());
        }
    }
    for prefix in ["decrypt_", "inv_"] {
        if let Some(stem) = low.strip_prefix(prefix)
            && !stem.is_empty()
        {
            return Some(stem.to_string());
        }
    }
    None
}

/// Deduplicate presentation witnesses:
/// 1. Within the same `attack_id`, if at least one witness recovered a non-trivial secret,
///    fold trivial zero-key (`k=0` / `shift=0`) inverse helpers (`*_dec`, `decrypt*`, `inv_*`, `*_sub`)
///    into `also_affected` on the matching primary witness.
/// 2. Deduplicate identical `repair_recipe` blocks shared by 2+ primary witnesses into
///    `grouped_repairs` so shared repair tips are rendered once.
pub fn deduplicate_witnesses(witnesses: &[AttackWitness]) -> DeduplicatedAttackView<'_> {
    let mut group_has_nontrivial: BTreeMap<&str, bool> = BTreeMap::new();
    for w in witnesses {
        let entry = group_has_nontrivial
            .entry(w.attack_id.as_str())
            .or_insert(false);
        if has_nontrivial_secret(w) {
            *entry = true;
        }
    }

    let mut items: Vec<DeduplicatedWitness<'_>> = Vec::new();
    let mut deferred_folds: Vec<&AttackWitness> = Vec::new();

    for w in witnesses {
        let group_nontrivial = group_has_nontrivial
            .get(w.attack_id.as_str())
            .copied()
            .unwrap_or(false);
        if group_nontrivial
            && is_inverse_helper_name(&w.target_name)
            && is_trivial_zero_secret(w.recovered_secret.as_deref())
        {
            deferred_folds.push(w);
        } else {
            items.push(DeduplicatedWitness {
                primary: w,
                also_affected: Vec::new(),
                has_grouped_repair: false,
            });
        }
    }

    let mut folded_count = 0usize;
    for folded in deferred_folds {
        let stem = inverse_helper_stem(&folded.target_name);
        let target_idx = stem
            .as_deref()
            .and_then(|st| {
                items.iter().position(|it| {
                    it.primary.attack_id == folded.attack_id
                        && has_nontrivial_secret(it.primary)
                        && it.primary.target_name.to_ascii_lowercase().starts_with(st)
                })
            })
            .or_else(|| {
                items.iter().position(|it| {
                    it.primary.attack_id == folded.attack_id && has_nontrivial_secret(it.primary)
                })
            })
            .or_else(|| {
                items
                    .iter()
                    .position(|it| it.primary.attack_id == folded.attack_id)
            });

        if let Some(idx) = target_idx {
            if !items[idx].also_affected.contains(&folded.target_name) {
                items[idx].also_affected.push(folded.target_name.clone());
            }
            folded_count += 1;
        } else {
            items.push(DeduplicatedWitness {
                primary: folded,
                also_affected: Vec::new(),
                has_grouped_repair: false,
            });
        }
    }

    // Group identical non-empty repair recipes shared by 2+ primary witnesses.
    let mut recipe_buckets: Vec<(Vec<String>, Vec<usize>)> = Vec::new();
    for (idx, item) in items.iter().enumerate() {
        if item.primary.repair_recipe.is_empty() {
            continue;
        }
        if let Some((_, bucket)) = recipe_buckets
            .iter_mut()
            .find(|(tips, _)| *tips == item.primary.repair_recipe)
        {
            bucket.push(idx);
        } else {
            recipe_buckets.push((item.primary.repair_recipe.clone(), vec![idx]));
        }
    }

    let mut grouped_repairs = Vec::new();
    for (tips, idxs) in recipe_buckets {
        if idxs.len() >= 2 {
            let mut labels = Vec::with_capacity(idxs.len());
            for idx in idxs {
                items[idx].has_grouped_repair = true;
                let w = items[idx].primary;
                labels.push(format!("{} (`{}`)", w.attack_id, w.target_name));
            }
            grouped_repairs.push((labels, tips));
        }
    }

    DeduplicatedAttackView {
        items,
        folded_count,
        grouped_repairs,
    }
}

fn wrap_labeled_text(
    first_prefix: &str,
    plain_prefix_width: usize,
    text: &str,
    max_width: usize,
) -> Vec<String> {
    let body_max = max_width.saturating_sub(plain_prefix_width).max(24);
    let wrapped = wrap_plain_line(text, body_max);
    let cont_indent = " ".repeat(plain_prefix_width);
    wrapped
        .into_iter()
        .enumerate()
        .map(|(i, part)| {
            if i == 0 {
                format!("{first_prefix}{part}")
            } else {
                format!("{cont_indent}{part}")
            }
        })
        .collect()
}

pub const FINDINGS_DETECTED_VERDICT_LABEL: &str = "FINDINGS DETECTED WITHIN MODEL";

/// Reconcile an `EpistemicHorizonReceipt::verdict_label` with the final verdict,
/// inconclusive status, and findings status so it never claims
/// `NO ATTACK FOUND WITHIN MODEL` alongside `Burnt` / findings / inconclusive exits.
pub fn reconcile_horizon_label(
    horizon: &mut EpistemicHorizonReceipt,
    final_verdict: OvenVerdict,
    has_inconclusive: bool,
    has_findings: bool,
) {
    use proofoven_cryptanalysis::witness::{
        ATTACK_FOUND_VERDICT_LABEL, INCONCLUSIVE_VERDICT_LABEL, NO_ATTACK_VERDICT_LABEL,
    };
    let findings_present = has_findings
        || matches!(
            final_verdict,
            OvenVerdict::Burnt | OvenVerdict::BurntWeak | OvenVerdict::Raw
        );
    if findings_present {
        if horizon.verdict_label == NO_ATTACK_VERDICT_LABEL
            || horizon.verdict_label == INCONCLUSIVE_VERDICT_LABEL
        {
            horizon.verdict_label = FINDINGS_DETECTED_VERDICT_LABEL.to_string();
        }
    } else if has_inconclusive {
        horizon.verdict_label = INCONCLUSIVE_VERDICT_LABEL.to_string();
    } else if horizon.verdict_label == INCONCLUSIVE_VERDICT_LABEL
        || horizon.verdict_label == ATTACK_FOUND_VERDICT_LABEL
        || horizon.verdict_label == FINDINGS_DETECTED_VERDICT_LABEL
    {
        horizon.verdict_label = NO_ATTACK_VERDICT_LABEL.to_string();
    }
}

/// Render a compact Epistemic Horizon Receipt section suitable for embedding inside a card.
pub fn render_horizon_section(
    horizon: &EpistemicHorizonReceipt,
    cfg: &RenderConfig,
) -> Vec<String> {
    let mut lines = vec![
        cfg.bold("Epistemic Horizon Receipt"),
        format!("  {} {}", cfg.dim("Status :"), horizon.verdict_label),
    ];
    lines.extend(wrap_labeled_text(
        &format!("  {} ", cfg.dim("Bounds :")),
        11,
        &horizon.horizon_bounds,
        106,
    ));
    lines.push(format!(
        "  {} {} attack class(es)",
        cfg.dim("Checked:"),
        horizon.searched_attacks.len()
    ));
    lines.push(format!("  {}", cfg.dim("Unmodeled classes (NOT ruled out):")));
    for cls in &horizon.unmodeled_classes {
        lines.push(format!("    {}", cfg.dim(&format!("· {cls}"))));
    }
    lines
}

/// Render a rich (or plain/NO_COLOR-safe) attack forensics & horizon report card
/// with witness deduplication and grouped repair recipes.
pub fn render_attack_report_card(
    title: &str,
    filename: &str,
    source: &str,
    report: &AnalysisReport,
    elapsed_ms: f64,
    cfg: &RenderConfig,
) -> String {
    let dedup = deduplicate_witnesses(&report.witnesses);
    let is_clean = report.witnesses.is_empty() && report.verdict == OvenVerdict::Baked;
    let (status_pill, border_rgb) = if is_clean {
        (cfg.emerald("✓ CLEAN"), (52, 211, 153))
    } else {
        (
            cfg.verdict_badge(report.verdict),
            cfg.verdict_border_rgb(report.verdict),
        )
    };

    let verified_count = report
        .witnesses
        .iter()
        .filter(|w| w.reexecuted_verified)
        .count();
    let heuristic_count = report.witnesses.len().saturating_sub(verified_count);

    let verdict_detail = if is_clean {
        format!("{} · {:.1}ms", report.horizon.verdict_label, elapsed_ms)
    } else {
        let mut parts = vec![format!("{} verified witness(es)", verified_count)];
        if heuristic_count > 0 {
            parts.push(format!("{} heuristic", heuristic_count));
        }
        if dedup.folded_count > 0 {
            parts.push(format!("{} folded", dedup.folded_count));
        }
        parts.push(format!("{:.1}ms", elapsed_ms));
        parts.join(" · ")
    };

    let header = vec![
        format!("{}  {}", cfg.dim("Target "), cfg.bold(filename)),
        format!(
            "{}  {}  {}",
            cfg.dim("Verdict"),
            status_pill,
            cfg.dim(&format!("({verdict_detail})"))
        ),
    ];

    let mut sections = vec![header];

    for (idx, item) in dedup.items.iter().enumerate() {
        let w = item.primary;
        let accent = cfg.verdict_border_rgb(w.diagnostic.verdict_impact);
        let verify_badge = if w.reexecuted_verified {
            cfg.emerald("✓ VERIFIED (re-executed)")
        } else {
            cfg.amber("⚠ HEURISTIC (static)")
        };

        let mut lines = Vec::new();
        lines.push(format!(
            "{} {} · {} `{}` · {}",
            cfg.crimson(&format!("Defect #{} · [{}]", idx + 1, w.attack_id)),
            cfg.bold(&w.attack_class),
            cfg.dim("target"),
            cfg.cyan(&w.target_name),
            verify_badge,
        ));

        lines.extend(wrap_labeled_text(
            &format!("  {} ", cfg.dim("Summary:")),
            11,
            &w.summary,
            106,
        ));

        let mut attack_meta = Vec::new();
        if let Some(goal) = w.goal {
            attack_meta.push(format!("{} {goal}", cfg.dim("Goal:")));
        }
        if let Some(access) = w.access_model {
            attack_meta.push(format!("{} {access}", cfg.dim("Access:")));
        }
        if let Some(q) = w.queries {
            attack_meta.push(format!("{} {q}", cfg.dim("Queries:")));
        }
        if let Some(bytes) = w.data_bytes {
            attack_meta.push(format!("{} {bytes}B", cfg.dim("Data:")));
        }
        if !attack_meta.is_empty() {
            lines.push(format!(
                "  {}",
                attack_meta.join(&format!(" {} ", cfg.dim("·")))
            ));
        }

        let mut facts = vec![format!(
            "{} {}",
            cfg.dim("Code:"),
            cfg.cyan(&w.diagnostic.code)
        )];
        if let Some(sec) = &w.recovered_secret {
            facts.push(format!("{} {}", cfg.dim("Secret:"), cfg.orange(sec)));
        }
        if let Some(adv) = w.observed_advantage {
            if let Some(bound) = w.claimed_bound {
                facts.push(format!(
                    "{} {:.4} {}",
                    cfg.dim("Advantage:"),
                    adv,
                    cfg.dim(&format!("(bound: {bound:.4})"))
                ));
            } else {
                facts.push(format!("{} {:.4}", cfg.dim("Advantage:"), adv));
            }
        }
        lines.push(format!("  {}", facts.join(&format!(" {} ", cfg.dim("·")))));

        let mut meta_facts = Vec::new();
        if let Some(hop) = &w.diagnostic.failing_hop {
            meta_facts.push(format!("{} {hop}", cfg.dim("Hop:")));
        }
        if let Some(cause) = &w.diagnostic.burn_cause {
            meta_facts.push(format!("{} {cause:?}", cfg.dim("Cause:")));
        }
        if !meta_facts.is_empty() {
            lines.push(format!(
                "  {}",
                meta_facts.join(&format!(" {} ", cfg.dim("·")))
            ));
        }

        if !item.also_affected.is_empty() {
            let names: Vec<String> = item
                .also_affected
                .iter()
                .map(|n| cfg.cyan(n))
                .collect();
            lines.push(format!(
                "  {} {} {}",
                cfg.dim("Also affected:"),
                names.join(", "),
                cfg.dim("(folded inverse helper)")
            ));
        }

        if !source.is_empty()
            && (w.diagnostic.primary_span.line > 0
                || w.diagnostic.primary_span.end > w.diagnostic.primary_span.start)
        {
            lines.extend(render_source_snippet(
                filename,
                source,
                w.diagnostic.primary_span,
                &w.attack_id,
                cfg,
                accent,
            ));
        }

        if !w.trace_steps.is_empty() {
            lines.push(format!("  {}", cfg.dim("Trace:")));
            for (si, step) in w.trace_steps.iter().enumerate() {
                let num = format!("{}.", si + 1);
                lines.extend(wrap_labeled_text(
                    &format!("    {} ", cfg.dim(&num)),
                    4 + num.len() + 1,
                    step,
                    106,
                ));
            }
        }

        if !item.has_grouped_repair && !w.repair_recipe.is_empty() {
            lines.push(format!("  {}", cfg.gold("Repair Recipe:")));
            for (ri, tip) in w.repair_recipe.iter().enumerate() {
                let num = format!("{}.", ri + 1);
                lines.extend(wrap_labeled_text(
                    &format!("    {} ", cfg.dim(&num)),
                    4 + num.len() + 1,
                    tip,
                    106,
                ));
            }
        }

        sections.push(lines);
    }

    if !dedup.grouped_repairs.is_empty() {
        let mut rsec = vec![cfg.gold("Grouped Repair Recipe")];
        for (targets, tips) in &dedup.grouped_repairs {
            rsec.extend(wrap_labeled_text(
                &format!("  {} ", cfg.dim("Applies to:")),
                14,
                &targets.join(", "),
                106,
            ));
            for (ri, tip) in tips.iter().enumerate() {
                let num = format!("{}.", ri + 1);
                rsec.extend(wrap_labeled_text(
                    &format!("    {} ", cfg.dim(&num)),
                    4 + num.len() + 1,
                    tip,
                    106,
                ));
            }
        }
        sections.push(rsec);
    }

    let extra_diags: Vec<DiagnosticEnvelope> = report
        .diagnostics
        .iter()
        .filter(|d| {
            !report
                .witnesses
                .iter()
                .any(|w| w.diagnostic.code == d.code && w.diagnostic.message == d.message)
        })
        .cloned()
        .collect();
    if !extra_diags.is_empty() {
        let mut dsec = vec![cfg.bold("Additional Findings")];
        dsec.extend(render_diagnostics(filename, source, &extra_diags, cfg));
        sections.push(dsec);
    }

    sections.push(render_horizon_section(&report.horizon, cfg));

    render_card(
        title,
        &format!("{status_pill} [{elapsed_ms:.0}ms]"),
        &sections,
        cfg,
        Some(border_rgb),
    )
}
