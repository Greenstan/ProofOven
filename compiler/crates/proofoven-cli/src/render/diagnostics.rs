use super::config::RenderConfig;
use super::layout::render_card;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_syntax::{ParseError, Span};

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
    let raw_len = if span.end > span.start && span.start <= source.len() {
        let s = span.start.min(source.len());
        let e = span.end.min(source.len());
        if source.is_char_boundary(s) && source.is_char_boundary(e) && s <= e {
            let slice = &source[s..e];
            slice
                .lines()
                .next()
                .map(|l| l.chars().count())
                .unwrap_or(1)
        } else {
            1
        }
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
