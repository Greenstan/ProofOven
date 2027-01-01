use super::config::{OutputFormat, RenderConfig};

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


pub(super) fn wrap_labeled_text(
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
