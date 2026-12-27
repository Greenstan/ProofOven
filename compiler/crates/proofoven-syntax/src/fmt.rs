use std::fmt::Write as _;

use crate::ast::ParseError;

/// Format raw bytes as a canonical lowercase `hex"..."` literal.
pub fn format_hex_bytes(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(5 + bytes.len() * 2);
    s.push_str("hex\"");
    for b in bytes {
        let _ = write!(&mut s, "{b:02x}");
    }
    s.push('"');
    s
}

/// Deterministically format an `.oven` source file while preserving all comments,
/// string literals, and relative indentation structure.
///
/// Guarantees:
/// 1. Validates syntax via [`crate::parse`].
/// 2. Idempotent: `format_source(&format_source(s)?) == format_source(s)`.
/// 3. Lossless with respect to comments and AST structure.
pub fn format_source(source: &str) -> Result<String, Vec<ParseError>> {
    // Validate that the input parses cleanly before formatting.
    let _ = crate::parse(source)?;

    let normalized = normalize_source(source);
    Ok(normalized)
}

fn normalize_source(source: &str) -> String {
    if source.is_empty() {
        return String::new();
    }

    let bytes = source.as_bytes();
    let mut lines: Vec<(String, bool)> = Vec::new(); // (line_text, inside_literal_or_comment)
    let mut current = String::new();
    let mut in_string = false;
    let mut block_comment_depth: usize = 0;
    let mut line_started_protected = false;
    let mut i = 0;

    while i < bytes.len() {
        let b = bytes[i];
        if in_string {
            if b == b'\\' && i + 1 < bytes.len() {
                let ch1 = source[i..].chars().next().unwrap();
                current.push(ch1);
                i += ch1.len_utf8();
                let ch2 = source[i..].chars().next().unwrap();
                current.push(ch2);
                i += ch2.len_utf8();
                continue;
            }
            if b == b'"' {
                current.push('"');
                in_string = false;
                i += 1;
                continue;
            }
            if b == b'\r' {
                lines.push((std::mem::take(&mut current), true));
                i += if i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
                    2
                } else {
                    1
                };
                line_started_protected = true;
                continue;
            }
            if b == b'\n' {
                lines.push((std::mem::take(&mut current), true));
                i += 1;
                line_started_protected = true;
                continue;
            }
            let ch = source[i..].chars().next().unwrap();
            current.push(ch);
            i += ch.len_utf8();
            continue;
        }

        if block_comment_depth > 0 {
            if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                current.push_str("/*");
                block_comment_depth += 1;
                i += 2;
                continue;
            }
            if b == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                current.push_str("*/");
                block_comment_depth -= 1;
                i += 2;
                continue;
            }
            if b == b'\r' {
                lines.push((std::mem::take(&mut current), true));
                i += if i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
                    2
                } else {
                    1
                };
                line_started_protected = true;
                continue;
            }
            if b == b'\n' {
                lines.push((std::mem::take(&mut current), true));
                i += 1;
                line_started_protected = true;
                continue;
            }
            let ch = source[i..].chars().next().unwrap();
            current.push(ch);
            i += ch.len_utf8();
            continue;
        }

        // Outside strings and block comments.
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' && bytes[i] != b'\r' {
                let ch = source[i..].chars().next().unwrap();
                current.push(ch);
                i += ch.len_utf8();
            }
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            current.push_str("/*");
            block_comment_depth = 1;
            i += 2;
            continue;
        }
        if b == b'"' {
            current.push('"');
            in_string = true;
            i += 1;
            continue;
        }
        if b == b'\r' {
            lines.push((std::mem::take(&mut current), line_started_protected));
            i += if i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
                2
            } else {
                1
            };
            line_started_protected = false;
            continue;
        }
        if b == b'\n' {
            lines.push((std::mem::take(&mut current), line_started_protected));
            i += 1;
            line_started_protected = false;
            continue;
        }
        let ch = source[i..].chars().next().unwrap();
        current.push(ch);
        i += ch.len_utf8();
    }
    if !current.is_empty() {
        lines.push((current, line_started_protected));
    }

    let mut out = String::with_capacity(source.len() + 1);
    let mut consecutive_blanks = 0usize;
    let mut emitted_any = false;

    for (raw_line, protected) in lines {
        let processed = if protected {
            raw_line
        } else {
            let trimmed_end = raw_line.trim_end_matches([' ', '\t']);
            if trimmed_end.is_empty() {
                String::new()
            } else {
                normalize_leading_tabs(trimmed_end)
            }
        };

        if !protected && processed.is_empty() {
            if !emitted_any {
                continue;
            }
            consecutive_blanks += 1;
            if consecutive_blanks > 1 {
                continue;
            }
            out.push('\n');
            continue;
        }

        consecutive_blanks = 0;
        emitted_any = true;
        out.push_str(&processed);
        out.push('\n');
    }

    // Trim trailing blank lines while keeping a single final newline.
    while out.ends_with("\n\n") {
        out.pop();
    }
    out
}

fn normalize_leading_tabs(line: &str) -> String {
    let mut width = 0usize;
    let mut idx = 0usize;
    let bytes = line.as_bytes();
    while idx < bytes.len() {
        match bytes[idx] {
            b' ' => {
                width += 1;
                idx += 1;
            }
            b'\t' => {
                let step = 4 - (width % 4);
                width += step;
                idx += 1;
            }
            _ => break,
        }
    }
    if !line[..idx].contains('\t') {
        return line.to_string();
    }
    let mut s = String::with_capacity(width + line.len() - idx);
    for _ in 0..width {
        s.push(' ');
    }
    s.push_str(&line[idx..]);
    s
}
