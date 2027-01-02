use proofoven_syntax::Span;
use serde_json::{json, Value};

pub(super) fn offset_to_lsp_pos(source: &str, offset: usize) -> (usize, usize) {
    let clamped = offset.min(source.len());
    let mut line = 0usize;
    let mut utf16_col = 0usize;
    for (byte_idx, ch) in source.char_indices() {
        if byte_idx >= clamped {
            break;
        }
        if ch == '\n' {
            line += 1;
            utf16_col = 0;
        } else {
            utf16_col += ch.len_utf16();
        }
    }
    (line, utf16_col)
}

pub(super) fn lsp_pos_to_offset(source: &str, target_line: usize, target_char: usize) -> Option<usize> {
    let mut line = 0usize;
    let mut utf16_col = 0usize;
    for (byte_idx, ch) in source.char_indices() {
        if line == target_line && utf16_col >= target_char {
            return Some(byte_idx);
        }
        if ch == '\n' {
            if line == target_line {
                return Some(byte_idx);
            }
            line += 1;
            utf16_col = 0;
        } else {
            utf16_col += ch.len_utf16();
        }
    }
    if line == target_line {
        Some(source.len())
    } else {
        None
    }
}

pub(super) fn utf16_col_to_byte_offset(line: &str, target_utf16: usize) -> Option<usize> {
    let mut col = 0usize;
    for (byte_idx, ch) in line.char_indices() {
        if col >= target_utf16 {
            return Some(byte_idx);
        }
        col += ch.len_utf16();
    }
    if target_utf16 <= col {
        Some(line.len())
    } else {
        None
    }
}

pub(super) fn span_to_lsp_bounds(source: &str, span: Span) -> ((usize, usize), (usize, usize)) {
    if span.end > span.start || (span.start > 0 && span.start <= source.len()) {
        let start_off = span.start.min(source.len());
        let end_off = span.end.max(start_off).min(source.len());
        let start = offset_to_lsp_pos(source, start_off);
        let mut end = offset_to_lsp_pos(source, end_off);
        if end < start {
            end = start;
        }
        return (start, end);
    }
    if span.line > 0 {
        let start_line = span.line.saturating_sub(1);
        let start_col = span.col.saturating_sub(1);
        let width = span.end.saturating_sub(span.start).max(1);
        return ((start_line, start_col), (start_line, start_col + width));
    }
    ((0, 0), (0, 0))
}

pub(super) fn bounds_to_range_json(start: (usize, usize), end: (usize, usize)) -> Value {
    json!({
        "start": { "line": start.0, "character": start.1 },
        "end":   { "line": end.0, "character": end.1 },
    })
}

pub(super) fn span_to_lsp_range(source: &str, span: Span) -> Value {
    let (start, end) = span_to_lsp_bounds(source, span);
    bounds_to_range_json(start, end)
}

pub(super) fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

pub(super) fn qualified_ident_at_position(
    text: &str,
    line: usize,
    character: usize,
) -> Option<(Option<String>, String)> {
    let target_line = text.lines().nth(line)?;
    let bytes = target_line.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    // R2-CMP-10: convert LSP UTF-16 character column to a UTF-8 byte index first.
    let mut idx = utf16_col_to_byte_offset(target_line, character)
        .unwrap_or_else(|| bytes.len().saturating_sub(1));
    if idx >= bytes.len() {
        idx = bytes.len().saturating_sub(1);
    }
    while idx > 0 && !target_line.is_char_boundary(idx) {
        idx -= 1;
    }
    if !is_ident_byte(bytes[idx]) {
        if idx > 0 && is_ident_byte(bytes[idx - 1]) {
            idx -= 1;
        } else {
            return None;
        }
    }
    let mut start = idx;
    while start > 0 && is_ident_byte(bytes[start - 1]) {
        start -= 1;
    }
    let mut end = idx + 1;
    while end < bytes.len() && is_ident_byte(bytes[end]) {
        end += 1;
    }
    let ident = target_line.get(start..end)?.to_string();

    let qualifier = if start >= 2 && bytes[start - 1] == b'.' && is_ident_byte(bytes[start - 2]) {
        let mut q_start = start - 2;
        while q_start > 0 && is_ident_byte(bytes[q_start - 1]) {
            q_start -= 1;
        }
        target_line.get(q_start..start - 1).map(str::to_string)
    } else {
        None
    };

    Some((qualifier, ident))
}

fn find_name_in_slice(slice: &str, name: &str) -> Option<usize> {
    if name.is_empty() {
        return None;
    }
    // Skip leading `@attr` lines so selectionRange lands on the declaration name itself.
    let mut scan_start = 0usize;
    while scan_start < slice.len() {
        let rest = &slice[scan_start..];
        let trimmed = rest.trim_start_matches([' ', '\t']);
        if trimmed.starts_with('@') {
            if let Some(nl) = rest.find('\n') {
                scan_start += nl + 1;
                continue;
            }
        }
        break;
    }

    let search = &slice[scan_start..];
    let bytes = search.as_bytes();
    let is_ident_name = name.bytes().all(is_ident_byte);
    if is_ident_name {
        let mut from = 0usize;
        while let Some(rel) = search[from..].find(name) {
            let pos = from + rel;
            let end = pos + name.len();
            let prev_ok = pos == 0 || !is_ident_byte(bytes[pos - 1]);
            let next_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
            if prev_ok && next_ok {
                return Some(scan_start + pos);
            }
            from = pos + 1;
        }
    }
    search.find(name).map(|pos| scan_start + pos)
}

pub(super) fn selection_bounds_for_name(
    source: &str,
    span: Span,
    name: &str,
    range_start: (usize, usize),
    range_end: (usize, usize),
) -> ((usize, usize), (usize, usize)) {
    let start_off = span.start.min(source.len());
    let end_off = span.end.max(start_off).min(source.len());
    if let Some(slice) = source.get(start_off..end_off)
        && let Some(rel) = find_name_in_slice(slice, name)
    {
        let abs_start = start_off + rel;
        let abs_end = (abs_start + name.len()).min(end_off);
        let sel_start = offset_to_lsp_pos(source, abs_start);
        let sel_end = offset_to_lsp_pos(source, abs_end);
        if sel_start >= range_start && sel_end <= range_end && sel_start <= sel_end {
            return (sel_start, sel_end);
        }
    }
    let fallback_end = if range_end.0 == range_start.0 {
        range_end
    } else {
        range_start
    };
    (range_start, fallback_end)
}

fn line_start_of(source: &str, offset: usize) -> usize {
    source[..offset.min(source.len())]
        .rfind('\n')
        .map(|i| i + 1)
        .unwrap_or(0)
}

/// Computes the exact byte range `[effective_start, effective_end)` and leading indentation
/// of a top-level declaration, trimming trailing blank lines, partial dedent indentation,
/// and outer-indented comments that the lexer's `Dedent` span may have absorbed.
pub(super) fn decl_effective_byte_range(source: &str, span: Span) -> (usize, usize, String) {
    let start_off = span.start.min(source.len());
    let raw_end = span.end.max(start_off).min(source.len());
    let line_start = line_start_of(source, start_off);
    let prefix = &source[line_start..start_off];
    let (effective_start, base_indent) = if prefix.bytes().all(|b| b == b' ' || b == b'\t') {
        (line_start, prefix.to_string())
    } else {
        (start_off, String::new())
    };

    let mut end = raw_end;
    while end > start_off {
        if source.as_bytes()[end - 1] == b'\n' {
            end -= 1;
            if end > start_off && source.as_bytes()[end - 1] == b'\r' {
                end -= 1;
            }
            continue;
        }
        let last_line_start = source[effective_start..end]
            .rfind('\n')
            .map(|i| effective_start + i + 1)
            .unwrap_or(effective_start);
        if last_line_start <= line_start {
            break;
        }
        let line_text = &source[last_line_start..end];
        let trimmed = line_text.trim();
        let indent_len = line_text.len() - line_text.trim_start_matches([' ', '\t']).len();
        let is_outer_comment = indent_len <= base_indent.len()
            && (trimmed.starts_with("//")
                || (trimmed.starts_with("/*") && trimmed.ends_with("*/")));
        if trimmed.is_empty() || is_outer_comment {
            end = last_line_start;
        } else {
            break;
        }
    }
    while end > start_off && source.as_bytes()[end - 1] == b'\r' {
        end -= 1;
    }

    (effective_start, end, base_indent)
}

pub(super) fn trim_blank_edge_lines(slice: &str) -> Option<&str> {
    let mut start = 0usize;
    let mut found_start = false;
    let mut pos = 0usize;
    for raw_line in slice.split_inclusive('\n') {
        if !raw_line.trim().is_empty() {
            start = pos;
            found_start = true;
            break;
        }
        pos += raw_line.len();
    }
    if !found_start {
        return None;
    }

    let mut end = slice.len();
    while end > start {
        if slice.as_bytes()[end - 1] == b'\n' {
            end -= 1;
            if end > start && slice.as_bytes()[end - 1] == b'\r' {
                end -= 1;
            }
            continue;
        }
        let line_start = slice[start..end]
            .rfind('\n')
            .map(|i| start + i + 1)
            .unwrap_or(start);
        if slice[line_start..end].trim().is_empty() {
            end = line_start;
        } else {
            break;
        }
    }
    if end > start {
        Some(&slice[start..end])
    } else {
        None
    }
}
