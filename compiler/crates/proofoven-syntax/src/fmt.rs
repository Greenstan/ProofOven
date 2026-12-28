use std::fmt::Write as _;

use crate::ast::ParseError;
use crate::lexer::{tokenize, Token, TokenKind};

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

    let rewritten = rewrite_legacy_scheme_headers(source);
    let normalized = normalize_source(&rewritten);
    Ok(normalized)
}

/// Token/span-based rewrite of legacy `scheme Name(params)?: Bound (+ Bound)*:` headers
/// into `scheme Name(params)? is Bound (+ Bound)*:` (Spec 13 Step 1 / Spec 14 SYN-12).
///
/// Operates exclusively on lexer token spans so comments, string literals, and method
/// syntax (`fn encrypt(...)` vs shorthand `encrypt(...)`) are preserved untouched.
fn rewrite_legacy_scheme_headers(source: &str) -> String {
    let Ok(tokens) = tokenize(source) else {
        return source.to_string();
    };

    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut i = 0usize;

    while i < tokens.len() {
        match &tokens[i].kind {
            TokenKind::LParen => {
                paren_depth += 1;
                i += 1;
                continue;
            }
            TokenKind::RParen => {
                paren_depth = paren_depth.saturating_sub(1);
                i += 1;
                continue;
            }
            TokenKind::LBracket => {
                bracket_depth += 1;
                i += 1;
                continue;
            }
            TokenKind::RBracket => {
                bracket_depth = bracket_depth.saturating_sub(1);
                i += 1;
                continue;
            }
            _ => {}
        }

        if paren_depth == 0
            && bracket_depth == 0
            && matches!(&tokens[i].kind, TokenKind::Ident(s) if s == "scheme")
            && (i == 0 || !matches!(tokens[i - 1].kind, TokenKind::Dot))
        {
            if let Some((prev_idx, colon_idx, first_bound_idx, after_bounds_idx)) =
                match_legacy_scheme_header(&tokens, i)
            {
                let prev_end = tokens[prev_idx].span.end;
                let colon_span = tokens[colon_idx].span;
                let bound_start = tokens[first_bound_idx].span.start;

                if prev_end <= colon_span.start
                    && colon_span.end <= bound_start
                    && bound_start <= source.len()
                {
                    let between = &source[prev_end..bound_start];
                    let only_ws_and_colon = between
                        .bytes()
                        .all(|b| b == b' ' || b == b'\t' || b == b':')
                        && between.bytes().filter(|&b| b == b':').count() == 1;
                    if only_ws_and_colon {
                        edits.push((prev_end, bound_start, " is ".to_string()));
                    } else {
                        let needs_leading_space = colon_span.start > 0
                            && !source.as_bytes()[colon_span.start - 1].is_ascii_whitespace();
                        let needs_trailing_space = colon_span.end < source.len()
                            && !source.as_bytes()[colon_span.end].is_ascii_whitespace();
                        let mut repl = String::with_capacity(4);
                        if needs_leading_space {
                            repl.push(' ');
                        }
                        repl.push_str("is");
                        if needs_trailing_space {
                            repl.push(' ');
                        }
                        edits.push((colon_span.start, colon_span.end, repl));
                    }
                }
                i = after_bounds_idx;
                continue;
            }
        }

        i += 1;
    }

    if edits.is_empty() {
        return source.to_string();
    }

    let mut out = String::with_capacity(source.len() + edits.len() * 4);
    let mut cursor = 0usize;
    for (start, end, repl) in edits {
        if start >= cursor && end <= source.len() {
            out.push_str(&source[cursor..start]);
            out.push_str(&repl);
            cursor = end;
        }
    }
    out.push_str(&source[cursor..]);
    out
}

/// Match `scheme <Name> ('(' ... ')')? ':' <Bound> ('+' <Bound>)* (':' | '{')` starting at `idx`.
/// Returns `(prev_tok_idx, colon_idx, first_bound_idx, body_delim_idx)`.
fn match_legacy_scheme_header(
    tokens: &[Token],
    idx: usize,
) -> Option<(usize, usize, usize, usize)> {
    // Expect `Ident(name)` immediately after `scheme`.
    let name_idx = idx + 1;
    if !matches!(tokens.get(name_idx).map(|t| &t.kind), Some(TokenKind::Ident(_))) {
        return None;
    }

    let mut pos = name_idx + 1;
    let mut prev_idx = name_idx;

    // Optional parameter list `(...)`.
    if matches!(tokens.get(pos).map(|t| &t.kind), Some(TokenKind::LParen)) {
        let mut depth = 0usize;
        while pos < tokens.len() {
            match tokens[pos].kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => {
                    depth -= 1;
                    if depth == 0 {
                        prev_idx = pos;
                        pos += 1;
                        break;
                    }
                }
                TokenKind::Eof => return None,
                _ => {}
            }
            pos += 1;
        }
        if depth != 0 {
            return None;
        }
    }

    // Must see legacy `:` before the kind/bound list.
    if !matches!(tokens.get(pos).map(|t| &t.kind), Some(TokenKind::Colon)) {
        return None;
    }
    let colon_idx = pos;
    pos += 1;

    let first_bound_idx = pos;
    let mut bound_count = 0usize;
    let mut had_parens = false;
    loop {
        if !matches!(tokens.get(pos).map(|t| &t.kind), Some(TokenKind::Ident(_))) {
            return None;
        }
        bound_count += 1;
        pos += 1;
        if matches!(tokens.get(pos).map(|t| &t.kind), Some(TokenKind::LParen)) {
            had_parens = true;
            let mut depth = 0usize;
            while pos < tokens.len() {
                match tokens[pos].kind {
                    TokenKind::LParen => depth += 1,
                    TokenKind::RParen => {
                        depth -= 1;
                        if depth == 0 {
                            pos += 1;
                            break;
                        }
                    }
                    TokenKind::Newline | TokenKind::Eof => return None,
                    _ => {}
                }
                pos += 1;
            }
            if depth != 0 {
                return None;
            }
        }
        if matches!(tokens.get(pos).map(|t| &t.kind), Some(TokenKind::Plus)) {
            pos += 1;
        } else {
            break;
        }
    }

    match tokens.get(pos).map(|t| &t.kind) {
        Some(TokenKind::Colon) => {
            if had_parens && bound_count == 1 {
                if !matches!(
                    tokens.get(pos + 1).map(|t| &t.kind),
                    Some(TokenKind::Newline | TokenKind::Eof)
                ) {
                    return None;
                }
            }
            Some((prev_idx, colon_idx, first_bound_idx, pos))
        }
        Some(TokenKind::LBrace) => {
            if had_parens && bound_count == 1 {
                let is_upper = matches!(
                    tokens.get(first_bound_idx).map(|t| &t.kind),
                    Some(TokenKind::Ident(s))
                        if s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                );
                if !is_upper {
                    return None;
                }
            }
            Some((prev_idx, colon_idx, first_bound_idx, pos))
        }
        _ => None,
    }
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
                let detabbed = normalize_leading_tabs(trimmed_end);
                canonicalize_proto_line(&detabbed)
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

/// Canonicalize `on heal(...)` -> `on_heal(...)` and collapse extra spaces after
/// `cohort` in cohort declarations, without modifying comments or string literals.
fn canonicalize_proto_line(line: &str) -> String {
    let indent_len = line.bytes().take_while(|b| *b == b' ').count();
    let indent = &line[..indent_len];
    let body = &line[indent_len..];

    if body.starts_with("//") {
        return line.to_string();
    }

    // Canonicalize `on <spaces>heal(...)` / `on <spaces>heal:` / `on <spaces>heal if/when ...` -> `on_heal...`
    if let Some(after_on) = body.strip_prefix("on") {
        let ws_len = after_on.bytes().take_while(|b| *b == b' ' || *b == b'\t').count();
        if ws_len > 0 {
            let after_ws = &after_on[ws_len..];
            if let Some(after_heal) = after_ws.strip_prefix("heal") {
                let trimmed_after = after_heal.trim_start_matches([' ', '\t']);
                let valid_suffix = after_heal.starts_with('(')
                    || after_heal.starts_with(':')
                    || after_heal.starts_with('{')
                    || ((after_heal.starts_with(' ') || after_heal.starts_with('\t'))
                        && (trimmed_after.starts_with("if ")
                            || trimmed_after.starts_with("when ")
                            || trimmed_after.starts_with(':')
                            || trimmed_after.starts_with('{')));
                if valid_suffix {
                    return format!("{indent}on_heal{after_heal}");
                }
            }
        }
    }

    // Canonicalize `cohort  Name(...)` / `cohort  Name[...]` -> `cohort Name...`
    if let Some(after_cohort) = body.strip_prefix("cohort") {
        let ws_len = after_cohort
            .bytes()
            .take_while(|b| *b == b' ' || *b == b'\t')
            .count();
        if ws_len > 1 {
            let rest = &after_cohort[ws_len..];
            if rest
                .as_bytes()
                .first()
                .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
            {
                return format!("{indent}cohort {rest}");
            }
        }
    }

    line.to_string()
}
