//! Lean 4 lexical stripping helpers for comments, strings, raw strings, char literals,
//! guillemet-escaped identifiers, attributes, and declaration modifiers.

/// Strip Lean 4 line comments (`--`), nested block comments (`/- ... -/`), string literals
/// (`"..."`, interpolated `s!"..."`), raw string literals (`r"..."`, `r#"..."#`, `r##"..."##`, ...),
/// and char literals (`'...'`, including `'"'` and `'\\''`) so lexical scans for
/// `sorry`, `axiom`, and `theorem` do not trigger inside prose and cannot be blinded by `'"'`.
pub fn strip_comments_and_strings(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;

    while i < bytes.len() {
        if block_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
                out.push(' ');
            } else {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }

        // W1-P2-15: Recognize Lean 4 guillemet-escaped identifiers (`«...»`, UTF-8 `\u{00ab}`..`\u{00bb}`)
        // as atomic identifier tokens BEFORE checking `--`, `/-`, `"`, or `'`, so identifiers
        // like `def «/-» : Nat := 0` can never blind the lexer by opening a fake comment or string.
        if src[i..].starts_with('«') {
            out.push('«');
            i += '«'.len_utf8();
            while i < bytes.len() {
                let Some(ch) = src[i..].chars().next() else {
                    break;
                };
                out.push(ch);
                i += ch.len_utf8();
                if ch == '»' {
                    break;
                }
            }
            continue;
        }

        if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }

        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            i += 2;
            continue;
        }

        // Lean 4 raw string literals (`r"..."`, `r#"..."#`, `r##"..."##`, etc.): must be handled
        // before bare `"` so `def s := r"\"` or `def s := r#"""#` can never blind the scanner.
        if bytes[i] == b'r' {
            let prev_is_ident = out
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '\'' || c == '»');
            if !prev_is_ident {
                if let Some(after) = skip_lean_raw_string_literal(src, i, &mut out) {
                    i = after;
                    out.push(' ');
                    continue;
                }
            }
        }

        if bytes[i] == b'"' {
            // RT4-W1-01: Detect Lean 4 interpolated strings (`s!"..."`, `m!"..."`, etc.):
            // inside `!"..."`, `{ ... }` switches back to Lean code (which may contain char
            // literals like `'"'`, raw strings like `r"\"`, nested strings, comments, or nested
            // `{ ... }`), so a raw quote scanner must NEVER terminate the string early.
            let is_interp = i > 0 && bytes[i - 1] == b'!';
            i = skip_lean_string_literal(src, i, is_interp, &mut out);
            out.push(' ');
            continue;
        }

        // AUD-LEAN-01: Recognize Lean 4 character literals (`'"'`, `'\\''`, `'a'`, `'\\x22'`, `'\\u0022'`)
        // without opening a string literal; distinguish from identifier prime (`x'`) via previous char.
        if bytes[i] == b'\'' {
            let prev_is_ident = out
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '\'' || c == '»');
            if !prev_is_ident {
                if let Some(after) = skip_lean_char_literal(src, i) {
                    i = after;
                    out.push(' ');
                    continue;
                }
            }
        }

        let Some(ch) = src[i..].chars().next() else {
            break;
        };
        out.push(ch);
        i += ch.len_utf8();
    }

    out
}

/// Skip a Lean 4 raw string literal `r#*"..."#*` (including 0-hash `r"..."` with zero backslash
/// escaping, e.g. `r"\"`) starting at `start` (pointing at `r`), returning the byte offset
/// immediately after the closing `"#*` if matched.
fn skip_lean_raw_string_literal(src: &str, start: usize, out: &mut String) -> Option<usize> {
    let bytes = src.as_bytes();
    if bytes.get(start) != Some(&b'r') {
        return None;
    }
    let mut i = start + 1;
    let mut hashes = 0usize;
    while bytes.get(i) == Some(&b'#') {
        hashes += 1;
        i += 1;
    }
    if bytes.get(i) != Some(&b'"') {
        return None;
    }
    i += 1; // past opening '"'
    while i < bytes.len() {
        if bytes[i] == b'"' {
            let mut h = 0usize;
            while h < hashes && bytes.get(i + 1 + h) == Some(&b'#') {
                h += 1;
            }
            if h == hashes {
                return Some(i + 1 + hashes);
            }
        }
        if bytes[i] == b'\n' {
            out.push('\n');
        }
        i += 1;
    }
    Some(bytes.len())
}

/// Skip a Lean 4 string literal starting at `start` (pointing at `"`).
/// When `is_interp` is true (`s!"..."`, `m!"..."`), balanced `{ ... }` interpolations are
/// parsed as Lean code (respecting char literals `'"'`, nested strings, guillemets, and
/// comments) so `s!"{'"'}"` can NEVER blind the lexer (`RT4-W1-01`).
fn skip_lean_string_literal(src: &str, start: usize, is_interp: bool, out: &mut String) -> usize {
    let bytes = src.as_bytes();
    let mut i = start + 1;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'\n' {
                out.push('\n');
            }
            i += 2;
        } else if bytes[i] == b'"' {
            return i + 1;
        } else if is_interp && bytes[i] == b'{' {
            // Skip balanced `{ ... }` Lean interpolation block
            i += 1;
            let mut brace_depth = 1usize;
            while i < bytes.len() && brace_depth > 0 {
                if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
                    while i < bytes.len() && bytes[i] != b'\n' {
                        i += 1;
                    }
                } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                    let mut bd = 1usize;
                    i += 2;
                    while i < bytes.len() && bd > 0 {
                        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                            bd += 1;
                            i += 2;
                        } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                            bd -= 1;
                            i += 2;
                        } else {
                            if bytes[i] == b'\n' {
                                out.push('\n');
                            }
                            i += 1;
                        }
                    }
                } else if bytes[i] == b'r' {
                    let prev_is_ident = i > 0
                        && src[..i]
                            .chars()
                            .next_back()
                            .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '\'' || c == '»');
                    if !prev_is_ident {
                        if let Some(after) = skip_lean_raw_string_literal(src, i, out) {
                            i = after;
                            continue;
                        }
                    }
                    i += 1;
                } else if bytes[i] == b'"' {
                    let nested_interp = i > 0 && bytes[i - 1] == b'!';
                    i = skip_lean_string_literal(src, i, nested_interp, out);
                } else if bytes[i] == b'\'' {
                    let prev_is_ident = i > 0
                        && src[..i]
                            .chars()
                            .next_back()
                            .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '\'' || c == '»');
                    if !prev_is_ident {
                        if let Some(after) = skip_lean_char_literal(src, i) {
                            i = after;
                            continue;
                        }
                    }
                    i += 1;
                } else if src[i..].starts_with('\u{00ab}') {
                    i += '\u{00ab}'.len_utf8();
                    while i < bytes.len() {
                        if src[i..].starts_with('\u{00bb}') {
                            i += '\u{00bb}'.len_utf8();
                            break;
                        }
                        let Some(ch) = src[i..].chars().next() else {
                            break;
                        };
                        if ch == '\n' {
                            out.push('\n');
                        }
                        i += ch.len_utf8();
                    }
                } else if bytes[i] == b'{' {
                    brace_depth += 1;
                    i += 1;
                } else if bytes[i] == b'}' {
                    brace_depth -= 1;
                    i += 1;
                } else {
                    if bytes[i] == b'\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
        } else {
            if bytes[i] == b'\n' {
                out.push('\n');
            }
            i += 1;
        }
    }
    i
}

/// If `src[start..]` starts a Lean 4 character literal (`'c'`, `'\\n'`, `'\\''`, `'\\xHH'`, `'\\uHHHH'`),
/// return the byte offset immediately after the closing `'`.
fn skip_lean_char_literal(src: &str, start: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    if bytes.get(start) != Some(&b'\'') {
        return None;
    }
    let next_idx = start + 1;
    let first = *bytes.get(next_idx)?;
    if first == b'\'' || first == b'\n' || first == b'\r' {
        return None;
    }
    if first == b'\\' {
        let esc = *bytes.get(next_idx + 1)?;
        let close_pos = match esc {
            b'x' => next_idx + 4,
            b'u' => next_idx + 6,
            _ => next_idx + 2,
        };
        if bytes.get(close_pos) == Some(&b'\'') {
            return Some(close_pos + 1);
        }
        return None;
    }
    let ch = src[next_idx..].chars().next()?;
    let close_pos = next_idx + ch.len_utf8();
    if bytes.get(close_pos) == Some(&b'\'') {
        return Some(close_pos + 1);
    }
    None
}

/// Strip leading Lean 4 `@[...]` attribute blocks (including arbitrary whitespace, commas,
/// nested brackets, and multiple consecutive attributes) from a line, returning the remaining slice.
fn strip_leading_lean_attrs(mut s: &str) -> &str {
    loop {
        let trimmed = s.trim_start();
        if !trimmed.starts_with("@[") {
            return trimmed;
        }
        let bytes = trimmed.as_bytes();
        let mut depth = 0usize;
        let mut i = 1usize; // at '['
        let mut closed = None;
        while i < bytes.len() {
            match bytes[i] {
                b'[' => depth += 1,
                b']' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        closed = Some(i + 1);
                        break;
                    }
                }
                _ => {}
            }
            i += 1;
        }
        match closed {
            Some(end) => s = &trimmed[end..],
            None => return trimmed,
        }
    }
}

/// Skip leading declaration modifiers (`private`, `protected`, `noncomputable`, `unsafe`,
/// `partial`, `scoped`, `local`, and any interleaved `@[...]` attribute blocks).
/// Returns `(remaining_str, saw_private)`.
pub(crate) fn strip_decl_modifiers(mut s: &str) -> (&str, bool) {
    let mut saw_private = false;
    loop {
        s = strip_leading_lean_attrs(s);
        let mut matched_kw = false;
        for kw in [
            "private",
            "protected",
            "noncomputable",
            "unsafe",
            "partial",
            "scoped",
            "local",
        ] {
            if let Some(rest) = s.strip_prefix(kw) {
                let boundary = rest
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_whitespace() || c == '@');
                if boundary {
                    if kw == "private" {
                        saw_private = true;
                    }
                    s = rest.trim_start();
                    matched_kw = true;
                    break;
                }
            }
        }
        if !matched_kw {
            return (s, saw_private);
        }
    }
}

pub(crate) fn is_ident_char(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_' || ch == '.' || ch == '\'' || ch == '«' || ch == '»'
}
