use super::position::is_ident_byte;
use serde_json::{json, Value};

fn byte_to_utf16_col(line: &str, byte_offset: usize) -> usize {
    let clamped = byte_offset.min(line.len());
    line.char_indices()
        .take_while(|&(i, _)| i < clamped)
        .map(|(_, ch)| ch.len_utf16())
        .sum()
}

pub(super) fn collect_inlay_hints(text: &str, start_line: usize, end_line: usize) -> Vec<Value> {
    const SYMBOLS: &[(&str, &str, &str)] = &[
        ("==>", "⇒", "implication (==>)"),
        ("<-$", "←$", "uniform random sample (<-$)"),
        ("->", "→", "send / maps-to (->)"),
        ("<=", "≤", "less than or equal (<=)"),
        (">=", "≥", "greater than or equal (>=)"),
    ];
    const WORDS: &[(&str, &str, &str)] = &[
        ("xor", "⊕", "bitwise XOR (xor)"),
        ("delta", "δ", "delta parameter (δ)"),
        ("lambda", "λ", "security parameter (λ)"),
    ];

    let mut hints = Vec::new();
    let mut in_block_comment = false;

    for (line_idx, line) in text.lines().enumerate() {
        let bytes = line.as_bytes();
        let mut i = 0usize;
        let mut in_str = false;
        let emit_line = line_idx >= start_line && line_idx <= end_line;

        while i < bytes.len() {
            // R2-CMP-09: always step along UTF-8 char boundaries (never `i += 1` inside multibyte chars).
            let Some(ch) = line[i..].chars().next() else {
                break;
            };
            let ch_len = ch.len_utf8();

            if in_block_comment {
                if ch == '*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                    in_block_comment = false;
                    i += 2;
                } else {
                    i += ch_len;
                }
                continue;
            }
            if in_str {
                if ch == '\\' && i + 1 < bytes.len() {
                    let next_len = line[i + 1..].chars().next().map(char::len_utf8).unwrap_or(1);
                    i += 1 + next_len;
                    continue;
                }
                if ch == '"' {
                    in_str = false;
                }
                i += ch_len;
                continue;
            }
            if ch == '"' {
                in_str = true;
                i += 1;
                continue;
            }
            if ch == '/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                break; // skip rest of line comment
            }
            if ch == '/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                in_block_comment = true;
                i += 2;
                continue;
            }

            if !emit_line {
                i += ch_len;
                continue;
            }

            let rest = &line[i..];
            let mut matched = false;
            for (pat, label, tooltip) in SYMBOLS {
                if rest.starts_with(pat) {
                    let end_byte = i + pat.len();
                    let end_col = byte_to_utf16_col(line, end_byte);
                    hints.push(json!({
                        "position": { "line": line_idx, "character": end_col },
                        "label": label,
                        "kind": 2,
                        "tooltip": tooltip,
                        "paddingLeft": false,
                        "paddingRight": true,
                    }));
                    i = end_byte;
                    matched = true;
                    break;
                }
            }
            if matched {
                continue;
            }

            let prev_is_ident = i > 0 && is_ident_byte(bytes[i - 1]);
            if !prev_is_ident {
                for (word, label, tooltip) in WORDS {
                    if rest.starts_with(word) {
                        let end_byte = i + word.len();
                        let next_is_ident =
                            end_byte < bytes.len() && is_ident_byte(bytes[end_byte]);
                        if !next_is_ident {
                            let end_col = byte_to_utf16_col(line, end_byte);
                            hints.push(json!({
                                "position": { "line": line_idx, "character": end_col },
                                "label": label,
                                "kind": 2,
                                "tooltip": tooltip,
                                "paddingLeft": false,
                                "paddingRight": true,
                            }));
                            i = end_byte;
                            matched = true;
                            break;
                        }
                    }
                }
            }
            if !matched {
                i += ch_len;
            }
        }
    }
    hints
}

pub(super) fn collect_code_lenses(uri: &str, text: &str) -> Vec<Value> {
    let mut lenses = Vec::new();
    for (line_idx, line) in text.lines().enumerate() {
        let trimmed_start = line.len() - line.trim_start().len();
        let trimmed = &line[trimmed_start..];
        if trimmed.starts_with("//") {
            continue;
        }
        let rest_opt = trimmed
            .strip_prefix("theorem ")
            .or_else(|| trimmed.strip_prefix("lemma "));
        if let Some(rest) = rest_opt {
            let name_offset_in_trimmed = trimmed.len() - rest.len();
            let rest_trimmed = rest.trim_start();
            let leading_ws = rest.len() - rest_trimmed.len();
            let name_len = rest_trimmed
                .bytes()
                .take_while(|b| is_ident_byte(*b))
                .count();
            if name_len > 0 {
                let name = &rest_trimmed[..name_len];
                let start_byte = trimmed_start + name_offset_in_trimmed + leading_ws;
                let end_byte = start_byte + name_len;
                let start_char = byte_to_utf16_col(line, start_byte);
                let end_char = byte_to_utf16_col(line, end_byte);
                lenses.push(json!({
                    "range": {
                        "start": { "line": line_idx, "character": start_char },
                        "end": { "line": line_idx, "character": end_char },
                    },
                    "command": {
                        "title": format!("▶ Bake Theorem ({name})"),
                        "command": "proofoven.bakeTheorem",
                        "arguments": [uri, name],
                    }
                }));
            }
        }
    }
    lenses
}
