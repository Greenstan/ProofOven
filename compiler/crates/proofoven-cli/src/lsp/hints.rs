use super::position::is_ident_byte;
use serde_json::{json, Value};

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
    for (line_idx, line) in text.lines().enumerate() {
        if line_idx < start_line || line_idx > end_line {
            continue;
        }
        let bytes = line.as_bytes();
        let mut i = 0usize;
        let mut in_str = false;
        while i < bytes.len() {
            let b = bytes[i];
            if in_str {
                if b == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if b == b'"' {
                    in_str = false;
                }
                i += 1;
                continue;
            }
            if b == b'"' {
                in_str = true;
                i += 1;
                continue;
            }
            if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                break; // skip rest of line comment
            }

            let rest = &line[i..];
            let mut matched = false;
            for (pat, label, tooltip) in SYMBOLS {
                if rest.starts_with(pat) {
                    let end_col = i + pat.len();
                    hints.push(json!({
                        "position": { "line": line_idx, "character": end_col },
                        "label": label,
                        "kind": 2,
                        "tooltip": tooltip,
                        "paddingLeft": false,
                        "paddingRight": true,
                    }));
                    i = end_col;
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
                        let end_col = i + word.len();
                        let next_is_ident = end_col < bytes.len() && is_ident_byte(bytes[end_col]);
                        if !next_is_ident {
                            hints.push(json!({
                                "position": { "line": line_idx, "character": end_col },
                                "label": label,
                                "kind": 2,
                                "tooltip": tooltip,
                                "paddingLeft": false,
                                "paddingRight": true,
                            }));
                            i = end_col;
                            matched = true;
                            break;
                        }
                    }
                }
            }
            if !matched {
                i += 1;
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
                let start_char = trimmed_start + name_offset_in_trimmed + leading_ws;
                let end_char = start_char + name_len;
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
