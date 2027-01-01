use super::model::ThreatParseError;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum TopToken {
    Word(String),
    Call { name: String, inner: String },
    Paren(String),
    Label(String),
    Comma,
}

pub(super) fn tokenize_top_level(input: &str) -> Result<Vec<TopToken>, ThreatParseError> {
    let bytes = input.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut tokens = Vec::new();

    while i < len {
        // Skip ASCII whitespace.
        if bytes[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }

        if bytes[i] == b',' {
            tokens.push(TopToken::Comma);
            i += 1;
            continue;
        }

        if bytes[i] == b'(' {
            let (inner, next) = read_balanced_parens(input, i)?;
            tokens.push(TopToken::Paren(inner.to_string()));
            i = next;
            continue;
        }

        if bytes[i] == b')' {
            return Err(ThreatParseError::new("unmatched ')' in threat clause"));
        }

        if bytes[i] == b'"' {
            return Err(ThreatParseError::new(
                "unexpected quoted string in threat clause; prefix free-form labels with 'label \"...\"'",
            ));
        }

        if is_word_char(bytes[i]) {
            let start = i;
            while i < len && is_word_char(bytes[i]) {
                i += 1;
            }
            let word = &input[start..i];

            // Handle `label "..."` explicit free-form label.
            if word.eq_ignore_ascii_case("label") {
                let mut j = i;
                while j < len && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j >= len || bytes[j] != b'"' {
                    return Err(ThreatParseError {
                        message: "expected quoted string after 'label' (e.g. label \"custom note\")"
                            .to_string(),
                        bad_token: Some("label".to_string()),
                        suggestion: Some("label \"...\"".to_string()),
                    });
                }
                let (s, next) = read_quoted_string(input, j)?;
                tokens.push(TopToken::Label(s));
                i = next;
                continue;
            }

            // Handle `<Name>(...)` call syntax (allowing whitespace ONLY for known idealized model
            // names if directly attached, or immediately attached `(` for any call).
            if i < len && bytes[i] == b'(' {
                let (inner, next) = read_balanced_parens(input, i)?;
                tokens.push(TopToken::Call {
                    name: word.to_string(),
                    inner: inner.to_string(),
                });
                i = next;
                continue;
            }

            tokens.push(TopToken::Word(word.to_string()));
            continue;
        }

        // Unexpected character at top level.
        let ch = input[i..].chars().next().unwrap_or('?');
        return Err(ThreatParseError {
            message: format!("unexpected character '{ch}' in threat clause"),
            bad_token: Some(ch.to_string()),
            suggestion: None,
        });
    }

    Ok(tokens)
}

fn is_word_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
}

fn read_balanced_parens(input: &str, open_idx: usize) -> Result<(&str, usize), ThreatParseError> {
    let bytes = input.as_bytes();
    let len = bytes.len();
    debug_assert_eq!(bytes[open_idx], b'(');
    let mut depth = 1usize;
    let mut j = open_idx + 1;
    let mut in_quotes = false;
    while j < len && depth > 0 {
        let b = bytes[j];
        if in_quotes {
            if b == b'\\' && j + 1 < len {
                j += 2;
                continue;
            }
            if b == b'"' {
                in_quotes = false;
            }
            j += 1;
            continue;
        }
        match b {
            b'"' => {
                in_quotes = true;
                j += 1;
            }
            b'(' => {
                depth += 1;
                j += 1;
            }
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Ok((&input[open_idx + 1..j], j + 1));
                }
                j += 1;
            }
            _ => j += 1,
        }
    }
    Err(ThreatParseError::new("unclosed '(' in threat clause"))
}

fn read_quoted_string(input: &str, open_idx: usize) -> Result<(String, usize), ThreatParseError> {
    let bytes = input.as_bytes();
    let len = bytes.len();
    debug_assert_eq!(bytes[open_idx], b'"');
    let mut out = String::new();
    let mut i = open_idx + 1;
    while i < len {
        let b = bytes[i];
        if b == b'\\' {
            if i + 1 >= len {
                return Err(ThreatParseError::new(
                    "unterminated escape sequence in threat label",
                ));
            }
            let esc = bytes[i + 1];
            match esc {
                b'"' => out.push('"'),
                b'\\' => out.push('\\'),
                b'n' => out.push('\n'),
                b't' => out.push('\t'),
                other => out.push(other as char),
            }
            i += 2;
            continue;
        }
        if b == b'"' {
            return Ok((out, i + 1));
        }
        let Some(ch) = input[i..].chars().next() else {
            break;
        };
        out.push(ch);
        i += ch.len_utf8();
    }
    Err(ThreatParseError::new(
        "unterminated quoted string in threat label",
    ))
}

pub(super) fn split_top_level_commas(input: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut depth = 0usize;
    let mut in_quotes = false;
    let bytes = input.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_quotes {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_quotes = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => in_quotes = true,
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = depth.saturating_sub(1),
            b',' if depth == 0 => {
                parts.push(&input[start..i]);
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    parts.push(&input[start..]);
    parts
}
