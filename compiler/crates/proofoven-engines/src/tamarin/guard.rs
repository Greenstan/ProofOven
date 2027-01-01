pub(super) const CANONICAL_EQUALITY_RESTRICTION_NAME: &str = "Equality";
pub(super) const CANONICAL_EQUALITY_RESTRICTION_FORMULA: &str =
    "All x y #i. Eq(x, y) @ i ==> x = y";
pub(super) const CANONICAL_ONE_KEY_RESTRICTION_NAME: &str = "OneKeyPerAgent";
pub(super) const CANONICAL_ONE_KEY_RESTRICTION_FORMULA: &str =
    "All A #i #j. Reg(A)@i & Reg(A)@j ==> #i = #j";

fn is_canonical_restriction(name: &str, formula: &str) -> bool {
    let trimmed = formula.trim();
    if name == CANONICAL_EQUALITY_RESTRICTION_NAME {
        return trimmed == CANONICAL_EQUALITY_RESTRICTION_FORMULA;
    }
    if name == CANONICAL_ONE_KEY_RESTRICTION_NAME {
        return trimmed == CANONICAL_ONE_KEY_RESTRICTION_FORMULA;
    }
    if let Some(k) = name.strip_prefix("OneShkPerPair_") {
        if !k.is_empty() && k.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            let expected =
                format!("All A B #i #j. RegShk_{k}(A, B)@i & RegShk_{k}(A, B)@j ==> #i = #j");
            return trimmed == expected;
        }
    }
    false
}

/// Static safety validator enforcing Tamarin `#917` defect guard and
/// canonical restriction allowlisting:
/// - Rejects any `last(` call inside any `restriction <name>: "..."` block
///   (quote-aware comment-stripped scan with escaped-quote handling inside
///   restriction formulas so comments or `\"` cannot evade or spoof detection).
/// - Rejects raw `axiom` declarations (deprecated & unverified).
/// - Rejects any `restriction` other than the exact canonical restrictions
///   emitted by this translator (`Equality`, `OneKeyPerAgent`, `OneShkPerPair_<k>`).
pub fn validate_tamarin_model(source: &str) -> Result<(), String> {
    let stripped = strip_spthy_comments(source);
    let bytes = stripped.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;

    while i < len {
        // Skip quoted strings/constants outside `restriction` formulas.
        if bytes[i] == b'"' {
            i = skip_double_quoted(&stripped, i)?;
            continue;
        }
        if bytes[i] == b'\'' {
            i += 1;
            while i < len && bytes[i] != b'\'' {
                i += 1;
            }
            if i < len {
                i += 1;
            }
            continue;
        }
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &stripped[start..i];
            if word == "axiom" {
                return Err("unverified `axiom` declaration forbidden in generated .spthy (use checked restrictions)".to_string());
            }
            if word == "restriction" {
                let mut j = i;
                while j < len && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                let name_start = j;
                while j < len && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                    j += 1;
                }
                let rname = &stripped[name_start..j];
                while j < len && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if rname.is_empty() || j >= len || bytes[j] != b':' {
                    return Err(
                        "Tamarin #917 guard: malformed `restriction` header (expected `restriction <name>: \"...\"`)"
                            .to_string(),
                    );
                }
                j += 1;
                while j < len && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j >= len || bytes[j] != b'"' {
                    return Err("Tamarin #917 guard: malformed `restriction` without quoted formula".to_string());
                }
                let formula_start = j + 1;
                let end_after_quote = skip_double_quoted(&stripped, j)?;
                let formula_end = end_after_quote - 1;
                let formula = &stripped[formula_start..formula_end];
                if contains_last_atom(formula) {
                    return Err(format!(
                        "Tamarin #917 guard: `last(...)` forbidden inside restriction formula `{formula}`"
                    ));
                }
                if !is_canonical_restriction(rname, formula) {
                    return Err(format!(
                        "Tamarin guard: unauthorized restriction `{rname}` forbidden (only canonical generated restrictions allowed)"
                    ));
                }
                i = end_after_quote;
                continue;
            }
        } else {
            i += 1;
        }
    }
    Ok(())
}

fn skip_double_quoted(s: &str, open_idx: usize) -> Result<usize, String> {
    let bytes = s.as_bytes();
    let len = bytes.len();
    let mut i = open_idx + 1;
    while i < len {
        if bytes[i] == b'\\' {
            // Skip escaped character (`\"`, `\\`, etc.).
            i = (i + 2).min(len);
            continue;
        }
        if bytes[i] == b'"' {
            return Ok(i + 1);
        }
        i += 1;
    }
    Err("unterminated double-quoted string in .spthy model".to_string())
}

fn contains_last_atom(formula: &str) -> bool {
    let bytes = formula.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while i < len {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if &formula[start..i] == "last" {
                let mut j = i;
                while j < len && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < len && bytes[j] == b'(' {
                    return true;
                }
            }
        } else {
            i += 1;
        }
    }
    false
}

fn strip_spthy_comments(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    let bytes = input.as_bytes();
    let mut i = 0usize;
    let mut in_dquote = false;
    let mut in_squote = false;
    while i < bytes.len() {
        if in_dquote {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                out.push(bytes[i] as char);
                out.push(bytes[i + 1] as char);
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_dquote = false;
            }
            out.push(bytes[i] as char);
            i += 1;
        } else if in_squote {
            if bytes[i] == b'\'' {
                in_squote = false;
            }
            out.push(bytes[i] as char);
            i += 1;
        } else if bytes[i] == b'"' {
            in_dquote = true;
            out.push('"');
            i += 1;
        } else if bytes[i] == b'\'' {
            in_squote = true;
            out.push('\'');
            i += 1;
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            out.push(' ');
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            out.push(' ');
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            i = (i + 2).min(bytes.len());
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}
