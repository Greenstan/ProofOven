/// Static safety validator enforcing ProVerif defect guard P4: rejects any
/// standalone `axiom` keyword token anywhere in a `.pv` file (outside nested
/// `(* ... *)` comments and double-quoted string literals).
pub fn validate_proverif_model(source: &str) -> Result<(), String> {
    let stripped = strip_pv_comments(source);
    let bytes = stripped.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while i < len {
        if bytes[i] == b'"' {
            i += 1;
            while i < len {
                if bytes[i] == b'\\' {
                    i = (i + 2).min(len);
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if &stripped[start..i] == "axiom" {
                return Err("ProVerif guard P4: unverified `axiom` declaration forbidden".to_string());
            }
        } else {
            i += 1;
        }
    }
    Ok(())
}

fn strip_pv_comments(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    let bytes = input.as_bytes();
    let mut i = 0usize;
    let mut depth = 0usize;
    let mut in_dquote = false;
    while i < bytes.len() {
        if depth == 0 && in_dquote {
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
        } else if depth == 0 && bytes[i] == b'"' {
            in_dquote = true;
            out.push('"');
            i += 1;
        } else if i + 1 < bytes.len() && bytes[i] == b'(' && bytes[i + 1] == b'*' {
            if depth == 0 {
                // Replace comment with a separator space so adjacent tokens never fuse.
                out.push(' ');
            }
            depth += 1;
            i += 2;
        } else if depth > 0 && i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b')' {
            depth -= 1;
            i += 2;
        } else if depth == 0 {
            out.push(bytes[i] as char);
            i += 1;
        } else {
            if bytes[i] == b'\n' {
                out.push('\n');
            }
            i += 1;
        }
    }
    out
}
