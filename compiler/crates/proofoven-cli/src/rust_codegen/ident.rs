/// Sanitize arbitrary untrusted text (such as a source file path) for interpolation
/// into a single-line Rust `//` comment (`R2-SEC-02`). Strips CR, LF, Unicode line/paragraph
/// separators, ASCII controls, and bidi controls so it can never break out of the comment.
pub(super) fn sanitize_rust_comment_line(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\n' | '\r' | '\u{0085}' | '\u{2028}' | '\u{2029}' => out.push(' '),
            c if (c as u32) < 0x20 || c == '\x7f' => out.push(' '),
            '\u{200E}' | '\u{200F}' | '\u{202A}'..='\u{202E}' | '\u{2066}'..='\u{2069}' => {
                out.push(' ')
            }
            c => out.push(c),
        }
    }
    out
}

fn is_rust_keyword(name: &str) -> bool {
    matches!(
        name,
        // Strict & reserved keywords (all editions incl. 2021/2024)
        "as" | "async"
            | "await"
            | "break"
            | "const"
            | "continue"
            | "crate"
            | "dyn"
            | "else"
            | "enum"
            | "extern"
            | "false"
            | "fn"
            | "for"
            | "if"
            | "impl"
            | "in"
            | "let"
            | "loop"
            | "match"
            | "mod"
            | "move"
            | "mut"
            | "pub"
            | "ref"
            | "return"
            | "self"
            | "Self"
            | "static"
            | "struct"
            | "super"
            | "trait"
            | "true"
            | "type"
            | "unsafe"
            | "use"
            | "where"
            | "while"
            | "abstract"
            | "become"
            | "box"
            | "do"
            | "final"
            | "gen"
            | "macro"
            | "override"
            | "priv"
            | "try"
            | "typeof"
            | "unsized"
            | "virtual"
            | "yield"
            // Weak / special identifiers we also avoid shadowing
            | "union"
            | "safe"
    )
}

/// Sanitize a ProofOven identifier into a valid, keyword-safe Rust identifier that
/// cannot collide with Rust keywords (incl. `self`/`super`/`crate`/`Self`/`unsafe`)
/// or internal `__po_` / `po_user_main` generated symbols (`R2-SEC-02`, `DEEP-AUX-06`).
/// Note: sanitization is NOT strictly injective — non-ASCII/punctuation characters map
/// to `_` (e.g., `a-b` and `a_b` both become `a_b`), leading digits are prefixed with `_`
/// (e.g., `1a` and `_1a` both become `_1a`), and empty/`_` both map to `_po_empty`.
/// Existing `po_kw_` / `__po_` / `__PO_` prefixes are escaped with `po_kw_`.
pub(super) fn mangle_rust_ident(raw: &str) -> String {
    let mut sanitized = String::with_capacity(raw.len());
    for (i, ch) in raw.chars().enumerate() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            if i == 0 && ch.is_ascii_digit() {
                sanitized.push('_');
            }
            sanitized.push(ch);
        } else {
            sanitized.push('_');
        }
    }
    if sanitized.is_empty() || sanitized == "_" {
        return "_po_empty".to_string();
    }
    if sanitized == "po_user_main"
        || sanitized.starts_with("po_kw_")
        || sanitized.starts_with("__po_")
        || sanitized.starts_with("__PO_")
        || is_rust_keyword(&sanitized)
    {
        format!("po_kw_{sanitized}")
    } else {
        sanitized
    }
}

/// Mangle a ProofOven function name, additionally renaming top-level user `fn main`
/// to `po_user_main` so it never collides with the generated entrypoint (`DEEP-AUX-06`).
pub(super) fn mangle_rust_fn_name(raw: &str) -> String {
    if raw == "main" {
        "po_user_main".to_string()
    } else {
        mangle_rust_ident(raw)
    }
}
