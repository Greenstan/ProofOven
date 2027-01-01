use crate::runner::{
    find_lake, path_with_lake_dir, run_lake_env_lean_stdin, validate_lean_root,
};
use crate::AxiomAuditReport;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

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
fn strip_decl_modifiers(mut s: &str) -> (&str, bool) {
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

fn is_ident_char(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_' || ch == '.' || ch == '\'' || ch == '«' || ch == '»'
}

/// Returns `true` if `lean_source` contains a bare `sorry` token outside comments and strings.
pub fn contains_sorry_token(lean_source: &str) -> bool {
    let cleaned = strip_comments_and_strings(lean_source);
    let mut tok = String::new();
    for ch in cleaned.chars() {
        if ch.is_alphanumeric() || ch == '_' || ch == '\'' {
            tok.push(ch);
        } else {
            if tok == "sorry" || tok == "admit" {
                return true;
            }
            tok.clear();
        }
    }
    tok == "sorry" || tok == "admit"
}

/// Extract rule IDs from `theorem <id>_sound` declarations in `RewriteSoundness.lean`
/// along with whether any forbidden `sorry`/`admit` token appeared.
pub fn extract_soundness_theorems(lean_source: &str) -> (BTreeSet<String>, bool) {
    let has_sorry = contains_sorry_token(lean_source);
    let cleaned = strip_comments_and_strings(lean_source);
    let mut ids = BTreeSet::new();

    for line in cleaned.lines() {
        let trimmed = line.trim();
        let tokens: Vec<&str> = trimmed.split_whitespace().collect();
        for win in tokens.windows(2) {
            if win[0] == "theorem" {
                let raw_name = win[1]
                    .chars()
                    .take_while(|&c| is_ident_char(c))
                    .collect::<String>();
                let leaf = raw_name.rsplit('.').next().unwrap_or(&raw_name);
                if let Some(id) = leaf.strip_suffix("_sound") {
                    if !id.is_empty() {
                        ids.insert(id.to_string());
                    }
                }
            }
        }
    }

    (ids, has_sorry)
}

/// Compute the 1-to-1 bijection diff between Rust rule IDs and Lean soundness theorem IDs.
pub fn compute_bijection(
    rust_ids: &BTreeSet<String>,
    lean_ids: &BTreeSet<String>,
) -> (bool, Vec<String>, Vec<String>) {
    let missing: Vec<String> = rust_ids.difference(lean_ids).cloned().collect();
    let extra: Vec<String> = lean_ids.difference(rust_ids).cloned().collect();
    let ok = missing.is_empty() && extra.is_empty();
    (ok, missing, extra)
}

/// Extract fully qualified theorem names from a Lean 4 file by tracking `namespace`,
/// `section`, and `mutual` / `end` scopes accurately.
pub fn extract_qualified_theorems(lean_source: &str) -> Vec<String> {
    enum Scope {
        Namespace(String),
        Section(Option<String>),
        Mutual,
    }

    let cleaned = strip_comments_and_strings(lean_source);
    let mut scopes: Vec<Scope> = Vec::new();
    let mut theorems = Vec::new();

    for line in cleaned.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let tokens: Vec<&str> = trimmed.split_whitespace().collect();
        if tokens.first() == Some(&"namespace") {
            if let Some(name) = tokens.get(1) {
                let clean = name.chars().take_while(|&c| is_ident_char(c)).collect::<String>();
                if !clean.is_empty() {
                    scopes.push(Scope::Namespace(clean));
                }
            }
            continue;
        }
        if tokens.first() == Some(&"section") {
            let name = tokens
                .get(1)
                .map(|n| n.chars().take_while(|&c| is_ident_char(c)).collect::<String>())
                .filter(|s| !s.is_empty());
            scopes.push(Scope::Section(name));
            continue;
        }
        if tokens.first() == Some(&"mutual") {
            scopes.push(Scope::Mutual);
            continue;
        }
        if tokens.first() == Some(&"end") {
            if let Some(name) = tokens.get(1) {
                let clean = name.chars().take_while(|&c| is_ident_char(c)).collect::<String>();
                if let Some(top) = scopes.last() {
                    let matches_top = match top {
                        Scope::Namespace(ns) => {
                            ns == &clean || (clean.contains('.') && ns.ends_with(&clean))
                        }
                        Scope::Section(Some(sec)) => sec == &clean,
                        _ => false,
                    };
                    if matches_top {
                        scopes.pop();
                    }
                }
            } else {
                scopes.pop();
            }
            continue;
        }

        // AUD-LEAN-02: Parse arbitrary `@[...]` attribute blocks and modifiers before `theorem`.
        let (decl_rest, is_private) = strip_decl_modifiers(trimmed);
        let decl_tokens: Vec<&str> = decl_rest.split_whitespace().collect();
        if decl_tokens.first() == Some(&"theorem") {
            if let Some(name_tok) = decl_tokens.get(1) {
                let name = name_tok
                    .chars()
                    .take_while(|&c| is_ident_char(c))
                    .collect::<String>();
                if !name.is_empty() && !is_private {
                    let ns_parts: Vec<&str> = scopes
                        .iter()
                        .filter_map(|s| match s {
                            Scope::Namespace(ns) => Some(ns.as_str()),
                            _ => None,
                        })
                        .collect();
                    if ns_parts.is_empty() {
                        theorems.push(name);
                    } else {
                        theorems.push(format!("{}.{}", ns_parts.join("."), name));
                    }
                }
            }
        }
    }

    theorems
}

fn is_axiom_scan_boundary(ch: char) -> bool {
    ch.is_whitespace()
        || matches!(
            ch,
            ';' | '(' | ')' | '{' | '}' | '[' | ']' | ':' | ',' | '«' | '»'
        )
}

/// Tokenize a Lean declaration slice into `(is_guillemet_escaped, token_text)` pairs,
/// treating `;`, `(`, `)`, `{`, `}`, `[`, `]`, `:`, `,`, `«`, `»`, and whitespace as
/// token boundaries so `def x := 0;axiom evil : False`, `(axiom evil : False)`, and
/// `axiom«evil» : False` are all separated cleanly while `def «axiom» : Nat := 0` is not
/// misread as an `axiom` keyword.
fn scan_decl_tokens(s: &str) -> Vec<(bool, String)> {
    let mut tokens = Vec::new();
    let mut chars = s.char_indices().peekable();
    while let Some((idx, ch)) = chars.next() {
        if ch == '«' {
            let start = idx + ch.len_utf8();
            let mut end = s.len();
            while let Some((i, c)) = chars.next() {
                if c == '»' {
                    end = i;
                    break;
                }
            }
            let inner = &s[start..end];
            if !inner.is_empty() {
                tokens.push((true, inner.to_string()));
            }
        } else if is_axiom_scan_boundary(ch) {
            continue;
        } else {
            let start = idx;
            let mut end = s.len();
            while let Some(&(i, c)) = chars.peek() {
                if is_axiom_scan_boundary(c) {
                    end = i;
                    break;
                }
                chars.next();
            }
            let tok = &s[start..end];
            if !tok.is_empty() {
                tokens.push((false, tok.to_string()));
            }
        }
    }
    tokens
}

/// Extract all top-level/namespace-qualified `axiom` declarations from Lean source,
/// skipping comments and string literals. Used to audit every `ProofOven` module so an
/// unused custom axiom cannot hide from `#print axioms` on theorems.
pub fn extract_declared_axioms(lean_source: &str) -> Vec<String> {
    enum Scope {
        Namespace(String),
        Section(Option<String>),
        Mutual,
    }
    let cleaned = strip_comments_and_strings(lean_source);
    let mut scopes: Vec<Scope> = Vec::new();
    let mut axioms = Vec::new();
    for line in cleaned.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let tokens: Vec<&str> = trimmed.split_whitespace().collect();
        if tokens.first() == Some(&"namespace") {
            if let Some(name) = tokens.get(1) {
                let clean = name.chars().take_while(|&c| is_ident_char(c)).collect::<String>();
                if !clean.is_empty() {
                    scopes.push(Scope::Namespace(clean));
                }
            }
            continue;
        }
        if tokens.first() == Some(&"section") {
            let name = tokens
                .get(1)
                .map(|n| n.chars().take_while(|&c| is_ident_char(c)).collect::<String>())
                .filter(|s| !s.is_empty());
            scopes.push(Scope::Section(name));
            continue;
        }
        if tokens.first() == Some(&"mutual") {
            scopes.push(Scope::Mutual);
            continue;
        }
        if tokens.first() == Some(&"end") {
            if let Some(name) = tokens.get(1) {
                let clean = name.chars().take_while(|&c| is_ident_char(c)).collect::<String>();
                if let Some(top) = scopes.last() {
                    let matches_top = match top {
                        Scope::Namespace(ns) => {
                            ns == &clean || (clean.contains('.') && ns.ends_with(&clean))
                        }
                        Scope::Section(Some(sec)) => sec == &clean,
                        _ => false,
                    };
                    if matches_top {
                        scopes.pop();
                    }
                }
            } else {
                scopes.pop();
            }
            continue;
        }
        // AUD-LEAN-02 + D-4 MEDIUM #5: Parse arbitrary `@[...]` attribute blocks and modifiers
        // before `axiom`, then tokenize using Lean delimiters (`;`, `(`, `)`, `{`, `}`, `[`, `]`,
        // `:`, `,`, `«`, `»`, whitespace) so `def x := 0;axiom evil : False`, `(axiom evil : False)`,
        // and `axiom«evil» : False` are all caught cleanly.
        let (decl_rest, _is_private) = strip_decl_modifiers(trimmed);
        let decl_tokens = scan_decl_tokens(decl_rest);
        let mut axiom_names: Vec<String> = Vec::new();
        for (ti, (is_guillemet, tok)) in decl_tokens.iter().enumerate() {
            if !is_guillemet && tok == "axiom" {
                if let Some((name_is_guillemet, name_tok)) = decl_tokens.get(ti + 1) {
                    let name = if *name_is_guillemet {
                        name_tok.clone()
                    } else {
                        name_tok
                            .chars()
                            .take_while(|&c| is_ident_char(c))
                            .collect::<String>()
                    };
                    if !name.is_empty() {
                        axiom_names.push(name);
                    }
                }
            }
        }
        if !axiom_names.is_empty() {
            let ns_parts: Vec<&str> = scopes
                .iter()
                .filter_map(|s| match s {
                    Scope::Namespace(ns) => Some(ns.as_str()),
                    _ => None,
                })
                .collect();
            for name in axiom_names {
                if ns_parts.is_empty() {
                    axioms.push(name);
                } else {
                    axioms.push(format!("{}.{}", ns_parts.join("."), name));
                }
            }
        }
    }
    axioms.sort();
    axioms.dedup();
    axioms
}

fn collect_all_workspace_lean_files(
    lean_root: &Path,
    dir: &Path,
    sysroot_canon: &Path,
    visited_dirs: &mut BTreeSet<PathBuf>,
    out: &mut Vec<PathBuf>,
) {
    let canon_dir = match fs::canonicalize(dir) {
        Ok(p) => p,
        Err(_) => return,
    };
    if canon_dir.starts_with(sysroot_canon) || !visited_dirs.insert(canon_dir) {
        return;
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|x| x.path())).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
            // RT2-4-1: NEVER exclude `Tests/` or custom build dirs — only skip `.lake/` and `.git/`
            // (and anything canonicalizing into Lean's sysroot).
            if name == ".lake" || name == ".git" {
                continue;
            }
            collect_all_workspace_lean_files(lean_root, &path, sysroot_canon, visited_dirs, out);
        } else if path.extension().is_some_and(|ext| ext == "lean") {
            out.push(path);
        }
    }
}

/// RT3-W1-02 + G11c: Scan comment/string/guillemet-stripped Lean 4 source for forbidden
/// trust-base escape-hatch keywords (`unsafe`, `partial`, `implemented_by`, `extern`, `csimp`,
/// `native_decide`, `skipKernelTC`, `addDecl`, `addDeclWithoutChecking`, `modifyEnv`).
pub fn extract_forbidden_source_keywords(lean_source: &str) -> Vec<String> {
    let cleaned = strip_comments_and_strings(lean_source);
    let mut hits = BTreeSet::new();
    let mut tok = String::new();
    let check_tok = |t: &str, hits: &mut BTreeSet<String>| {
        match t {
            "unsafe"
            | "partial"
            | "implemented_by"
            | "extern"
            | "csimp"
            | "native_decide"
            | "skipKernelTC"
            | "addDecl"
            | "addDeclWithoutChecking"
            | "modifyEnv" => {
                hits.insert(format!("forbidden_kw:{t}"));
            }
            _ => {}
        }
    };
    for ch in cleaned.chars() {
        if ch.is_alphanumeric() || ch == '_' || ch == '\'' {
            tok.push(ch);
        } else {
            if !tok.is_empty() {
                check_tok(&tok, &mut hits);
                tok.clear();
            }
        }
    }
    if !tok.is_empty() {
        check_tok(&tok, &mut hits);
    }
    hits.into_iter().collect()
}

fn collect_lean_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|x| x.path())).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            collect_lean_files(&path, out);
        } else if path.extension().is_some_and(|ext| ext == "lean") {
            out.push(path);
        }
    }
}

fn run_lake_build(lean_root: &Path) -> Result<(), String> {
    let lake_bin = find_lake()?;
    let path_env = path_with_lake_dir(&lake_bin);
    let output = Command::new(&lake_bin)
        .arg("build")
        .current_dir(lean_root)
        .env("PATH", path_env)
        .output()
        .map_err(|e| format!("E_LEAN_BUILD_FAILED: failed to spawn `lake build`: {e}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        return Err(format!(
            "E_LEAN_BUILD_FAILED: `lake build` failed in {}:\n{stdout}\n{stderr}",
            lean_root.display()
        ));
    }
    Ok(())
}

fn lean_file_to_module_parts(lean_root: &Path, file: &Path) -> Result<Vec<String>, String> {
    let rel = file.strip_prefix(lean_root).map_err(|e| {
        format!(
            "failed to compute relative module path for {}: {e}",
            file.display()
        )
    })?;
    let no_ext = rel.with_extension("");
    let mut parts = Vec::new();
    for comp in no_ext.components() {
        let s = comp
            .as_os_str()
            .to_str()
            .ok_or_else(|| format!("non-UTF8 path component in {}", file.display()))?;
        parts.push(s.to_string());
    }
    if parts.is_empty() {
        return Err(format!("empty module name for {}", file.display()));
    }
    Ok(parts)
}

#[derive(Debug, Clone)]
struct DiscoveredOlean {
    mod_name: String,
    parts: Vec<String>,
    candidate_lean: PathBuf,
}

#[derive(Debug)]
struct OleanInventory {
    on_path_modules: Vec<DiscoveredOlean>,
    extra_workspace_oleans: Vec<PathBuf>,
}

/// Query Lean's canonical sysroot prefix via `lake env lean --print-prefix` inside `lean_root`.
fn query_lean_sysroot(lean_root: &Path) -> Result<PathBuf, String> {
    let lake_bin = find_lake()?;
    let path_env = path_with_lake_dir(&lake_bin);
    let output = Command::new(&lake_bin)
        .args(["env", "lean", "--print-prefix"])
        .current_dir(lean_root)
        .env("PATH", path_env)
        .output()
        .map_err(|e| {
            format!("E_LEAN_AXIOM_AUDIT_FAIL: failed to spawn `lake env lean --print-prefix`: {e}")
        })?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        return Err(format!(
            "E_LEAN_AXIOM_AUDIT_FAIL: `lake env lean --print-prefix` failed in {}:\n{stdout}\n{stderr}",
            lean_root.display()
        ));
    }
    let raw = String::from_utf8_lossy(&output.stdout).trim().to_string();
    if raw.is_empty() {
        return Err(
            "E_LEAN_AXIOM_AUDIT_FAIL: `lake env lean --print-prefix` returned empty sysroot"
                .to_string(),
        );
    }
    let p = PathBuf::from(raw);
    Ok(fs::canonicalize(&p).unwrap_or(p))
}

/// Query Lake's live `LEAN_PATH` via `lake env printenv LEAN_PATH` inside `lean_root`, resolving
/// relative entries against `lean_root`, canonicalizing, deduplicating, and excluding sysroot dirs.
fn query_lake_lean_path(lean_root: &Path, sysroot_canon: &Path) -> Result<Vec<PathBuf>, String> {
    let lake_bin = find_lake()?;
    let path_env = path_with_lake_dir(&lake_bin);
    let output = Command::new(&lake_bin)
        .args(["env", "printenv", "LEAN_PATH"])
        .current_dir(lean_root)
        .env("PATH", path_env)
        .output()
        .map_err(|e| {
            format!(
                "E_LEAN_AXIOM_AUDIT_FAIL: failed to spawn `lake env printenv LEAN_PATH`: {e}"
            )
        })?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        return Err(format!(
            "E_LEAN_AXIOM_AUDIT_FAIL: `lake env printenv LEAN_PATH` failed in {}:\n{stdout}\n{stderr}",
            lean_root.display()
        ));
    }
    let raw = String::from_utf8_lossy(&output.stdout).trim().to_string();
    let mut dirs = Vec::new();
    let mut seen = BTreeSet::new();
    for entry in std::env::split_paths(&raw) {
        if entry.as_os_str().is_empty() {
            continue;
        }
        let resolved = if entry.is_absolute() {
            entry
        } else {
            lean_root.join(entry)
        };
        if !resolved.is_dir() {
            continue;
        }
        let canon = fs::canonicalize(&resolved).unwrap_or(resolved);
        if canon.starts_with(sysroot_canon) {
            continue;
        }
        if seen.insert(canon.clone()) {
            dirs.push(canon);
        }
    }
    Ok(dirs)
}

fn walk_oleans_skip_git_and_sysroot(
    dir: &Path,
    sysroot_canon: &Path,
    visited_dirs: &mut BTreeSet<PathBuf>,
    out: &mut Vec<PathBuf>,
) {
    let canon_dir = match fs::canonicalize(dir) {
        Ok(p) => p,
        Err(_) => return,
    };
    if canon_dir.starts_with(sysroot_canon) || !visited_dirs.insert(canon_dir) {
        return;
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|x| x.path())).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if name == ".git" {
                continue;
            }
            walk_oleans_skip_git_and_sysroot(&path, sysroot_canon, visited_dirs, out);
        } else if path.extension().is_some_and(|ext| ext == "olean") {
            out.push(path);
        }
    }
}

/// RT2-4-1: Collect EVERY compiled `.olean` across:
///   1. EVERY non-sysroot directory on Lake's live `LEAN_PATH` (handling arbitrary custom
///      `buildDir` inside OR outside `lean_root`, and both `<dir>/<Mod>.olean` and
///      `<dir>/lean/<Mod>.olean` layouts).
///   2. EVERY directory anywhere under `lean_root` (skipping ONLY `.git` and sysroot) so even
///      unreferenced, shadowed, or out-of-`LEAN_PATH` `.olean`s tucked in `Tests/`, `.lake/`, or
///      any custom directory are STILL discovered and audited.
fn collect_built_oleans(
    lean_root: &Path,
    lean_path_dirs: &[PathBuf],
    sysroot_canon: &Path,
) -> Result<OleanInventory, String> {
    let has_project_lean_dir = lean_root.join("lean").is_dir();
    let mut on_path_modules = Vec::new();
    let mut extra_workspace_oleans = Vec::new();
    let mut seen_olean_paths: BTreeSet<PathBuf> = BTreeSet::new();
    let mut seen_mod_names: BTreeSet<String> = BTreeSet::new();

    for search_dir in lean_path_dirs {
        let mut olean_files = Vec::new();
        let mut visited_dirs = BTreeSet::new();
        walk_oleans_skip_git_and_sysroot(
            search_dir,
            sysroot_canon,
            &mut visited_dirs,
            &mut olean_files,
        );
        for olean_path in olean_files {
            let canon_olean = fs::canonicalize(&olean_path).unwrap_or_else(|_| olean_path.clone());
            if !seen_olean_paths.insert(canon_olean.clone()) {
                continue;
            }
            let rel = olean_path.strip_prefix(search_dir).map_err(|e| {
                format!(
                    "failed to compute relative `.olean` path for {}: {e}",
                    olean_path.display()
                )
            })?;
            let no_ext = rel.with_extension("");
            let mut parts = Vec::new();
            for comp in no_ext.components() {
                let s = comp
                    .as_os_str()
                    .to_str()
                    .ok_or_else(|| format!("non-UTF8 path component in {}", olean_path.display()))?;
                parts.push(s.to_string());
            }
            // Lake >= 4.17 places `.olean`s under `<buildDir>/lib/lean/<Mod>.olean`, whereas
            // Lake 4.16 places them directly under `<buildDir>/lib/<Mod>.olean`. Support both.
            if parts.first().is_some_and(|s| s == "lean") && !has_project_lean_dir && parts.len() > 1
            {
                parts.remove(0);
            }
            if parts.is_empty() {
                continue;
            }
            let mod_name = parts.join(".");
            if !seen_mod_names.insert(mod_name.clone()) {
                // Shadowed duplicate `.olean` on a later `LEAN_PATH` entry: still audit directly!
                extra_workspace_oleans.push(canon_olean);
                continue;
            }
            let mut candidate_lean = lean_root.to_path_buf();
            for p in &parts {
                candidate_lean.push(p);
            }
            candidate_lean.set_extension("lean");
            on_path_modules.push(DiscoveredOlean {
                mod_name,
                parts,
                candidate_lean,
            });
        }
    }

    // Also walk ALL directories under `lean_root` (skipping ONLY `.git` and sysroot) so any
    // out-of-`LEAN_PATH` `.olean` anywhere under `lean_root` is still audited via `readModuleData`.
    let mut workspace_oleans = Vec::new();
    let mut visited_ws_dirs = BTreeSet::new();
    walk_oleans_skip_git_and_sysroot(
        lean_root,
        sysroot_canon,
        &mut visited_ws_dirs,
        &mut workspace_oleans,
    );
    for olean_path in workspace_oleans {
        let canon_olean = fs::canonicalize(&olean_path).unwrap_or(olean_path);
        if seen_olean_paths.insert(canon_olean.clone()) {
            extra_workspace_oleans.push(canon_olean);
        }
    }

    Ok(OleanInventory {
        on_path_modules,
        extra_workspace_oleans,
    })
}

fn olean_exists_for_module(lean_path_dirs: &[PathBuf], parts: &[String]) -> bool {
    let mut rel = PathBuf::new();
    for p in parts {
        rel.push(p);
    }
    rel.set_extension("olean");
    lean_path_dirs
        .iter()
        .any(|dir| dir.join(&rel).is_file() || dir.join("lean").join(&rel).is_file())
}

fn escape_lean_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Canonical rewrite rule count enforced across `proofoven-rewrite::all_rules()`,
/// `ProofOven.Kernel.CryptoExpr.canonicalRuleTable`, and `RewriteSoundness.lean`.
pub const EXPECTED_REWRITE_RULE_COUNT: usize = 153;

/// Pinned core kernel certificate checkers audited directly inside the kernel-replayed
/// Lean 4 `Environment` (`RT3-4-1` + Opus R2 hardening: independent of editable `AxiomAudit.lean`).
/// Each checker must exist as a `.defnInfo` and pass structural non-degeneracy inspection
/// (rejecting constant `fun _ => true`/`false`, reflexive `==`/`!=`, constant-branch `match`/`if`,
/// and wrapper indirections).
const PINNED_KERNEL_CHECKERS: &[&str] = &[
    "ProofOven.Kernel.CoreV3.checkReductionCertV3",
    "ProofOven.Kernel.CoreV3.checkEquivSteps",
    "ProofOven.Kernel.CoreV3.checkIdealHalf",
    "ProofOven.Kernel.CoreV3Mac.checkEufCmaCertV3",
    "ProofOven.Kernel.CoreV3Sim.checkSimCertV3",
    "ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3",
    "ProofOven.Kernel.CoreV3Correct.checkProof",
    "ProofOven.Kernel.checkHopChain",
    "ProofOven.Kernel.checkCryptoExprHopChain",
    "ProofOven.Kernel.checkHopChainV2",
    "ProofOven.Kernel.Lrat.checkLrat",
    "ProofOven.Kernel.CryptoExpr.replayCryptoExprSteps",
    "ProofOven.Kernel.CryptoExpr.matchPat",
    "ProofOven.Kernel.CryptoExpr.applyRuleRoot",
    "ProofOven.Kernel.CryptoExpr.applyRuleAt",
    "ProofOven.Kernel.TreeForking.checkTreeForkingClaim",
];

/// Pinned `(soundness_theorem, paired_checker)` manifest audited directly in the kernel-replayed
/// Lean 4 `Environment`. Every entry must exist as a `.thmInfo`, reference its paired checker in
/// its hypotheses, have a non-trivial non-tautological domain-bearing conclusion, and contain no
/// absurd hypotheses (`False`, `true = false`, etc.).
const PINNED_KERNEL_SOUNDNESS_THEOREMS: &[(&str, &str)] = &[
    (
        "ProofOven.Kernel.CoreV3.checkReductionCertV3_sound",
        "ProofOven.Kernel.CoreV3.checkReductionCertV3",
    ),
    (
        "ProofOven.Kernel.CoreV3.checkReductionCertV3_ddh_linked_sound",
        "ProofOven.Kernel.CoreV3.checkReductionCertV3",
    ),
    (
        "ProofOven.Kernel.CoreV3.checkEquivSteps_sound",
        "ProofOven.Kernel.CoreV3.checkEquivSteps",
    ),
    (
        "ProofOven.Kernel.CoreV3.checkIdealHalf_sound",
        "ProofOven.Kernel.CoreV3.checkIdealHalf",
    ),
    (
        "ProofOven.Kernel.CoreV3Mac.checkEufCmaCertV3_sound",
        "ProofOven.Kernel.CoreV3Mac.checkEufCmaCertV3",
    ),
    (
        "ProofOven.Kernel.CoreV3Mac.checkEufCmaCertV3_unified_sound",
        "ProofOven.Kernel.CoreV3Mac.checkEufCmaCertV3",
    ),
    (
        "ProofOven.Kernel.CoreV3Sim.checkSimCertV3_sound",
        "ProofOven.Kernel.CoreV3Sim.checkSimCertV3",
    ),
    (
        "ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3_sound",
        "ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3",
    ),
    (
        "ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3_sound_with_ideal_half",
        "ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3",
    ),
    (
        "ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3_bit_guess_sound",
        "ProofOven.Kernel.CoreV3Hybrid.checkHybridCertV3",
    ),
    (
        "ProofOven.Kernel.CoreV3Correct.checkProof_sound",
        "ProofOven.Kernel.CoreV3Correct.checkProof",
    ),
    (
        "ProofOven.Kernel.CoreV3Correct.checkProof_sound_nonEmpty",
        "ProofOven.Kernel.CoreV3Correct.checkProof",
    ),
    (
        "ProofOven.Kernel.hop_chain_bound_sound",
        "ProofOven.Kernel.checkHopChain",
    ),
    (
        "ProofOven.Kernel.hop_chain_reduction_sound",
        "ProofOven.Kernel.checkHopChain",
    ),
    (
        "ProofOven.Kernel.hop_chain_crypto_expr_sound",
        "ProofOven.Kernel.checkHopChain",
    ),
    (
        "ProofOven.Kernel.checkCryptoExprHopChain_sound",
        "ProofOven.Kernel.checkCryptoExprHopChain",
    ),
    (
        "ProofOven.Metatheory.GameIrSoundness.checkHopChainV2_sound",
        "ProofOven.Kernel.checkHopChainV2",
    ),
    (
        "ProofOven.Kernel.Lrat.checkLrat_sound",
        "ProofOven.Kernel.Lrat.checkLrat",
    ),
    (
        "ProofOven.Kernel.CryptoExpr.replayCryptoExprSteps_sound",
        "ProofOven.Kernel.CryptoExpr.replayCryptoExprSteps",
    ),
    (
        "ProofOven.Kernel.CryptoExpr.matchPat_sound",
        "ProofOven.Kernel.CryptoExpr.matchPat",
    ),
    (
        "ProofOven.Kernel.CryptoExpr.applyRuleRoot_sound",
        "ProofOven.Kernel.CryptoExpr.applyRuleRoot",
    ),
    (
        "ProofOven.Kernel.CryptoExpr.applyRuleAt_sound",
        "ProofOven.Kernel.CryptoExpr.applyRuleAt",
    ),
    (
        "ProofOven.Kernel.TreeForking.checkTreeForkingClaim_sound",
        "ProofOven.Kernel.TreeForking.checkTreeForkingClaim",
    ),
];

/// Pinned standalone metatheory and non-vacuity witness theorems that must exist as genuine
/// non-trivial `.thmInfo`s in the kernel-replayed `Environment`.
const PINNED_STANDALONE_SOUNDNESS_THEOREMS: &[&str] = &[
    "ProofOven.Kernel.CryptoExpr.guardedCanonicalTableValid_non_trivial",
    "ProofOven.Metatheory.GameIrSoundness.program_equiv_sound",
    "ProofOven.Metatheory.GameIrSoundness.reduction_v2_sound",
    "ProofOven.Metatheory.GameIrSoundness.hybrid_lift_v2_sound",
    "ProofOven.Metatheory.GameIrSoundness.statistical_v2_sound",
    "ProofOven.Metatheory.GameIrSoundness.identical_until_bad_non_vacuous",
    "ProofOven.Kernel.AsyncUC.broken_secret_leak_not_uc_realizes",
];

fn lean_name_expr(dotted: &str) -> String {
    let elems = dotted
        .split('.')
        .map(escape_lean_str)
        .collect::<Vec<_>>()
        .join(", ");
    format!("mkMod [{elems}]")
}

/// Audit kernel Environment hygiene across EVERY `.lean` module under `lean/ProofOven/**`
/// (loaded as pure `.olean` data via `Lean.importModules` — zero `import ProofOven.*` in the
/// audit elaborator!) plus the 1-to-1 rewrite-rule bijection between `proofoven-rewrite` and
/// `RewriteSoundness.lean`.
pub fn audit_axioms_and_bijection(lean_root: &Path) -> Result<AxiomAuditReport, String> {
    validate_lean_root(lean_root)?;

    let manifest = proofoven_rewrite::rule_manifest();
    let all_rules_count = proofoven_rewrite::all_rules().len();
    let rust_ids: BTreeSet<String> = manifest.into_iter().map(|r| r.id).collect();
    let crypto_expr_table_count = crate::crypto_expr::canonical_rule_table_len();

    let mut forbidden_axioms = BTreeSet::new();
    let rewrite_soundness_path = lean_root.join("ProofOven/Metatheory/RewriteSoundness.lean");
    let lean_ids = if rewrite_soundness_path.is_file() {
        let src = fs::read_to_string(&rewrite_soundness_path).map_err(|e| {
            format!(
                "failed reading {}: {e}",
                rewrite_soundness_path.display()
            )
        })?;
        let (ids, has_sorry) = extract_soundness_theorems(&src);
        if has_sorry {
            forbidden_axioms.insert("sorryAx".to_string());
        }
        ids
    } else {
        BTreeSet::new()
    };

    let (mut bijection_ok, mut missing_lean_proofs, extra_lean_proofs) =
        compute_bijection(&rust_ids, &lean_ids);
    if rust_ids.len() != EXPECTED_REWRITE_RULE_COUNT
        || all_rules_count < EXPECTED_REWRITE_RULE_COUNT
        || crypto_expr_table_count != EXPECTED_REWRITE_RULE_COUNT
    {
        bijection_ok = false;
    }

    // Ensure Lake build artifacts are up to date before loading compiled `.olean`s.
    run_lake_build(lean_root)?;

    // W1-P2-16: Discover EVERY `.lean` file under `lean/ProofOven/**` (zero unimported loophole).
    let mut theorem_files = Vec::new();
    collect_lean_files(&lean_root.join("ProofOven"), &mut theorem_files);
    if theorem_files.is_empty() {
        return Err(format!(
            "E_LEAN_AXIOM_AUDIT_FAIL: UnbuiltOrUnimportedModule: no `.lean` files found under {}",
            lean_root.join("ProofOven").display()
        ));
    }

    // G11b + RT2-4-1: Build the authoritative module & source inventory dynamically from Lake's
    // live `LEAN_PATH` and a full workspace walk (ZERO hardcoded `.lake/build/lib` and ZERO
    // `Tests/` blindspot!):
    //   1. Source scan: EVERY `.lean` file under `lean_root` (INCLUDING `Tests/**/*.lean` and
    //      `lakefile.lean`, skipping ONLY `.lake/`, `.git/`, and sysroot) is scanned for custom
    //      `axiom`, `sorry`, `admit`, and forbidden escape-hatch keywords.
    //   2. `.olean` existence check: EVERY `.lean` file outside `Tests/` (and `lakefile.lean`)
    //      MUST have a compiled `.olean` on Lake's live non-sysroot `LEAN_PATH` after `lake build`.
    //   3. `.olean` Environment + Kernel Replay audit:
    //      - EVERY `.olean` on Lake's live non-sysroot `LEAN_PATH` (including custom `buildDir`
    //        inside `Tests/build`, `custom_out`, or external `../outside_build`!) is loaded via
    //        `Lean.importModules`, audited, and kernel-replayed via `baseEnv.replay`.
    //      - EVERY additional out-of-`LEAN_PATH` `.olean` anywhere under `lean_root` (skipping
    //        ONLY `.git` and sysroot) is ALSO directly audited via `Lean.readModuleData` and
    //        kernel-replayed!
    let sysroot_canon = query_lean_sysroot(lean_root)?;
    let lean_path_dirs = query_lake_lean_path(lean_root, &sysroot_canon)?;
    let olean_inventory = collect_built_oleans(lean_root, &lean_path_dirs, &sysroot_canon)?;
    if olean_inventory.on_path_modules.is_empty() {
        return Err(format!(
            "E_LEAN_AXIOM_AUDIT_FAIL: UnbuiltOrUnimportedModule: no compiled `.olean` files found on Lake non-sysroot LEAN_PATH ({:?})",
            lean_path_dirs
        ));
    }

    let mut all_workspace_files = Vec::new();
    let mut visited_source_dirs = BTreeSet::new();
    collect_all_workspace_lean_files(
        lean_root,
        lean_root,
        &sysroot_canon,
        &mut visited_source_dirs,
        &mut all_workspace_files,
    );

    let mut requested_modules: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut source_files_to_scan: BTreeSet<PathBuf> = BTreeSet::new();
    let mut compiled_source_files: BTreeSet<PathBuf> = BTreeSet::new();
    let mut unbuilt_modules: Vec<String> = Vec::new();

    for file in &all_workspace_files {
        source_files_to_scan.insert(file.clone());
        let parts = lean_file_to_module_parts(lean_root, file)?;
        let is_root_lakefile = parts.len() == 1 && parts[0] == "lakefile";
        let is_under_tests = parts.first().map(String::as_str) == Some("Tests");
        if is_root_lakefile || is_under_tests {
            // Standalone `Tests/*.lean` and `lakefile.lean` are ALWAYS source-scanned above;
            // if compiled into `.olean`s by Lake, they are discovered below via `olean_inventory`.
            continue;
        }
        let mod_name = parts.join(".");
        if !olean_exists_for_module(&lean_path_dirs, &parts) {
            unbuilt_modules.push(mod_name.clone());
        }
        requested_modules.insert(mod_name, parts);
        compiled_source_files.insert(file.clone());
    }

    for disc in olean_inventory.on_path_modules {
        requested_modules.insert(disc.mod_name, disc.parts);
        if disc.candidate_lean.is_file() {
            source_files_to_scan.insert(disc.candidate_lean.clone());
            compiled_source_files.insert(disc.candidate_lean);
        }
    }

    // W1-P2-16 + RT4-W1-01 + RT2-4-1: Fail closed if ANY workspace `.lean` file (outside `.lake/`,
    // `lakefile.lean`, and standalone unbuilt `Tests/`) was not compiled into an `.olean` on
    // Lake's live `LEAN_PATH` after `lake build`.
    if !unbuilt_modules.is_empty() {
        return Err(format!(
            "E_LEAN_AXIOM_AUDIT_FAIL: UnbuiltOrUnimportedModule: discovered `.lean` file(s) in lean workspace have no compiled `.olean` on Lake LEAN_PATH after `lake build`: {}",
            unbuilt_modules.join(", ")
        ));
    }

    // RT3-W1-02 + G11b + G11c + RT2-4-1: Scan EVERY workspace `.lean` file (INCLUDING `Tests/*.lean`
    // and `lakefile.lean`!) for forbidden escape hatches (`sorry`, `admit`, `axiom`, `unsafe`,
    // `partial`, `implemented_by`, `extern`, `csimp`, `native_decide`, `skipKernelTC`, `addDecl`,
    // `addDeclWithoutChecking`, `modifyEnv`) and collect qualified theorem names for compiled modules.
    let mut checked_theorems = Vec::new();
    let mut seen_theorems = BTreeSet::new();
    for file in &source_files_to_scan {
        let src = fs::read_to_string(file)
            .map_err(|e| format!("failed reading {}: {e}", file.display()))?;
        if contains_sorry_token(&src) {
            forbidden_axioms.insert("sorryAx".to_string());
        }
        for ax in extract_declared_axioms(&src) {
            forbidden_axioms.insert(ax);
        }
        for kw in extract_forbidden_source_keywords(&src) {
            forbidden_axioms.insert(kw);
        }
        if compiled_source_files.contains(file) {
            for thm in extract_qualified_theorems(&src) {
                if seen_theorems.insert(thm.clone()) {
                    checked_theorems.push(thm);
                }
            }
        }
    }

    // W1-P2-15/16/17 + G11a/b/c (`lean4checker`-grade hardening):
    // NEVER `import ProofOven.*` into the audit elaborator (prevents macro/notation/#eval/#print
    // hijacking from any project module). Only `import Lean`, and load EVERY discovered
    // project `.olean` as pure data via `Lean.importModules`.
    // 1. Classify sysroot vs project modules strictly by real disk provenance (`findOLean` vs
    //    `findSysroot` via `IO.FS.realPath`) — ZERO string-prefix trust! Fail closed if any
    //    non-sysroot module shadows `Init`, `Std`, `Lean`, or `Lake`.
    // 2. Enforce `ProofOven.Kernel.*` import-graph stratification (forbid direct or transitive
    //    `Lean`/`Lake` imports inside `ProofOven.Kernel.*`).
    // 3. Audit EVERY constant AND persistent extension entry (`CSimp`, `implemented_by`, `extern`)
    //    across EVERY non-sysroot module, plus `partial def`, custom axioms, user-written `unsafe`,
    //    and transitive axiom collection (`propext`, `Classical.choice`, `Quot.sound` only).
    // 4. Construct a strictly sysroot-only `baseEnv` (filtering `searchPathRef` to sysroot only)
    //    and run full Lean 4 kernel `.olean` replay (`baseEnv.replay newConstants`)!
    {
        let mod_entries: Vec<String> = requested_modules
            .values()
            .map(|parts| {
                let elems = parts
                    .iter()
                    .map(|p| escape_lean_str(p))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("    mkMod [{elems}]")
            })
            .collect();

        let extra_olean_entries: Vec<String> = olean_inventory
            .extra_workspace_oleans
            .iter()
            .map(|p| format!("    System.FilePath.mk {}", escape_lean_str(&p.to_string_lossy())))
            .collect();

        let expected_rule_entries: Vec<String> = rust_ids
            .iter()
            .map(|rid| format!("    {}", escape_lean_str(rid)))
            .collect();

        let pinned_checker_entries: Vec<String> = PINNED_KERNEL_CHECKERS
            .iter()
            .map(|name| format!("    {}", lean_name_expr(name)))
            .collect();

        let pinned_soundness_entries: Vec<String> = PINNED_KERNEL_SOUNDNESS_THEOREMS
            .iter()
            .map(|(thm, chk)| format!("    ({}, {})", lean_name_expr(thm), lean_name_expr(chk)))
            .collect();

        let pinned_standalone_entries: Vec<String> = PINNED_STANDALONE_SOUNDNESS_THEOREMS
            .iter()
            .map(|thm| format!("    {}", lean_name_expr(thm)))
            .collect();

        let mut snippet = String::new();
        snippet.push_str(
            r#"import Lean
open Lean

private def auditStripMData : Expr → Expr
  | .mdata _ e => auditStripMData e
  | e => e

private partial def auditStripBindersCollect (hyps : List Expr) : Expr → List Expr × Expr
  | .mdata _ e => auditStripBindersCollect hyps e
  | .forallE _ dom body _ =>
      let hyps' := (dom :: hyps).map (fun h => h.liftLooseBVars 0 1)
      auditStripBindersCollect hyps' body
  | .letE _ _ _ body _ =>
      let hyps' := hyps.map (fun h => h.liftLooseBVars 0 1)
      auditStripBindersCollect hyps' body
  | e => (hyps, e)

private def auditBetaApply (fn : Expr) (args : Array Expr) : Expr :=
  let rec go (e : Expr) (i : Nat) : Expr :=
    if h : i < args.size then
      match auditStripMData e with
      | .lam _ _ body _ => go (body.instantiate1 args[i]) (i + 1)
      | _ => mkAppN e (args.extract i args.size)
    else e
  go fn 0

private def auditUnfoldHeadOnce (env : Environment) (e : Expr) : Option Expr :=
  let e := auditStripMData e
  let fn := auditStripMData e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const n _ =>
      if n == ``True || n == ``False || n == ``Eq || n == ``HEq || n == ``Iff ||
         n == ``And || n == ``Or || n == ``Not || n == ``Exists || n == ``Nonempty ||
         n == ``LE.le || n == ``GE.ge then
        none
      else
        match env.find? n with
        | some (.defnInfo v) => some (auditBetaApply v.value args)
        | _ => none
  | _ => none

private def auditTrivialReason (env : Environment) (hyps : List Expr) : Nat → Expr → Option String
  | 0, _ => none
  | fuel + 1, e =>
    let e := auditStripMData e
    if hyps.any (fun h => auditStripMData h == e) then some "taut_hyp"
    else
      match e with
      | .forallE _ dom b _ =>
          let hyps' := (dom :: hyps).map (fun h => h.liftLooseBVars 0 1)
          auditTrivialReason env hyps' fuel b
      | .letE _ _ _ b _ =>
          let hyps' := hyps.map (fun h => h.liftLooseBVars 0 1)
          auditTrivialReason env hyps' fuel b
      | .bvar _ => some "bare_bvar"
      | .fvar _ => some "bare_fvar"
      | .sort _ => some "bare_sort"
      | .lit _ => some "bare_lit"
      | _ =>
          let fn := auditStripMData e.getAppFn
          let args := e.getAppArgs
          match fn with
          | .proj _ _ _ => none
          | .const n _ =>
              if n == ``True || n == ``False || n == ``Unit || n == ``PUnit ||
                 n == ``Empty || n == ``PEmpty then
                some s!"const:{n}"
              else if n == ``Eq && args.size == 3 then
                if auditStripMData args[1]! == auditStripMData args[2]! then some "refl_eq" else none
              else if n == ``HEq && args.size == 4 then
                if auditStripMData args[1]! == auditStripMData args[3]! then some "refl_heq" else none
              else if n == ``Iff && args.size == 2 then
                let l := auditStripMData args[0]!
                let r := auditStripMData args[1]!
                if l == r then some "refl_iff"
                else match auditTrivialReason env hyps fuel l, auditTrivialReason env hyps fuel r with
                     | some r1, some r2 => some s!"trivial_iff({r1},{r2})"
                     | _, _ => none
              else if (n == ``LE.le || n == ``GE.ge) && args.size == 4 then
                if auditStripMData args[2]! == auditStripMData args[3]! then some "refl_le" else none
              else if n == ``And && args.size == 2 then
                match auditTrivialReason env hyps fuel args[0]! with
                | some r => some s!"and_l({r})"
                | none => (auditTrivialReason env hyps fuel args[1]!).map (fun r => s!"and_r({r})")
              else if n == ``Or && args.size == 2 then
                match auditTrivialReason env hyps fuel args[0]! with
                | some r => some s!"or_l({r})"
                | none => (auditTrivialReason env hyps fuel args[1]!).map (fun r => s!"or_r({r})")
              else if n == ``Not && args.size == 1 then
                let inner := auditStripMData args[0]!
                if inner.isConstOf ``False || inner.isConstOf ``Empty || inner.isConstOf ``PEmpty then
                  some "not_false"
                else none
              else if n == ``Nonempty && args.size == 1 then
                let inner := auditStripMData args[0]!
                let ifn := auditStripMData inner.getAppFn
                match ifn with
                | .const cn _ =>
                    if cn == ``True || cn == ``Unit || cn == ``PUnit ||
                       cn == ``Nat || cn == ``Bool || cn == ``Int || cn == ``String then
                      some s!"trivial_nonempty:{cn}"
                    else none
                | _ => some "nonempty_nonconst"
              else if n == ``Exists && args.size == 2 then
                match auditStripMData args[1]! with
                | .lam _ _ b _ =>
                    let hyps' := hyps.map (fun h => h.liftLooseBVars 0 1)
                    (auditTrivialReason env hyps' fuel b).map (fun r => s!"exists({r})")
                | other => (auditTrivialReason env hyps fuel other).map (fun r => s!"exists_other({r})")
              else
                match auditUnfoldHeadOnce env e with
                | some unfolded => (auditTrivialReason env hyps fuel unfolded).map (fun r => s!"unfold({n}->{r})")
                | none => none
          | other => some s!"nonconst_fn:{other.ctorName}"

private def auditIsAbsurdHyp (env : Environment) (e : Expr) : Bool :=
  let (_, body) := auditStripBindersCollect [] e
  let body := auditStripMData body
  let fn := auditStripMData body.getAppFn
  let args := body.getAppArgs
  match fn with
  | .const n _ =>
      if n == ``False || n == ``Empty || n == ``PEmpty then true
      else if n == ``Eq && args.size == 3 then
        let l := auditStripMData args[1]!
        let r := auditStripMData args[2]!
        (l.isConstOf ``Bool.true && r.isConstOf ``Bool.false) ||
        (l.isConstOf ``Bool.false && r.isConstOf ``Bool.true) ||
        (match l, r with
         | .lit a, .lit b => a != b
         | _, _ => false) ||
        (l.isConstOf ``Nat.zero && (auditStripMData r.getAppFn).isConstOf ``Nat.succ) ||
        ((auditStripMData l.getAppFn).isConstOf ``Nat.succ && r.isConstOf ``Nat.zero) ||
        ((auditStripMData l.getAppFn).isConstOf ``Option.none && (auditStripMData r.getAppFn).isConstOf ``Option.some) ||
        ((auditStripMData l.getAppFn).isConstOf ``Option.some && (auditStripMData r.getAppFn).isConstOf ``Option.none)
      else if n == ``Not && args.size == 1 then
        (auditTrivialReason env [] 4 args[0]!).isSome
      else false
  | _ => false

private def auditHasStrictDomainConst (e : Expr) : Bool :=
  e.getUsedConstants.any fun n =>
    let s := n.toString
    s.startsWith "ProofOven." || s.startsWith "BitVec"

private partial def auditStripLams : Expr → Nat × Expr
  | .mdata _ e => auditStripLams e
  | .lam _ _ body _ =>
      let (n, b) := auditStripLams body
      (n + 1, b)
  | e => (0, e)

private def auditConstBoolVal (env : Environment) : Nat → Expr → Option Bool
  | 0, _ => none
  | fuel + 1, e =>
    let e := auditStripMData e
    if e.isConstOf ``Bool.true then some true
    else if e.isConstOf ``Bool.false then some false
    else
      let fn := auditStripMData e.getAppFn
      let args := e.getAppArgs
      match fn with
      | .const n _ =>
          if n == ``Bool.not && args.size == 1 then
            (auditConstBoolVal env fuel args[0]!).map (!·)
          else if n == ``BEq.beq && args.size >= 4 then
            if auditStripMData args[2]! == auditStripMData args[3]! then some true else none
          else if n == ``bne && args.size >= 4 then
            if auditStripMData args[2]! == auditStripMData args[3]! then some false else none
          else if (n == ``Bool.and || n == ``and) && args.size == 2 then
            let l := auditConstBoolVal env fuel args[0]!
            let r := auditConstBoolVal env fuel args[1]!
            if l == some false || r == some false then some false
            else if l == some true && r == some true then some true
            else none
          else if (n == ``Bool.or || n == ``or) && args.size == 2 then
            let l := auditConstBoolVal env fuel args[0]!
            let r := auditConstBoolVal env fuel args[1]!
            if l == some true || r == some true then some true
            else if l == some false && r == some false then some false
            else none
          else if (n == ``ite || n == ``dite) && args.size >= 5 then
            let t := auditConstBoolVal env fuel args[3]!
            let f := auditConstBoolVal env fuel args[4]!
            if t.isSome && t == f then t else none
          else if n == ``cond && args.size >= 4 then
            let t := auditConstBoolVal env fuel args[2]!
            let f := auditConstBoolVal env fuel args[3]!
            if t.isSome && t == f then t else none
          else if n == ``decide && args.size >= 1 then
            if (auditTrivialReason env [] 4 args[0]!).isSome then some true else none
          else
            let isMatchLike := match n with
              | .str _ s => s.startsWith "match_" || s == "casesOn"
              | _ => false
            if isMatchLike && args.size >= 2 then
              let branchVals := (args.extract 1 args.size).filterMap fun a =>
                match auditStripMData a with
                | .lam _ _ _ _ => some (auditConstBoolVal env fuel (auditStripLams a).2)
                | _ => none
              if !branchVals.isEmpty && branchVals.all (· == some true) then some true
              else if !branchVals.isEmpty && branchVals.all (· == some false) then some false
              else none
            else
              match env.find? n with
              | some (.defnInfo d) => auditConstBoolVal env fuel (auditBetaApply d.value args)
              | _ => none
      | _ => none

private def auditIsDegenerateChecker (env : Environment) (ci : ConstantInfo) : Bool :=
  match ci with
  | .defnInfo v =>
      let (arity, body) := auditStripLams v.value
      let body := auditStripMData body
      if arity == 0 || !body.hasLooseBVars then true
      else if (auditConstBoolVal env 6 body).isSome then true
      else
        let fn := auditStripMData body.getAppFn
        let args := body.getAppArgs
        match fn with
        | .const n _ =>
            if (n == ``ite || n == ``dite) && args.size >= 5 then
              auditStripMData args[3]! == auditStripMData args[4]!
            else if n == ``cond && args.size >= 4 then
              auditStripMData args[2]! == auditStripMData args[3]!
            else false
        | _ => false
  | _ => true

private partial def auditExtractRuleIdsFromExpr (env : Environment) : Expr → List String
  | e =>
    let e := auditStripMData e
    match e with
    | .const n _ =>
        match env.find? n with
        | some (.defnInfo v) => auditExtractRuleIdsFromExpr env v.value
        | _ => []
    | .app _ _ =>
        let fn := auditStripMData e.getAppFn
        let args := e.getAppArgs
        match fn with
        | .const `HAppend.hAppend _ =>
            if args.size >= 6 then
              auditExtractRuleIdsFromExpr env args[4]! ++ auditExtractRuleIdsFromExpr env args[5]!
            else []
        | .const `List.append _ =>
            if args.size >= 3 then
              auditExtractRuleIdsFromExpr env args[1]! ++ auditExtractRuleIdsFromExpr env args[2]!
            else []
        | .const `List.cons _ =>
            if args.size >= 3 then
              auditExtractRuleIdsFromExpr env args[1]! ++ auditExtractRuleIdsFromExpr env args[2]!
            else []
        | .const `List.nil _ => []
        | .const `ProofOven.Kernel.CryptoExpr.RewriteRule.mk _ =>
            if args.size >= 1 then
              match auditStripMData args[0]! with
              | .lit (.strVal s) => [s]
              | _ => []
            else []
        | _ => []
    | _ => []

#eval show IO Unit from do
"#,
        );
        snippet.push_str("  initSearchPath (← findSysroot)\n");
        snippet.push_str("  let mkMod (parts : List String) : Name :=\n");
        snippet.push_str("    parts.foldl Name.str Name.anonymous\n");
        snippet.push_str("  let requestedMods : Array Name := #[\n");
        snippet.push_str(&mod_entries.join(",\n"));
        snippet.push_str("\n  ]\n");
        snippet.push_str("  let extraOleanPaths : Array System.FilePath := #[\n");
        snippet.push_str(&extra_olean_entries.join(",\n"));
        snippet.push_str("\n  ]\n");
        snippet.push_str("  let expectedRuleIds : Array String := #[\n");
        snippet.push_str(&expected_rule_entries.join(",\n"));
        snippet.push_str("\n  ]\n");
        snippet.push_str("  let pinnedCheckers : Array Name := #[\n");
        snippet.push_str(&pinned_checker_entries.join(",\n"));
        snippet.push_str("\n  ]\n");
        snippet.push_str("  let pinnedSoundnessThms : Array (Name × Name) := #[\n");
        snippet.push_str(&pinned_soundness_entries.join(",\n"));
        snippet.push_str("\n  ]\n");
        snippet.push_str("  let pinnedStandaloneThms : Array Name := #[\n");
        snippet.push_str(&pinned_standalone_entries.join(",\n"));
        snippet.push_str("\n  ]\n");
        snippet.push_str(
            r#"  let sysrootReal ← IO.FS.realPath (← findSysroot)
  let sysrootStr := sysrootReal.toString
  let sysrootPrefix := if sysrootStr.endsWith "/" then sysrootStr else sysrootStr ++ "/"
  let isUnderSysroot (p : System.FilePath) : IO Bool := do
    try
      let rp := (← IO.FS.realPath p).toString
      pure (rp == sysrootStr || rp.startsWith sysrootPrefix)
    catch _ => pure false
  let mods : Array Import := requestedMods.map (fun m => { module := m })
  let env ← importModules mods {}
  let isCoreNamespace (modName : Name) : Bool :=
    let ms := modName.toString
    ms == "Init" || ms.startsWith "Init." ||
    ms == "Std" || ms.startsWith "Std." ||
    ms == "Lean" || ms.startsWith "Lean." ||
    ms == "Lake" || ms.startsWith "Lake."
  let isKernelMod (modName : Name) : Bool :=
    let ms := modName.toString
    ms == "ProofOven.Kernel" || ms.startsWith "ProofOven.Kernel."
  let isForbiddenKernelImport (impName : Name) : Bool :=
    let ms := impName.toString
    ms == "Lean" || ms.startsWith "Lean." ||
    ms == "Lake" || ms.startsWith "Lake."
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let isLcnfAuxSuffix (s : String) : Bool :=
    s == "_cstage1" || s == "_cstage2" || s == "_rarg" || s == "_boxed" ||
    s.startsWith "_closed_" || s.startsWith "_elambda_" ||
    s.startsWith "_spec_" || s.startsWith "_lambda_" || s.startsWith "_jp_"
  let rec stripLcnfAux : Name → Name
    | .str p s => if isLcnfAuxSuffix s then stripLcnfAux p else .str p s
    | n => n
  let rec splitAtMarker : Name → Option (Name × Name)
    | .str p "_at" => some (p, .anonymous)
    | .str p s =>
        match splitAtMarker p with
        | some (pre, post) => some (pre, .str post s)
        | none => none
    | .num p k =>
        match splitAtMarker p with
        | some (pre, post) => some (pre, .num post k)
        | none => none
    | .anonymous => none
  let isSafeParentInfo (lookup : Name → Option ConstantInfo) (n : Name) : Bool :=
    match lookup n with
    | some ci =>
        !ci.isUnsafe &&
        (match ci with
          | .defnInfo v => v.safety == .safe
          | .opaqueInfo v => !v.isUnsafe
          | .recInfo _ => true
          | _ =>
              isAuxRecursor env n || isNoConfusion env n ||
              env.isProjectionFn n || Lean.Meta.isMatcherCore env n)
    | none => false
  let rec collectForallDoms (acc : List Expr) : Expr → List Expr × Expr
    | .mdata _ e => collectForallDoms acc e
    | .forallE _ dom body _ => collectForallDoms (acc ++ [dom]) body
    | e => (acc, e)
  let rec resultSortIsProp : Expr → Bool
    | .mdata _ e => resultSortIsProp e
    | .forallE _ _ body _ => resultSortIsProp body
    | .letE _ _ _ body _ => resultSortIsProp body
    | .sort .zero => true
    | _ => false
  let rec isNonZeroSort : Expr → Bool
    | .mdata _ e => isNonZeroSort e
    | .sort u => u.isNeverZero
    | _ => false
  let rec isCodomainOfArgAux (seenArrow : Bool) (target : Nat) : Expr → Bool
    | .mdata _ e => isCodomainOfArgAux seenArrow target e
    | .forallE _ _ body _ => isCodomainOfArgAux true (target + 1) body
    | .bvar i => seenArrow && i == target
    | _ => false
  let isCodomainOfArg (target : Nat) (e : Expr) : Bool :=
    isCodomainOfArgAux false target e
  let hasSafeParentWith
      (lookup : Name → Option ConstantInfo)
      (hasName : Name → Bool)
      (name : Name) (cinfo : ConstantInfo) : Bool :=
    -- Reject any declaration flagged as an auxiliary recursor, noConfusion, projection, matcher,
    -- recursor info, or `_unsafe_rec` wrapper.
    if isAuxRecursor env name || isNoConfusion env name ||
       env.isProjectionFn name || Lean.Meta.isMatcherCore env name ||
       (cinfo matches .recInfo _) ||
       (Lean.Compiler.isUnsafeRecName? name).isSome then
      false
    else
      let auxKindOk := match cinfo with
        -- Genuine Lean LCNF compiler auxiliary `defnInfo` decls NEVER have their own `_cstage1`
        -- child, whereas every user-written `unsafe def <safeParent>._closed_99` compiles to one.
        | .defnInfo _ => !hasName (name ++ `_cstage1)
        -- In Lean 4.16.0, compiler-generated unsafe `.axiomInfo` placeholders appear ONLY for
        -- `_elambda_*` (with `isEagerLambdaLiftingName` and a `_cstage1` child) and `_spec_*`
        -- (without `_cstage1`), and never inhabit `False`/`Empty`/`PEmpty`, a `.letE` body,
        -- a `Prop`/predicate binder (`... → Prop`), or an unconstrained polymorphic binder.
        -- A `.bvar` return is ONLY allowed for `_elambda_*` helpers when the referenced binder
        -- is a non-zero `Type`/`Sort u` (`u.isNeverZero`) appearing directly as the codomain of
        -- a later function argument `f : ... → b` (e.g. `splitOraclePair._elambda_1/_2`).
        | .axiomInfo av =>
            let isElambda : Bool :=
              match name with
              | .str _ s =>
                  s.startsWith "_elambda_" &&
                  Lean.Compiler.isEagerLambdaLiftingName name &&
                  hasName (name ++ `_cstage1)
              | _ => false
            let isSpec : Bool :=
              match name with
              | .str _ s =>
                  s.startsWith "_spec_" && !hasName (name ++ `_cstage1)
              | _ => false
            if !isElambda && !isSpec then false
            else
              let (doms, rawBody) := collectForallDoms [] av.type
              let isEmptyTypeHead (t : Expr) : Bool :=
                let tf := auditStripMData (auditStripMData t).getAppFn
                tf.isConstOf ``False || tf.isConstOf ``Empty || tf.isConstOf ``PEmpty
              let rec peelSafeElambdaBody (depth : Nat) : Expr → Option (Nat × Expr)
                | .mdata _ e => peelSafeElambdaBody depth e
                | .letE _ ty _ b _ =>
                    if resultSortIsProp ty || isEmptyTypeHead ty then none
                    else peelSafeElambdaBody (depth + 1) b
                | orig@(.app f _) =>
                    match peelSafeElambdaBody depth f with
                    | some (d, .lam _ ty b _) =>
                        if resultSortIsProp ty || isEmptyTypeHead ty then none
                        else peelSafeElambdaBody (d + 1) b
                    | some (_, _) => some (depth, orig)
                    | none => none
                | e => some (depth, e)
              let peeledOpt : Option (Nat × Expr) :=
                let body := auditStripMData rawBody
                peelSafeElambdaBody 0 body
              match peeledOpt with
              | none => false
              | some (extraDepth, body) =>
                  let bfn := auditStripMData body.getAppFn
                  let badHead := bfn.isConstOf ``False || bfn.isConstOf ``Empty || bfn.isConstOf ``PEmpty ||
                    (bfn matches .letE ..) || (bfn matches .lam ..)
                  let badBVar : Bool :=
                    match bfn with
                    | .bvar idx =>
                        if !isElambda || idx < extraDepth then true
                        else
                          let domIdx := idx - extraDepth
                          let k := doms.length
                          if domIdx >= k then true
                          else
                            let b := k - 1 - domIdx
                            let bDom := auditStripMData (doms[b]!)
                            if resultSortIsProp bDom || !isNonZeroSort bDom then true
                            else
                              let later := (List.range k).drop (b + 1)
                              !(later.any fun j => isCodomainOfArg (j - 1 - b) (doms[j]!))
                    | _ => false
                  !(badHead || badBVar)
        -- Reject `.opaqueInfo`, `.inductInfo`, `.ctorInfo`, `.thmInfo`, `.recInfo`, `.quotInfo`.
        | _ => false
      if !auxKindOk then false
      else
        let base := stripLcnfAux name
        if base == name then false
        else if isSafeParentInfo lookup base then true
        else
          match splitAtMarker base with
          | some (callee, caller) =>
              let callerBase := stripLcnfAux caller
              let calleeOk := isSafeParentInfo lookup (stripLcnfAux callee)
              let callerOk := isSafeParentInfo lookup callerBase ||
                match callerBase with
                | .str p _ => isSafeParentInfo lookup p
                | _ => false
              calleeOk && callerOk
          | none => false
  let hasSafeParent (env : Environment) (name : Name) (cinfo : ConstantInfo) : Bool :=
    hasSafeParentWith env.find? env.contains name cinfo
  let rec stripLamsPure : Expr → Expr
    | .mdata _ e => stripLamsPure e
    | .lam _ _ body _ => stripLamsPure body
    | e => e
  let collectReprInstTargets
      (names : Array Name) (consts : Array ConstantInfo)
      (init : Std.HashMap Name (List Name)) : Std.HashMap Name (List Name) := Id.run do
    let mut m := init
    for j in [:names.size] do
      if j < consts.size then
        match consts[j]! with
        | .defnInfo dv =>
            if dv.safety == .safe then
              let (_, body) := collectForallDoms [] dv.type
              let body := auditStripMData body
              let bfn := auditStripMData body.getAppFn
              let bargs := body.getAppArgs
              if bfn.isConstOf ``Repr && bargs.size >= 1 then
                if let .const targetTy _ := auditStripMData (auditStripMData bargs[0]!).getAppFn then
                  for u in dv.value.getUsedConstants do
                    m := m.insert u (targetTy :: m.getD u [])
        | _ => pure ()
    return m
  let isDerivedReprPartialWith
      (lookup : Name → Option ConstantInfo)
      (reprTargets : Std.HashMap Name (List Name))
      (parent : Name) : Bool :=
    if !parent.hasMacroScopes || !isPrivateName parent || (privateToUserName? parent).isNone then
      false
    else
      match lookup parent with
      | some (.opaqueInfo v) =>
          if v.isUnsafe then false
          else
            let (doms, ret) := collectForallDoms [] v.type
            let ret := auditStripMData ret
            if !ret.isConstOf ``Std.Format || doms.length < 2 then false
            else
              let precDom := auditStripMData doms[doms.length - 1]!
              let tgtDom := auditStripMData doms[doms.length - 2]!
              if !precDom.isConstOf ``Nat then false
              else
                match auditStripMData tgtDom.getAppFn with
                | .const tn _ =>
                    let isInduct := match lookup tn with
                      | some (.inductInfo _) => true
                      | _ => false
                    let nameMatches := match privateToUserName? parent.eraseMacroScopes, tn.eraseMacroScopes with
                      | some (.str rp rs), .str tp ts => rp == tp && rs == "repr" ++ ts
                      | _, _ => false
                    let valIsDefault := (auditStripMData (stripLamsPure v.value).getAppFn).isConstOf ``Inhabited.default
                    let hasMatchingReprInst := (reprTargets.getD parent []).contains tn
                    isInduct && nameMatches && valIsDefault && hasMatchingReprInst
                | _ => false
      | _ => false
  let mut checkedCount : Nat := 0
  let mut forbiddenFound : List String := []
  let mut collectState : CollectAxioms.State := {}
  let modData := env.header.moduleData
  let modNames := env.header.moduleNames
  let csimpState := Lean.Compiler.CSimp.ext.getState env
  let csimpMap := csimpState.map
  let csimpThms := csimpState.thmNames
  for reqMod in requestedMods do
    if !modNames.contains reqMod then
      forbiddenFound := s!"UnbuiltOrUnimportedModule:{reqMod}" :: forbiddenFound
  -- G11b: Classify EVERY loaded module by real disk provenance (`findOLean` vs `findSysroot`).
  let mut isProjectArr : Array Bool := Array.mkEmpty modNames.size
  let mut projectModSet : NameSet := {}
  let mut modIdxMap : Std.HashMap Name Nat := {}
  for idx in [:modNames.size] do
    let modName := modNames[idx]!
    modIdxMap := modIdxMap.insert modName idx
    let isSysroot ← do
      try
        let oleanPath ← findOLean modName
        isUnderSysroot oleanPath
      catch _ => pure false
    let isProj := !isSysroot
    isProjectArr := isProjectArr.push isProj
    if isProj then
      projectModSet := projectModSet.insert modName
      if isCoreNamespace modName then
        forbiddenFound := s!"core_namespace_shadow:{modName}" :: forbiddenFound
  -- G11c: Kernel module import-graph stratification (forbid direct or transitive `Lean`/`Lake`
  -- imports inside `ProofOven.Kernel.*`).
  for idx in [:modNames.size] do
    let modName := modNames[idx]!
    if isProjectArr[idx]! && isKernelMod modName then
      let mut visited : NameSet := {}
      let mut stack : List Name := (modData[idx]!.imports.map (·.module)).toList
      while !stack.isEmpty do
        match stack with
        | [] => break
        | imp :: rest =>
          stack := rest
          if !visited.contains imp then
            visited := visited.insert imp
            if isForbiddenKernelImport imp then
              forbiddenFound := s!"forbidden_kernel_import:{modName}->{imp}" :: forbiddenFound
            else if projectModSet.contains imp then
              if let some impIdx := modIdxMap.get? imp then
                for subImp in modData[impIdx]!.imports do
                  if !visited.contains subImp.module then
                    stack := subImp.module :: stack
  let mut baseImportSet : NameSet := {}
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  let mut projectReprTargets : Std.HashMap Name (List Name) := {}
  for idx in [:modNames.size] do
    if isProjectArr[idx]! then
      projectReprTargets := collectReprInstTargets modData[idx]!.constNames modData[idx]!.constants projectReprTargets
  for idx in [:modNames.size] do
    let modName := modNames[idx]!
    if isProjectArr[idx]! then
      for imp in modData[idx]!.imports do
        if !projectModSet.contains imp.module then
          baseImportSet := baseImportSet.insert imp.module
      -- G11c: Global module-level persistent extension audit for `@[csimp]`, `@[implemented_by]`,
      -- and `@[extern]` across EVERY non-sysroot module (even when targeting sysroot decls!).
      for entry in Lean.Compiler.CSimp.ext.ext.getModuleEntries env idx do
        let ce := match entry with
          | .global e => e
          | .scoped _ e => e
        forbiddenFound := s!"csimp_decl:{ce.fromDeclName}->{ce.toDeclName}({ce.thmName})" :: forbiddenFound
      for (declName, implName) in Lean.Compiler.implementedByAttr.ext.getModuleEntries env idx do
        forbiddenFound := s!"implemented_by:{declName}->{implName}" :: forbiddenFound
      for (declName, _) in Lean.externAttr.ext.getModuleEntries env idx do
        forbiddenFound := s!"extern_decl:{declName}" :: forbiddenFound
      let constNames := modData[idx]!.constNames
      let constants := modData[idx]!.constants
      if constNames.size != constants.size then
        forbiddenFound := s!"corrupt_module_data:{modName}" :: forbiddenFound
      for j in [:constNames.size] do
        let name := constNames[j]!
        if j < constants.size then
          newConstants := newConstants.insert name constants[j]!
        if let some cinfo := env.find? name then
          if let some impl := Lean.Compiler.getImplementedBy? env name then
            forbiddenFound := s!"implemented_by:{name}->{impl}" :: forbiddenFound
          if Lean.isExtern env name then
            forbiddenFound := s!"extern_decl:{name}" :: forbiddenFound
          if csimpMap.contains name || csimpThms.contains name then
            forbiddenFound := s!"csimp_decl:{name}" :: forbiddenFound
          if let .str parent "_unsafe_rec" := name then
            let isSafeDef := match env.find? parent with
              | some (.defnInfo v) => v.safety == .safe
              | _ => false
            if !isSafeDef && !isDerivedReprPartialWith env.find? projectReprTargets parent then
              forbiddenFound := s!"partial_def:{parent}" :: forbiddenFound
          else if cinfo.isPartial then
            forbiddenFound := s!"partial_def:{name}" :: forbiddenFound
          if cinfo.isUnsafe then
            if !hasSafeParent env name cinfo then
              match cinfo with
              | .axiomInfo _ =>
                  forbiddenFound := s!"custom_axiom:{name}" :: forbiddenFound
              | _ =>
                  forbiddenFound := s!"unsafe_decl:{name}" :: forbiddenFound
          else
            match cinfo with
            | .axiomInfo _ =>
                forbiddenFound := s!"custom_axiom:{name}" :: forbiddenFound
            | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
                checkedCount := checkedCount + 1
                let (_, st') := ((CollectAxioms.collect name).run env).run collectState
                collectState := st'
            | _ => pure ()
  for ax in collectState.axioms do
    if !allowed.contains ax then
      forbiddenFound := s!"{ax}" :: forbiddenFound
  -- RT2-4-1: Audit any out-of-`LEAN_PATH` or shadowed `.olean` files discovered anywhere under
  -- `lean_root` directly via `Lean.readModuleData` (BEFORE restricting `searchPathRef` so we can
  -- also identify any sysroot imports needed for kernel replay).
  let csimpExtName := Lean.Compiler.CSimp.ext.ext.name
  let implByExtName := Lean.Compiler.implementedByAttr.ext.name
  let externExtName := Lean.externAttr.ext.name
  let mut extraSysImports : NameSet := {}
  let mut allExtraConsts : Std.HashMap Name ConstantInfo := {}
  for extraPath in extraOleanPaths do
    try
      let (md, _region) ← readModuleData extraPath
      if md.constNames.size != md.constants.size then
        forbiddenFound := s!"corrupt_module_data:{extraPath}" :: forbiddenFound
      for (extName, entries) in md.entries do
        if !entries.isEmpty then
          if extName == csimpExtName then
            forbiddenFound := s!"csimp_decl:extra_olean:{extraPath}" :: forbiddenFound
          else if extName == implByExtName then
            forbiddenFound := s!"implemented_by:extra_olean:{extraPath}" :: forbiddenFound
          else if extName == externExtName then
            forbiddenFound := s!"extern_decl:extra_olean:{extraPath}" :: forbiddenFound
      for imp in md.imports do
        if !projectModSet.contains imp.module then
          let impIsSys ← do
            try
              let op ← findOLean imp.module
              isUnderSysroot op
            catch _ => pure false
          if impIsSys then
            extraSysImports := extraSysImports.insert imp.module
      let mut extraMap : Std.HashMap Name ConstantInfo := {}
      for j in [:md.constNames.size] do
        if j < md.constants.size then
          let n := md.constNames[j]!
          let ci := md.constants[j]!
          extraMap := extraMap.insert n ci
          if let some prev := allExtraConsts.get? n then
            if prev.type != ci.type || prev.value? != ci.value? || prev.levelParams != ci.levelParams then
              forbiddenFound := s!"divergent_extra_olean:{n}" :: forbiddenFound
          else
            allExtraConsts := allExtraConsts.insert n ci
      let lookupExtra (n : Name) : Option ConstantInfo :=
        match extraMap.get? n with
        | some ci => some ci
        | none => env.find? n
      let hasNameExtra (n : Name) : Bool :=
        extraMap.contains n || env.contains n
      let extraReprTargets := collectReprInstTargets md.constNames md.constants projectReprTargets
      let hasSafeParentExtra (name : Name) (cinfo : ConstantInfo) : Bool :=
        hasSafeParentWith lookupExtra hasNameExtra name cinfo
      for j in [:md.constNames.size] do
        if j < md.constants.size then
          let name := md.constNames[j]!
          let cinfo := md.constants[j]!
          if cinfo.getUsedConstantsAsSet.contains ``sorryAx then
            forbiddenFound := "sorryAx" :: forbiddenFound
          if let .str parent "_unsafe_rec" := name then
            let isSafeDef := match lookupExtra parent with
              | some (.defnInfo v) => v.safety == .safe
              | _ => false
            let isDerivedRepr := isDerivedReprPartialWith lookupExtra extraReprTargets parent
            if !isSafeDef && !isDerivedRepr then
              forbiddenFound := s!"partial_def:{parent}" :: forbiddenFound
          else if cinfo.isPartial then
            forbiddenFound := s!"partial_def:{name}" :: forbiddenFound
          if cinfo.isUnsafe then
            if !hasSafeParentExtra name cinfo then
              match cinfo with
              | .axiomInfo _ =>
                  forbiddenFound := s!"custom_axiom:{name}" :: forbiddenFound
              | _ =>
                  forbiddenFound := s!"unsafe_decl:{name}" :: forbiddenFound
          else
            match cinfo with
            | .axiomInfo _ =>
                forbiddenFound := s!"custom_axiom:{name}" :: forbiddenFound
            | _ => pure ()
    catch e =>
      let msg := (toString e).replace "\n" " "
      forbiddenFound := s!"corrupt_extra_olean:{extraPath}:{msg}" :: forbiddenFound
  -- G11a: Full Lean 4 Kernel `.olean` Replay (`lean4checker`-grade verification).
  -- Restrict `searchPathRef` strictly to sysroot paths before loading `baseEnv` so shadowed
  -- core `.olean`s in any project build directory can never contaminate the trusted base environment.
  let origSearchPath ← searchPathRef.get
  let mut sysOnlySearchPath : SearchPath := []
  for p in origSearchPath do
    if (← isUnderSysroot p) then
      sysOnlySearchPath := sysOnlySearchPath ++ [p]
  searchPathRef.set sysOnlySearchPath
  let baseImports : Array Import :=
    if baseImportSet.isEmpty then #[{ module := `Init }]
    else baseImportSet.toArray.map (fun m => { module := m })
  let mut replayedCount : Nat := 0
  let mut envBijectionOk : Bool := true
  let mut rwVerifiedCount : Nat := 0
  let mut checkersVerifiedCount : Nat := 0
  let mut pinnedVerifiedCount : Nat := 0
  let mut missingRwIds : List String := []
  try
    let baseEnv ← importModules baseImports {}
    for (name, _) in newConstants.toList do
      if baseEnv.contains name then
        forbiddenFound := s!"core_constant_shadow:{name}" :: forbiddenFound
    let replayedEnv ← baseEnv.replay newConstants
    replayedCount := newConstants.size
    -- RT3-4-1 Check A: Compiled `canonicalRuleTable` ↔ `expectedRuleIds` ↔ `RewriteSoundness.<id>_sound`
    -- non-triviality audit strictly inside the kernel-replayed `replayedEnv`.
    let tableName := mkMod ["ProofOven", "Kernel", "CryptoExpr", "canonicalRuleTable"]
    let compiledRuleIds : List String :=
      match replayedEnv.find? tableName with
      | some (.defnInfo v) => auditExtractRuleIdsFromExpr replayedEnv v.value
      | _ => []
    if compiledRuleIds.isEmpty then
      envBijectionOk := false
      forbiddenFound := "canonical_table_missing:ProofOven.Kernel.CryptoExpr.canonicalRuleTable" :: forbiddenFound
    else
      let dedupCompiled := compiledRuleIds.eraseDups
      if dedupCompiled.length != compiledRuleIds.length then
        envBijectionOk := false
        forbiddenFound := s!"canonical_table_mismatch:duplicate_entries({compiledRuleIds.length}->{dedupCompiled.length})" :: forbiddenFound
      if compiledRuleIds.length != expectedRuleIds.size then
        envBijectionOk := false
        forbiddenFound := s!"canonical_table_mismatch:len({compiledRuleIds.length}!={expectedRuleIds.size})" :: forbiddenFound
      for rid in expectedRuleIds do
        if !compiledRuleIds.contains rid then
          envBijectionOk := false
          forbiddenFound := s!"canonical_table_mismatch:missing_in_lean:{rid}" :: forbiddenFound
      for rid in dedupCompiled do
        if !expectedRuleIds.contains rid then
          envBijectionOk := false
          forbiddenFound := s!"canonical_table_mismatch:extra_in_lean:{rid}" :: forbiddenFound
    let rwNs := mkMod ["ProofOven", "Metatheory", "RewriteSoundness"]
    let allCheckRuleIds := (expectedRuleIds.toList ++ compiledRuleIds).eraseDups
    for rid in allCheckRuleIds do
      let thmName := Name.str rwNs (rid ++ "_sound")
      match replayedEnv.find? thmName with
      | some (.thmInfo v) =>
          let (hyps, concl) := auditStripBindersCollect [] v.type
          match auditTrivialReason replayedEnv hyps 6 concl with
          | some reason =>
              envBijectionOk := false
              missingRwIds := rid :: missingRwIds
              forbiddenFound := s!"vacuous_soundness_thm:{rid}:{reason}" :: forbiddenFound
          | none =>
              if hyps.any (auditIsAbsurdHyp replayedEnv) then
                envBijectionOk := false
                missingRwIds := rid :: missingRwIds
                forbiddenFound := s!"vacuous_soundness_thm:{rid}:absurd_hyp" :: forbiddenFound
              else if !concl.hasLooseBVars then
                envBijectionOk := false
                missingRwIds := rid :: missingRwIds
                forbiddenFound := s!"vacuous_soundness_thm:{rid}:closed_const_concl" :: forbiddenFound
              else if !auditHasStrictDomainConst concl then
                envBijectionOk := false
                missingRwIds := rid :: missingRwIds
                forbiddenFound := s!"vacuous_soundness_thm:{rid}:no_domain_const" :: forbiddenFound
              else
                rwVerifiedCount := rwVerifiedCount + 1
      | some _ =>
          envBijectionOk := false
          missingRwIds := rid :: missingRwIds
          forbiddenFound := s!"vacuous_soundness_thm:{rid}:not_thm_info" :: forbiddenFound
      | none =>
          envBijectionOk := false
          missingRwIds := rid :: missingRwIds
          forbiddenFound := s!"missing_soundness_thm:{rid}" :: forbiddenFound
    -- RT3-4-1 + Opus R2 Check B: Pinned kernel certificate checker non-degeneracy audit.
    for chkName in pinnedCheckers do
      match replayedEnv.find? chkName with
      | some ci =>
          if auditIsDegenerateChecker replayedEnv ci then
            forbiddenFound := s!"degenerate_kernel_checker:{chkName}" :: forbiddenFound
          else
            checkersVerifiedCount := checkersVerifiedCount + 1
      | none =>
          forbiddenFound := s!"missing_kernel_checker:{chkName}" :: forbiddenFound
    -- RT3-4-1 + Opus R2 Check C: Pinned kernel soundness theorems (hardcoded manifest, independent
    -- of editable `AxiomAudit.lean`) — must exist as `.thmInfo`, reference paired checker in
    -- hypotheses, and prove a non-trivial domain-bearing conclusion.
    for (thmName, chkName) in pinnedSoundnessThms do
      match replayedEnv.find? thmName with
      | some (.thmInfo v) =>
          let (hyps, concl) := auditStripBindersCollect [] v.type
          let hypUsesChk := hyps.any fun h => h.getUsedConstants.contains chkName
          if !hypUsesChk then
            forbiddenFound := s!"unlinked_kernel_soundness_thm:{thmName}:{chkName}" :: forbiddenFound
          else
            match auditTrivialReason replayedEnv hyps 6 concl with
            | some reason =>
                forbiddenFound := s!"vacuous_soundness_thm:{thmName}:{reason}" :: forbiddenFound
            | none =>
                if hyps.any (auditIsAbsurdHyp replayedEnv) then
                  forbiddenFound := s!"vacuous_soundness_thm:{thmName}:absurd_hyp" :: forbiddenFound
                else if !concl.hasLooseBVars then
                  forbiddenFound := s!"vacuous_soundness_thm:{thmName}:closed_const_concl" :: forbiddenFound
                else if !auditHasStrictDomainConst concl then
                  forbiddenFound := s!"vacuous_soundness_thm:{thmName}:no_domain_const" :: forbiddenFound
                else
                  pinnedVerifiedCount := pinnedVerifiedCount + 1
      | some _ =>
          forbiddenFound := s!"vacuous_soundness_thm:{thmName}:not_thm_info" :: forbiddenFound
      | none =>
          forbiddenFound := s!"missing_kernel_soundness_thm:{thmName}" :: forbiddenFound
    for thmName in pinnedStandaloneThms do
      match replayedEnv.find? thmName with
      | some (.thmInfo v) =>
          let (hyps, concl) := auditStripBindersCollect [] v.type
          match auditTrivialReason replayedEnv hyps 6 concl with
          | some reason =>
              forbiddenFound := s!"vacuous_soundness_thm:{thmName}:{reason}" :: forbiddenFound
          | none =>
              if hyps.any (auditIsAbsurdHyp replayedEnv) then
                forbiddenFound := s!"vacuous_soundness_thm:{thmName}:absurd_hyp" :: forbiddenFound
              else if !auditHasStrictDomainConst concl then
                forbiddenFound := s!"vacuous_soundness_thm:{thmName}:no_domain_const" :: forbiddenFound
              else
                pinnedVerifiedCount := pinnedVerifiedCount + 1
      | some _ =>
          forbiddenFound := s!"vacuous_soundness_thm:{thmName}:not_thm_info" :: forbiddenFound
      | none =>
          forbiddenFound := s!"missing_kernel_soundness_thm:{thmName}" :: forbiddenFound
    -- RT3-4-1 + Opus R2 Check D: Blanket sweep over EVERY `*_sound` theorem in `ProofOven.Kernel.*`
    -- and `ProofOven.Metatheory.*` inside `newConstants` to reject ANY vacuous soundness theorem.
    for (name, ci) in newConstants.toList do
      let ns := name.toString
      if (ns.startsWith "ProofOven.Kernel." || ns.startsWith "ProofOven.Metatheory.") && ns.endsWith "_sound" then
        match ci with
        | .thmInfo v =>
            let (hyps, concl) := auditStripBindersCollect [] v.type
            if let some reason := auditTrivialReason replayedEnv hyps 6 concl then
              forbiddenFound := s!"vacuous_soundness_thm:{ns}:{reason}" :: forbiddenFound
            else if hyps.any (auditIsAbsurdHyp replayedEnv) then
              forbiddenFound := s!"vacuous_soundness_thm:{ns}:absurd_hyp" :: forbiddenFound
        | _ => pure ()
    if !allExtraConsts.isEmpty then
      let mut extraReplayConsts : Std.HashMap Name ConstantInfo := {}
      for (name, cinfo) in allExtraConsts.toList do
        if let some existing := replayedEnv.find? name then
          if existing.type != cinfo.type || existing.value? != cinfo.value? || existing.levelParams != cinfo.levelParams then
            forbiddenFound := s!"divergent_extra_olean:{name}" :: forbiddenFound
        else
          extraReplayConsts := extraReplayConsts.insert name cinfo
      let mut extraReplayedEnv := replayedEnv
      if !extraReplayConsts.isEmpty then
        let mut combinedSys := baseImportSet
        for m in extraSysImports.toList do
          combinedSys := combinedSys.insert m
        let extraBaseEnv ←
          if combinedSys.size == baseImportSet.size then
            pure replayedEnv
          else
            let eb ← importModules (combinedSys.toArray.map (fun m => { module := m })) {}
            eb.replay newConstants
        extraReplayedEnv ← extraBaseEnv.replay extraReplayConsts
      -- Run CollectAxioms.collect uniformly over ALL extra .olean constants (`audit.rs` §5 #1).
      let mut extraCollectState : CollectAxioms.State := {}
      for (name, cinfo) in allExtraConsts.toList do
        match cinfo with
        | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
            if extraReplayConsts.contains name then
              checkedCount := checkedCount + 1
            let (_, st') := ((CollectAxioms.collect name).run extraReplayedEnv).run extraCollectState
            extraCollectState := st'
        | _ => pure ()
      for ax in extraCollectState.axioms do
        if !allowed.contains ax then
          forbiddenFound := s!"{ax}" :: forbiddenFound
  catch e =>
    envBijectionOk := false
    let msg := (toString e).replace "\n" " "
    forbiddenFound := s!"kernel_replay_failed:{msg}" :: forbiddenFound
  IO.println s!"AUDIT_ENV_CHECKED|{checkedCount}"
  IO.println s!"AUDIT_ENV_MODS|{requestedMods.size}"
  IO.println s!"AUDIT_ENV_REPLAYED|{replayedCount}"
  IO.println s!"AUDIT_ENV_BIJECTION_OK|{envBijectionOk}"
  IO.println s!"AUDIT_ENV_RW_VERIFIED|{rwVerifiedCount}"
  IO.println s!"AUDIT_ENV_CHECKERS_VERIFIED|{checkersVerifiedCount}"
  IO.println s!"AUDIT_ENV_PINNED_VERIFIED|{pinnedVerifiedCount}"
  for rid in missingRwIds.eraseDups do
    IO.println s!"AUDIT_ENV_MISSING_RW|{rid}"
  for f in forbiddenFound.eraseDups do
    IO.println s!"AUDIT_ENV_FORBIDDEN|{f}"
"#,
        );

        let (ok, stdout, stderr, _) = run_lake_env_lean_stdin(lean_root, &snippet)?;
        let combined = format!("{stdout}\n{stderr}");
        if !ok {
            let tag = if combined.contains("unknown module") || combined.contains(".olean") {
                "UnbuiltOrUnimportedModule: "
            } else {
                ""
            };
            return Err(format!(
                "E_LEAN_AXIOM_AUDIT_FAIL: {tag}pure-data `importModules` Environment audit failed:\n{combined}"
            ));
        }

        let mut env_checked: usize = 0;
        let mut env_mods: usize = 0;
        let mut env_replayed: usize = 0;
        let mut env_bijection_ok: bool = false;
        let mut env_rw_verified: usize = 0;
        let mut env_checkers_verified: usize = 0;
        let mut env_pinned_verified: usize = 0;
        let mut missing_set: BTreeSet<String> = missing_lean_proofs.into_iter().collect();
        for line in stdout.lines() {
            if let Some(cnt) = line.strip_prefix("AUDIT_ENV_CHECKED|") {
                env_checked = cnt.trim().parse().unwrap_or(0);
            } else if let Some(cnt) = line.strip_prefix("AUDIT_ENV_MODS|") {
                env_mods = cnt.trim().parse().unwrap_or(0);
            } else if let Some(cnt) = line.strip_prefix("AUDIT_ENV_REPLAYED|") {
                env_replayed = cnt.trim().parse().unwrap_or(0);
            } else if let Some(flag) = line.strip_prefix("AUDIT_ENV_BIJECTION_OK|") {
                env_bijection_ok = flag.trim() == "true";
            } else if let Some(cnt) = line.strip_prefix("AUDIT_ENV_RW_VERIFIED|") {
                env_rw_verified = cnt.trim().parse().unwrap_or(0);
            } else if let Some(cnt) = line.strip_prefix("AUDIT_ENV_CHECKERS_VERIFIED|") {
                env_checkers_verified = cnt.trim().parse().unwrap_or(0);
            } else if let Some(cnt) = line.strip_prefix("AUDIT_ENV_PINNED_VERIFIED|") {
                env_pinned_verified = cnt.trim().parse().unwrap_or(0);
            } else if let Some(rid) = line.strip_prefix("AUDIT_ENV_MISSING_RW|") {
                let r = rid.trim();
                if !r.is_empty() {
                    missing_set.insert(r.to_string());
                }
            } else if let Some(forb) = line.strip_prefix("AUDIT_ENV_FORBIDDEN|") {
                let f = forb.trim();
                if !f.is_empty() {
                    forbidden_axioms.insert(f.to_string());
                }
            }
        }
        missing_lean_proofs = missing_set.into_iter().collect();
        if env_checked == 0 || env_mods != requested_modules.len() {
            forbidden_axioms.insert("LeanEnvAuditEmpty".to_string());
        }
        let has_replay_err = forbidden_axioms
            .iter()
            .any(|f| f.starts_with("kernel_replay_failed:"));
        if env_replayed == 0 && !has_replay_err {
            forbidden_axioms.insert("kernel_replay_failed:no_constants_replayed".to_string());
        }
        if !env_bijection_ok || env_rw_verified != EXPECTED_REWRITE_RULE_COUNT {
            bijection_ok = false;
            if !has_replay_err
                && !forbidden_axioms.iter().any(|f| {
                    f.starts_with("vacuous_soundness_thm:")
                        || f.starts_with("missing_soundness_thm:")
                        || f.starts_with("canonical_table_")
                })
            {
                forbidden_axioms.insert(format!(
                    "compiled_bijection_unverified:{env_rw_verified}/{EXPECTED_REWRITE_RULE_COUNT}"
                ));
            }
        }
        if env_checkers_verified != PINNED_KERNEL_CHECKERS.len()
            && !has_replay_err
            && !forbidden_axioms.iter().any(|f| {
                f.starts_with("degenerate_kernel_checker:")
                    || f.starts_with("missing_kernel_checker:")
            })
        {
            forbidden_axioms.insert(format!(
                "kernel_checkers_unverified:{env_checkers_verified}/{}",
                PINNED_KERNEL_CHECKERS.len()
            ));
        }
        let expected_pinned_total =
            PINNED_KERNEL_SOUNDNESS_THEOREMS.len() + PINNED_STANDALONE_SOUNDNESS_THEOREMS.len();
        if env_pinned_verified != expected_pinned_total
            && !has_replay_err
            && !forbidden_axioms.iter().any(|f| {
                f.starts_with("missing_kernel_soundness_thm:")
                    || f.starts_with("unlinked_kernel_soundness_thm:")
                    || f.starts_with("vacuous_soundness_thm:")
            })
        {
            forbidden_axioms.insert(format!(
                "kernel_soundness_theorems_unverified:{env_pinned_verified}/{expected_pinned_total}"
            ));
        }
    }

    let forbidden_vec: Vec<String> = forbidden_axioms.into_iter().collect();
    let passed = bijection_ok && forbidden_vec.is_empty() && !checked_theorems.is_empty();

    Ok(AxiomAuditReport {
        bijection_ok,
        missing_lean_proofs,
        extra_lean_proofs,
        forbidden_axioms: forbidden_vec,
        checked_theorems,
        passed,
    })
}
