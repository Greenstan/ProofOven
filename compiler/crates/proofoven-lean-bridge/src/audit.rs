use crate::runner::{
    find_lake, path_with_lake_dir, run_lake_env_lean_stdin, validate_lean_root,
};
use crate::AxiomAuditReport;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Strip Lean 4 line comments (`--`), nested block comments (`/- ... -/`), string literals
/// (`"..."`), and char literals (`'...'`, including `'"'` and `'\\''`) so lexical scans for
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
                let ch = src[i..].chars().next().unwrap();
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

        // Lean 4 raw string literals (`r#"..."#`, `r##"..."##`, etc.): must be handled before
        // bare `"` so `def s := r#"""#` can never blind the source keyword scanner.
        if bytes[i] == b'r' {
            let prev_is_ident = out
                .chars()
                .next_back()
                .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '\'');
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
            // literals like `'"'`, nested strings, comments, or nested `{ ... }`), so a raw
            // quote scanner must NEVER terminate the string early at `'"'`.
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
                .is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '\'');
            if !prev_is_ident {
                if let Some(after) = skip_lean_char_literal(src, i) {
                    i = after;
                    out.push(' ');
                    continue;
                }
            }
        }

        let ch = src[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }

    out
}

/// Skip a Lean 4 raw string literal `r#*"..."#*` starting at `start` (pointing at `r`),
/// returning the byte offset immediately after the closing `"#*` if matched.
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
    if hashes == 0 || bytes.get(i) != Some(&b'"') {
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
                } else if bytes[i] == b'"' {
                    let nested_interp = i > 0 && bytes[i - 1] == b'!';
                    i = skip_lean_string_literal(src, i, nested_interp, out);
                } else if bytes[i] == b'\'' {
                    if let Some(after) = skip_lean_char_literal(src, i) {
                        i = after;
                    } else {
                        i += 1;
                    }
                } else if src[i..].starts_with('\u{00ab}') {
                    i += '\u{00ab}'.len_utf8();
                    while i < bytes.len() {
                        if src[i..].starts_with('\u{00bb}') {
                            i += '\u{00bb}'.len_utf8();
                            break;
                        }
                        let ch = src[i..].chars().next().unwrap();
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
        // AUD-LEAN-02: Parse arbitrary `@[...]` attribute blocks and modifiers before `axiom`.
        let (decl_rest, _is_private) = strip_decl_modifiers(trimmed);
        let decl_tokens: Vec<&str> = decl_rest.split_whitespace().collect();
        if decl_tokens.first() == Some(&"axiom") {
            if let Some(name_tok) = decl_tokens.get(1) {
                let name = name_tok
                    .chars()
                    .take_while(|&c| is_ident_char(c))
                    .collect::<String>();
                if !name.is_empty() {
                    let ns_parts: Vec<&str> = scopes
                        .iter()
                        .filter_map(|s| match s {
                            Scope::Namespace(ns) => Some(ns.as_str()),
                            _ => None,
                        })
                        .collect();
                    if ns_parts.is_empty() {
                        axioms.push(name);
                    } else {
                        axioms.push(format!("{}.{}", ns_parts.join("."), name));
                    }
                }
            }
        }
    }
    axioms.sort();
    axioms.dedup();
    axioms
}

fn collect_all_workspace_lean_files(lean_root: &Path, dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|x| x.path())).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if name == ".lake" || name == "Tests" {
                continue;
            }
            collect_all_workspace_lean_files(lean_root, &path, out);
        } else if path.extension().is_some_and(|ext| ext == "lean") {
            let fname = path.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if dir == lean_root && fname == "lakefile.lean" {
                continue;
            }
            out.push(path);
        }
    }
}

/// RT3-W1-02: Scan comment/string/guillemet-stripped Lean 4 source for forbidden trust-base
/// escape-hatch keywords (`unsafe`, `partial`, `implemented_by`, `extern`, `csimp`, `native_decide`).
fn extract_forbidden_source_keywords(lean_source: &str) -> Vec<String> {
    let cleaned = strip_comments_and_strings(lean_source);
    let mut hits = BTreeSet::new();
    let mut tok = String::new();
    let check_tok = |t: &str, hits: &mut BTreeSet<String>| {
        match t {
            "unsafe" | "partial" | "implemented_by" | "extern" | "csimp" | "native_decide" => {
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

fn olean_exists_for_module(lean_root: &Path, parts: &[String]) -> bool {
    let mut rel = PathBuf::new();
    for p in parts {
        rel.push(p);
    }
    rel.set_extension("olean");
    lean_root.join(".lake/build/lib").join(&rel).is_file()
        || lean_root.join(".lake/build/lib/lean").join(&rel).is_file()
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

    let (mut bijection_ok, missing_lean_proofs, extra_lean_proofs) =
        compute_bijection(&rust_ids, &lean_ids);
    if rust_ids.len() != EXPECTED_REWRITE_RULE_COUNT
        || all_rules_count < EXPECTED_REWRITE_RULE_COUNT
        || crypto_expr_table_count != EXPECTED_REWRITE_RULE_COUNT
    {
        bijection_ok = false;
    }

    // Ensure Lake build artifacts are up to date before loading compiled `.olean`s.
    run_lake_build(lean_root)?;

    // RT3-W1-02: Also scan EVERY `.lean` file in `lean_root` (excluding `.lake/` and `Tests/`)
    // for forbidden escape hatches (`sorry`, `admit`, `axiom`, `unsafe`, `partial`,
    // `implemented_by`, `extern`, `csimp`, `native_decide`) so non-`ProofOven.*` local libraries,
    // user-written `unsafe def <safeParent>._closed_*`, and macro-generated `partial def repr*`
    // can NEVER bypass `oven audit-axioms`.
    let mut all_workspace_files = Vec::new();
    collect_all_workspace_lean_files(lean_root, lean_root, &mut all_workspace_files);
    for file in &all_workspace_files {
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
    }

    // W1-P2-16: Discover EVERY `.lean` file under `lean/ProofOven/**` (zero unimported loophole)
    // and convert EVERY discovered file into its Lean module name.
    let mut theorem_files = Vec::new();
    collect_lean_files(&lean_root.join("ProofOven"), &mut theorem_files);
    if theorem_files.is_empty() {
        return Err(format!(
            "E_LEAN_AXIOM_AUDIT_FAIL: UnbuiltOrUnimportedModule: no `.lean` files found under {}",
            lean_root.join("ProofOven").display()
        ));
    }

    // W1-P2-16 + RT4-W1-01: Require EVERY `.lean` file in `lean_root` (excluding `.lake/` and
    // `Tests/`, so stray local libraries like `Evil.lean` cannot evade Environment auditing) to
    // have a compiled `.olean` and be loaded into `Lean.importModules`.
    let mut module_parts_list: Vec<(String, Vec<String>)> =
        Vec::with_capacity(all_workspace_files.len());
    let mut unbuilt_modules: Vec<String> = Vec::new();
    let mut checked_theorems = Vec::new();
    let mut seen_theorems = BTreeSet::new();

    for file in &all_workspace_files {
        let parts = lean_file_to_module_parts(lean_root, file)?;
        let mod_name = parts.join(".");
        if !olean_exists_for_module(lean_root, &parts) {
            unbuilt_modules.push(mod_name.clone());
        }
        module_parts_list.push((mod_name, parts));

        let src = fs::read_to_string(file)
            .map_err(|e| format!("failed reading {}: {e}", file.display()))?;
        for thm in extract_qualified_theorems(&src) {
            if seen_theorems.insert(thm.clone()) {
                checked_theorems.push(thm);
            }
        }
    }

    // W1-P2-16 + RT4-W1-01: Fail closed if ANY workspace `.lean` file (outside `.lake/` and
    // `Tests/`) was not compiled into an `.olean` by `lake build`.
    if !unbuilt_modules.is_empty() {
        return Err(format!(
            "E_LEAN_AXIOM_AUDIT_FAIL: UnbuiltOrUnimportedModule: discovered `.lean` file(s) in lean workspace have no compiled `.olean` after `lake build`: {}",
            unbuilt_modules.join(", ")
        ));
    }

    // W1-P2-15 + W1-P2-16 + W1-P2-17:
    // NEVER `import ProofOven.*` into the audit elaborator (prevents macro/notation/#eval/#print
    // hijacking from any ProofOven module). Only `import Lean`, and load EVERY discovered
    // `ProofOven.*` `.olean` as pure data via `Lean.importModules`.
    // Inspect EVERY constant defined in EVERY `ProofOven.*` module for:
    //   - `@[implemented_by]` (`Lean.Compiler.getImplementedBy?`)
    //   - `@[extern]` (`Lean.isExtern`)
    //   - `partial def` (`._unsafe_rec` whose parent is not a safe `defnInfo` or derived `Repr`)
    //   - custom axioms (`.axiomInfo`, safe or unsafe)
    //   - user-written `unsafe` declarations (`private unsafe def`, `unsafe def _foo`, etc.),
    //     distinguishing genuine LCNF compiler aux constants belonging to safe parents
    //   - transitive axiom collection via `CollectAxioms.collect` (allowing only
    //     `propext`, `Classical.choice`, `Quot.sound`).
    {
        let mod_entries: Vec<String> = module_parts_list
            .iter()
            .map(|(_, parts)| {
                let elems = parts
                    .iter()
                    .map(|p| escape_lean_str(p))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("    mkMod [{elems}]")
            })
            .collect();

        let mut snippet = String::new();
        snippet.push_str("import Lean\nopen Lean in\n#eval show IO Unit from do\n");
        snippet.push_str("  initSearchPath (← findSysroot)\n");
        snippet.push_str("  let mkMod (parts : List String) : Name :=\n");
        snippet.push_str("    parts.foldl Name.str Name.anonymous\n");
        snippet.push_str("  let requestedMods : Array Name := #[\n");
        snippet.push_str(&mod_entries.join(",\n"));
        snippet.push_str("\n  ]\n");
        snippet.push_str(
            r#"  let mods : Array Import := requestedMods.map (fun m => { module := m })
  let env ← importModules mods {}
  let isStdOrCoreMod (modName : Name) : Bool :=
    let ms := modName.toString
    ms == "Init" || ms.startsWith "Init." ||
    ms == "Std" || ms.startsWith "Std." ||
    ms == "Lean" || ms.startsWith "Lean." ||
    ms == "Lake" || ms.startsWith "Lake."
  let isProjectMod (modName : Name) : Bool := !isStdOrCoreMod modName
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
  let isSafeConst (env : Environment) (n : Name) : Bool :=
    match env.find? n with
    | some ci => !ci.isUnsafe
    | none => false
  let hasSafeParent (env : Environment) (name : Name) (cinfo : ConstantInfo) : Bool :=
    -- Genuine Lean LCNF compiler auxiliary `defnInfo` decls NEVER have their own `_cstage1`
    -- child, whereas every user-written `unsafe def <safeParent>._closed_99` compiles to one.
    let isUserUnsafeDefn := match cinfo with
      | .defnInfo _ => env.contains (name ++ `_cstage1)
      | _ => false
    if isUserUnsafeDefn then false
    else
      let base := stripLcnfAux name
      if base == name then false
      else if isSafeConst env base then true
      else
        match splitAtMarker base with
        | some (callee, caller) =>
            let callerBase := stripLcnfAux caller
            let calleeOk := isSafeConst env (stripLcnfAux callee)
            let callerOk := isSafeConst env callerBase ||
              match callerBase with
              | .str p _ => isSafeConst env p
              | _ => false
            calleeOk && callerOk
        | none =>
            match base with
            | .str p _ => isSafeConst env p
            | _ => false
  let isDerivedReprPartial (env : Environment) (parent : Name) : Bool :=
    if !parent.hasMacroScopes then false
    else if !parent.toString.startsWith "_private." then false
    else
      match env.find? parent with
      | some (.opaqueInfo v) =>
          let erased := parent.eraseMacroScopes
          let lastIsRepr := match erased with
            | .str _ s => s.startsWith "repr"
            | _ => false
          let returnsFormat := v.type.getForallBody.isConstOf ``Std.Format
          lastIsRepr && returnsFormat
      | _ => false
  let mut checkedCount : Nat := 0
  let mut forbiddenFound : List String := []
  let mut collectState : CollectAxioms.State := {}
  let modData := env.header.moduleData
  let modNames := env.header.moduleNames
  let csimpMap := (Lean.Compiler.CSimp.ext.getState env).map
  for reqMod in requestedMods do
    if !modNames.contains reqMod then
      forbiddenFound := s!"UnbuiltOrUnimportedModule:{reqMod}" :: forbiddenFound
  for idx in [:modNames.size] do
    let modName := modNames[idx]!
    if isProjectMod modName then
      for name in modData[idx]!.constNames do
        if let some cinfo := env.find? name then
          if let some impl := Lean.Compiler.getImplementedBy? env name then
            forbiddenFound := s!"implemented_by:{name}->{impl}" :: forbiddenFound
          if Lean.isExtern env name then
            forbiddenFound := s!"extern_decl:{name}" :: forbiddenFound
          if csimpMap.contains name then
            forbiddenFound := s!"csimp_decl:{name}" :: forbiddenFound
          if let .str parent "_unsafe_rec" := name then
            let isSafeDef := match env.find? parent with
              | some (.defnInfo v) => v.safety == .safe
              | _ => false
            if !isSafeDef && !isDerivedReprPartial env parent then
              forbiddenFound := s!"partial_def:{parent}" :: forbiddenFound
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
  IO.println s!"AUDIT_ENV_CHECKED|{checkedCount}"
  IO.println s!"AUDIT_ENV_MODS|{requestedMods.size}"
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
        for line in stdout.lines() {
            if let Some(cnt) = line.strip_prefix("AUDIT_ENV_CHECKED|") {
                env_checked = cnt.trim().parse().unwrap_or(0);
            } else if let Some(cnt) = line.strip_prefix("AUDIT_ENV_MODS|") {
                env_mods = cnt.trim().parse().unwrap_or(0);
            } else if let Some(forb) = line.strip_prefix("AUDIT_ENV_FORBIDDEN|") {
                let f = forb.trim();
                if !f.is_empty() {
                    forbidden_axioms.insert(f.to_string());
                }
            }
        }
        if env_checked == 0 || env_mods != module_parts_list.len() {
            forbidden_axioms.insert("LeanEnvAuditEmpty".to_string());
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
