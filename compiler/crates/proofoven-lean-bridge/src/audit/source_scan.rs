//! Source-level Lean 4 scanners for `sorry`/`admit`, theorems, axioms, forbidden
//! escape-hatch keywords, and workspace `.lean` file enumeration.

use super::lexer::{is_ident_char, strip_comments_and_strings, strip_decl_modifiers};
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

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

pub(crate) fn collect_all_workspace_lean_files(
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

pub(crate) fn collect_lean_files(dir: &Path, out: &mut Vec<PathBuf>) {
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
