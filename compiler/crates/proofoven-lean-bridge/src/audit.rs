use crate::runner::{
    find_forbidden_axioms, find_lake, parse_printed_axioms, path_with_lake_dir,
    run_lake_env_lean_stdin, validate_lean_root,
};
use crate::AxiomAuditReport;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Strip Lean 4 line comments (`--`), nested block comments (`/- ... -/`), and string literals
/// so lexical scans for `sorry`, `axiom`, and `theorem` do not trigger inside documentation or prose.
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

        if bytes[i] == b'"' {
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    if bytes[i] == b'\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            out.push(' ');
            continue;
        }

        let ch = src[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }

    out
}

fn is_ident_char(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_' || ch == '.' || ch == '\''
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

        // Skip `theorem` mentions inside `where` / expressions that are not declarations.
        let mut idx = 0usize;
        while idx < tokens.len()
            && matches!(
                tokens[idx],
                "private" | "protected" | "noncomputable" | "@[simp]" | "@[inline]"
            )
        {
            idx += 1;
        }
        if tokens.get(idx) == Some(&"theorem") {
            if let Some(name_tok) = tokens.get(idx + 1) {
                let name = name_tok
                    .chars()
                    .take_while(|&c| is_ident_char(c))
                    .collect::<String>();
                if !name.is_empty() && tokens.first() != Some(&"private") {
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
        let mut idx = 0usize;
        while idx < tokens.len()
            && matches!(
                tokens[idx],
                "private" | "protected" | "noncomputable" | "@[simp]" | "@[inline]"
            )
        {
            idx += 1;
        }
        if tokens.get(idx) == Some(&"axiom") {
            if let Some(name_tok) = tokens.get(idx + 1) {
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

/// Canonical rewrite rule count enforced across `proofoven-rewrite::all_rules()`,
/// `ProofOven.Kernel.CryptoExpr.canonicalRuleTable`, and `RewriteSoundness.lean`.
pub const EXPECTED_REWRITE_RULE_COUNT: usize = 152;

/// Audit `#print axioms` hygiene across `ProofOven.Kernel` (and `ProofOven.Metatheory` if built)
/// plus the 1-to-1 152-rule bijection between `proofoven-rewrite` and `RewriteSoundness.lean`.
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

    // Ensure Lake build artifacts are up to date before running `#print axioms`.
    run_lake_build(lean_root)?;

    // PC-06: scan EVERY ProofOven module (Kernel, Metatheory, Measure, Quantum,
    // DensitySem, Interop and root modules), not just Kernel/Metatheory.
    let mut theorem_files = Vec::new();
    collect_lean_files(&lean_root.join("ProofOven"), &mut theorem_files);

    let mut module_imports = BTreeSet::new();
    let root_bfs = [
        ("ProofOven/Kernel.lean", "ProofOven.Kernel"),
        ("ProofOven/Metatheory.lean", "ProofOven.Metatheory"),
        ("ProofOven/Measure.lean", "ProofOven.Measure"),
        ("ProofOven/Quantum.lean", "ProofOven.Quantum"),
        ("ProofOven/DensitySem.lean", "ProofOven.DensitySem"),
        ("ProofOven/Interop.lean", "ProofOven.Interop"),
    ];
    for (rel, module_name) in root_bfs {
        if lean_root.join(rel).is_file() {
            module_imports.insert(module_name.to_string());
        }
    }
    if module_imports.is_empty() {
        module_imports.insert("ProofOven.Kernel".to_string());
    }
    let imports: Vec<String> = module_imports.into_iter().collect();

    let mut checked_theorems = Vec::new();
    let mut seen_theorems = BTreeSet::new();
    for file in theorem_files {
        let src = fs::read_to_string(&file)
            .map_err(|e| format!("failed reading {}: {e}", file.display()))?;
        if contains_sorry_token(&src) {
            forbidden_axioms.insert("sorryAx".to_string());
        }
        for ax in extract_declared_axioms(&src) {
            // Declared custom axioms are forbidden regardless of whether any theorem
            // currently references them; report them by qualified name.
            forbidden_axioms.insert(ax);
        }
        for thm in extract_qualified_theorems(&src) {
            if seen_theorems.insert(thm.clone()) {
                checked_theorems.push(thm);
            }
        }
    }

    if !checked_theorems.is_empty() {
        let mut snippet = String::new();
        for imp in &imports {
            snippet.push_str(&format!("import {imp}\n"));
        }
        snippet.push('\n');
        for thm in &checked_theorems {
            snippet.push_str(&format!("#print axioms {thm}\n"));
        }

        let (ok, stdout, stderr, _) = run_lake_env_lean_stdin(lean_root, &snippet)?;
        let combined = format!("{stdout}\n{stderr}");
        if !ok {
            return Err(format!(
                "E_LEAN_AXIOM_AUDIT_FAIL: `#print axioms` runner failed:\n{combined}"
            ));
        }

        let (axioms_used, _) = parse_printed_axioms(&combined);
        for ax in find_forbidden_axioms(&axioms_used) {
            forbidden_axioms.insert(ax);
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
