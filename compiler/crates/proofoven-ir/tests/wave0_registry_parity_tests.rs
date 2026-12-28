use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use proofoven_ir::diag_registry::{
    lookup_diagnostic, render_diagnostics_markdown, DiagnosticCategory, DiagnosticStatus,
    DIAGNOSTIC_REGISTRY,
};
use proofoven_ir::primitives::{
    all_primitive_meta, all_primitives, lookup_primitive, lookup_primitive_meta,
    lookup_primitive_or_alias, PrimitiveStatus, SecurityStatus,
};

fn repo_root() -> PathBuf {
    // CARGO_MANIFEST_DIR = <repo>/compiler/crates/proofoven-ir
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .and_then(Path::parent)
        .expect("resolve repo root from CARGO_MANIFEST_DIR")
        .to_path_buf()
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for p in paths {
        if p.is_dir() {
            collect_rs_files(&p, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(p);
        }
    }
}

/// Extract quoted diagnostic code literals (`E_*`, `W_*`, `BRK-*`) from a Rust source file,
/// skipping `#[cfg(test)]` tails and single-line comments.
fn extract_emitted_codes_from_source(source: &str) -> Vec<String> {
    let mut codes = Vec::new();
    for raw_line in source.lines() {
        if raw_line.contains("#[cfg(test)]") {
            break;
        }
        let trimmed = raw_line.trim_start();
        if trimmed.starts_with("//") {
            continue;
        }
        let bytes = raw_line.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] == b'"' {
                let start = i + 1;
                let mut end = start;
                while end < bytes.len() {
                    if bytes[end] == b'\\' && end + 1 < bytes.len() {
                        end += 2;
                        continue;
                    }
                    if bytes[end] == b'"' {
                        break;
                    }
                    end += 1;
                }
                if end < bytes.len() {
                    let lit = &raw_line[start..end];
                    if let Some(code) = extract_leading_diag_code(lit) {
                        codes.push(code);
                    }
                    // Also handle embedded escaped literals such as Lean `throwError \"E_LEAN_...: ...\"`
                    for piece in lit.split("\\\"") {
                        if let Some(code) = extract_leading_diag_code(piece) {
                            codes.push(code);
                        }
                    }
                    i = end + 1;
                    continue;
                }
            }
            i += 1;
        }
    }
    codes
}

fn extract_leading_diag_code(s: &str) -> Option<String> {
    let is_prefix = s.starts_with("E_") || s.starts_with("W_") || s.starts_with("BRK-");
    if !is_prefix {
        return None;
    }
    let bytes = s.as_bytes();
    let mut end = 0;
    while end < bytes.len() {
        let b = bytes[end];
        let valid = if s.starts_with("BRK-") {
            b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'-' || b == b'_'
        } else {
            b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_'
        };
        if valid {
            end += 1;
        } else {
            break;
        }
    }
    // Must end at string end, ':', or whitespace so format templates or identifiers are not misread.
    if end < bytes.len() && !matches!(bytes[end], b':' | b' ' | b'\t') {
        return None;
    }
    let token = &s[..end];
    if token.len() < 4 {
        return None;
    }
    // Skip bare prefix-matching tokens that construct or filter wildcard families.
    if matches!(token, "E_DET" | "E_ATK" | "W_KEY_") {
        return None;
    }
    // Must contain at least one uppercase letter after the prefix.
    let rest = if let Some(r) = token.strip_prefix("BRK-") {
        r
    } else {
        &token[2..]
    };
    if !rest.bytes().any(|b| b.is_ascii_uppercase() || b.is_ascii_digit()) {
        return None;
    }
    Some(token.to_string())
}

#[test]
fn test_diagnostic_registry_uniqueness_and_invariants() {
    assert!(
        DIAGNOSTIC_REGISTRY.len() >= 200,
        "expected comprehensive diagnostic registry (>= 200 entries), got {}",
        DIAGNOSTIC_REGISTRY.len()
    );

    let mut seen = BTreeSet::new();
    for spec in DIAGNOSTIC_REGISTRY {
        assert!(
            seen.insert(spec.code),
            "duplicate diagnostic code in DIAGNOSTIC_REGISTRY: {}",
            spec.code
        );
        assert!(!spec.code.is_empty(), "diagnostic code must not be empty");
        assert!(
            !spec.emitter_crate.is_empty(),
            "emitter_crate empty for {}",
            spec.code
        );
        assert!(!spec.meaning.is_empty(), "meaning empty for {}", spec.code);
        assert!(
            !spec.recommended_fix.is_empty(),
            "recommended_fix empty for {}",
            spec.code
        );
        assert!(
            !spec.meaning.contains('\u{2014}')
                && !spec.recommended_fix.contains('\u{2014}')
                && !spec.verdict_hint.contains('\u{2014}'),
            "em dash found in diagnostic spec for {}",
            spec.code
        );
        assert_eq!(
            lookup_diagnostic(spec.code),
            Some(spec),
            "lookup_diagnostic failed for {}",
            spec.code
        );
    }

    // Dynamic custom plugin wildcards resolve cleanly.
    assert_eq!(
        lookup_diagnostic("E_DET_CUSTOM_AUDIT").map(|s| s.code),
        Some("E_DET_*")
    );
    assert_eq!(
        lookup_diagnostic("E_ATK_CUSTOM_ORACLE").map(|s| s.code),
        Some("E_ATK_*")
    );
    assert_eq!(
        lookup_diagnostic("E_POLICY_ORG_KEYLEN").map(|s| s.code),
        Some("E_POLICY_*")
    );
    assert_eq!(lookup_diagnostic("E_NONEXISTENT_CODE_404"), None);

    // Verify TOOL-21 target code `E_LEAN_LRAT_NO_CNF`.
    let lrat_no_cnf =
        lookup_diagnostic("E_LEAN_LRAT_NO_CNF").expect("E_LEAN_LRAT_NO_CNF must be registered");
    assert_eq!(lrat_no_cnf.status, DiagnosticStatus::Active);
    assert_eq!(lrat_no_cnf.emitter_crate, "proofoven-lean-bridge");
    assert_eq!(lrat_no_cnf.category, DiagnosticCategory::ProverRewriteLean);

    // Verify TUI baseline rows are explicitly marked `TuiBaseline`.
    for code in [
        "E_ZK_MISSING_RANGE_CHECK",
        "E_ZK_WEAK_NULLIFIER",
        "E_ZK_MERKLE_UNCHECKED",
    ] {
        let spec = lookup_diagnostic(code).unwrap_or_else(|| panic!("{code} missing"));
        assert_eq!(
            spec.status,
            DiagnosticStatus::TuiBaseline,
            "{code} must have DiagnosticStatus::TuiBaseline"
        );
    }

    // Verify J.7-4 attribute diagnostics are actively registered.
    for code in [
        "E_UNKNOWN_ATTR",
        "E_ATTR_INVALID_TARGET",
        "E_ATTR_INVALID_ARG",
        "E_UNIMPLEMENTED_ATTR",
        "W_DEPRECATED_ATTR",
    ] {
        let spec = lookup_diagnostic(code)
            .unwrap_or_else(|| panic!("attribute code `{code}` missing from DIAGNOSTIC_REGISTRY"));
        assert_eq!(
            spec.status,
            DiagnosticStatus::Active,
            "code `{code}` is emitted by proofoven-ir::attrs and must be Active"
        );
    }

    // Verify all unemitted reserved Phase 11, Spec 14, Spec 15, and pending codes are marked `Reserved`.
    let required_reserved = [
        "E_ADEQ_QROM_CLASSICAL_INSPECT",
        "E_LEAN_TERMINATION_UNPROVED",
        "E_SCHEME_UNKNOWN_KIND",
        "E_SCHEME_INVALID_MEMBER",
        "E_SCHEME_DUPLICATE_METHOD",
        "E_SCHEME_KIND_MISMATCH",
        "E_SCHEME_CONTRACT_MISSING_PARAM",
        "E_SCHEME_CONTRACT_TYPE_MISMATCH",
        "E_SCHEME_INSTANTIATION_UNSUPPORTED",
        "E_MODULE_INSTANTIATION_UNSUPPORTED",
        "E_SCHEME_ROUNDTRIP_FAILED",
        "W_SCHEME_MISSING_DECRYPT",
        "W_SCHEME_MISSING_VERIFY",
        "W_SCHEME_MISSING_DECAPS",
        "W_SCHEME_SHADOWS_STDLIB",
        "W_SCHEME_ROUNDTRIP_UNTESTABLE",
        "W_IMPL_IGNORED",
        "E_NOT_INVERTIBLE",
        "E_INVERSE_NOT_FOUND",
        "E_CALL_NON_CALLABLE",
        "E_DUPLICATE_DECL",
        "E_RANDOMIZED_CALL_NEEDS_ARROW",
        "W_DEPRECATED_ARG_ORDER",
        "E_AMBIGUOUS_ARG_ORDER",
        "E_UNIMPLEMENTED",
    ];
    for code in required_reserved {
        let spec = lookup_diagnostic(code)
            .unwrap_or_else(|| panic!("reserved code `{code}` missing from DIAGNOSTIC_REGISTRY"));
        assert_eq!(
            spec.status,
            DiagnosticStatus::Reserved,
            "code `{code}` must have DiagnosticStatus::Reserved"
        );
    }
}

#[test]
fn test_all_active_emitted_codes_in_workspace_are_registered() {
    let crates_dir = repo_root().join("compiler").join("crates");
    let mut crate_dirs: Vec<PathBuf> = fs::read_dir(&crates_dir)
        .expect("read compiler/crates")
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.is_dir())
        .collect();
    crate_dirs.sort();

    let mut emitted: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for cdir in crate_dirs {
        let src_dir = cdir.join("src");
        if !src_dir.is_dir() {
            continue;
        }
        let crate_name = cdir
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("unknown")
            .to_string();
        let mut rs_files = Vec::new();
        collect_rs_files(&src_dir, &mut rs_files);
        for file in rs_files {
            // Skip the registry itself so registered/reserved codes do not self-count as emissions.
            if file.file_name().and_then(|n| n.to_str()) == Some("diag_registry.rs") {
                continue;
            }
            let content = fs::read_to_string(&file)
                .unwrap_or_else(|e| panic!("failed reading {}: {e}", file.display()));
            for code in extract_emitted_codes_from_source(&content) {
                emitted
                    .entry(code)
                    .or_default()
                    .insert(crate_name.clone());
            }
        }
    }

    assert!(
        emitted.len() >= 180,
        "expected >= 180 emitted diagnostic codes across workspace, found {}",
        emitted.len()
    );

    let mut unregistered = Vec::new();
    for (code, crates) in &emitted {
        match lookup_diagnostic(code) {
            None => unregistered.push(format!("{code} (from {crates:?})")),
            Some(spec) => {
                assert_ne!(
                    spec.status,
                    DiagnosticStatus::Reserved,
                    "actively emitted code `{code}` (from {crates:?}) must not be marked Reserved"
                );
            }
        }
    }

    assert!(
        unregistered.is_empty(),
        "unregistered emitted diagnostic codes found in compiler/crates/*/src:\n{}",
        unregistered.join("\n")
    );
}

#[test]
fn test_diagnostics_markdown_1_to_1_parity_with_registry() {
    let generated = render_diagnostics_markdown();
    assert!(
        !generated.contains('\u{2014}'),
        "render_diagnostics_markdown() must contain zero prose em dashes"
    );

    let docs_path = repo_root()
        .join("docs")
        .join("reference")
        .join("diagnostics.md");

    if std::env::var_os("PROOFOVEN_REGEN_DIAG_DOCS").is_some() {
        fs::write(&docs_path, &generated)
            .unwrap_or_else(|e| panic!("failed writing {}: {e}", docs_path.display()));
    }

    let doc_raw = fs::read_to_string(&docs_path)
        .unwrap_or_else(|e| panic!("failed reading {}: {e}", docs_path.display()))
        .replace("\r\n", "\n");

    assert!(
        !doc_raw.contains('\u{2014}'),
        "docs/reference/diagnostics.md must contain zero prose em dashes"
    );

    // Extract every table-row diagnostic code from `docs/reference/diagnostics.md`.
    let mut doc_codes = BTreeSet::new();
    for line in doc_raw.lines() {
        let trimmed = line.trim();
        if !trimmed.starts_with("| **`") {
            continue;
        }
        let rest = &trimmed["| **`".len()..];
        let end = rest
            .find("`**")
            .unwrap_or_else(|| panic!("malformed code cell in diagnostics.md: {trimmed}"));
        let code = &rest[..end];
        assert!(
            doc_codes.insert(code.to_string()),
            "duplicate row for `{code}` in docs/reference/diagnostics.md"
        );
    }

    let registry_codes: BTreeSet<String> = DIAGNOSTIC_REGISTRY
        .iter()
        .map(|s| s.code.to_string())
        .collect();

    let missing_from_docs: Vec<&String> = registry_codes.difference(&doc_codes).collect();
    let orphan_in_docs: Vec<&String> = doc_codes.difference(&registry_codes).collect();

    assert!(
        missing_from_docs.is_empty(),
        "codes in DIAGNOSTIC_REGISTRY missing from docs/reference/diagnostics.md: {missing_from_docs:?}"
    );
    assert!(
        orphan_in_docs.is_empty(),
        "orphan/undocumented rows in docs/reference/diagnostics.md not in DIAGNOSTIC_REGISTRY: {orphan_in_docs:?}"
    );
    assert_eq!(
        doc_raw, generated,
        "docs/reference/diagnostics.md has drifted from render_diagnostics_markdown(); regenerate with PROOFOVEN_REGEN_DIAG_DOCS=1"
    );
}

#[test]
fn test_std29_single_primitive_registry_and_chacha_dedup() {
    let prims = all_primitives();
    let metas = all_primitive_meta();

    // 1. Zero duplicate canonical entries in STDLIB_PRIMITIVES, and no duplicate ChaCha20Poly1305 row.
    let mut seen_names = BTreeSet::new();
    for p in prims {
        assert!(
            seen_names.insert(p.name),
            "duplicate canonical entry in STDLIB_PRIMITIVES: {}",
            p.name
        );
        assert_ne!(
            p.name, "ChaCha20Poly1305",
            "ChaCha20Poly1305 must not exist as a duplicate canonical row; it must alias ChaCha20_Poly1305"
        );
    }
    assert!(
        seen_names.contains("ChaCha20_Poly1305"),
        "ChaCha20_Poly1305 must be the single canonical entry"
    );

    // 2. Alias resolution works across `lookup_primitive`, `lookup_primitive_or_alias`, and `lookup_primitive_meta`.
    let canonical = lookup_primitive("ChaCha20_Poly1305").expect("ChaCha20_Poly1305 missing");
    assert_eq!(canonical.name, "ChaCha20_Poly1305");
    assert!(canonical.runtime_backed);

    for alias in [
        "ChaCha20Poly1305",
        "ChaCha20-Poly1305",
        "std.crypto.ChaCha20_Poly1305",
        "std.crypto.ChaCha20Poly1305",
    ] {
        let resolved = lookup_primitive_or_alias(alias)
            .unwrap_or_else(|| panic!("lookup_primitive_or_alias failed for `{alias}`"));
        assert_eq!(resolved.name, "ChaCha20_Poly1305");
        assert!(resolved.runtime_backed);
    }
    assert_eq!(
        lookup_primitive("ChaCha20Poly1305").map(|p| p.name),
        Some("ChaCha20_Poly1305")
    );
    assert_eq!(
        lookup_primitive_meta("ChaCha20Poly1305").map(|m| m.id),
        Some("ChaCha20_Poly1305")
    );
    assert_eq!(
        lookup_primitive_meta("std.crypto.ChaCha20Poly1305").map(|m| m.id),
        Some("ChaCha20_Poly1305")
    );

    // 3. 100% parity between `all_primitive_meta()` and runtime-backed `all_primitives()`.
    let mut seen_meta_ids = BTreeSet::new();
    for m in metas {
        assert!(
            seen_meta_ids.insert(m.id),
            "duplicate id in all_primitive_meta(): {}",
            m.id
        );
        if matches!(m.id, "OTP" | "iO") {
            assert_eq!(m.status, SecurityStatus::Theoretical);
            continue;
        }
        let info = lookup_primitive(m.id)
            .unwrap_or_else(|| panic!("PrimitiveMeta `{}` missing from STDLIB_PRIMITIVES", m.id));
        assert_eq!(info.name, m.id);
        assert!(
            info.runtime_backed,
            "PrimitiveMeta `{}` must be runtime_backed in STDLIB_PRIMITIVES",
            m.id
        );
        match m.status {
            SecurityStatus::Secure | SecurityStatus::StandardizedPqc | SecurityStatus::Theoretical => {
                assert_eq!(info.status, PrimitiveStatus::Recommended, "status mismatch for {}", m.id);
            }
            SecurityStatus::Legacy => {
                assert!(
                    matches!(info.status, PrimitiveStatus::Legacy | PrimitiveStatus::Recommended),
                    "unexpected status for Legacy {}: {:?}",
                    m.id,
                    info.status
                );
            }
            SecurityStatus::Broken | SecurityStatus::Toy => {
                assert!(
                    matches!(info.status, PrimitiveStatus::Broken | PrimitiveStatus::Legacy),
                    "Broken/Toy {} must not be Recommended in IR",
                    m.id
                );
            }
        }
    }

    for p in prims.iter().filter(|p| p.runtime_backed) {
        assert!(
            seen_meta_ids.contains(p.name),
            "runtime_backed primitive `{}` missing from all_primitive_meta()",
            p.name
        );
    }
}
