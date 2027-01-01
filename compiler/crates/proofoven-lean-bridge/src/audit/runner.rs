//! Orchestration for `audit_axioms_and_bijection`: workspace source scan, `.olean`
//! discovery, Lean 4 kernel-replay audit execution, and `AxiomAuditReport` assembly.

use super::lean_script_runner::build_lean_audit_script;
use super::olean_discovery::{
    collect_built_oleans, lean_file_to_module_parts, olean_exists_for_module, query_lake_lean_path,
    query_lean_sysroot, run_lake_build,
};
use super::source_scan::{
    collect_all_workspace_lean_files, collect_lean_files, compute_bijection, contains_sorry_token,
    extract_declared_axioms, extract_forbidden_source_keywords, extract_qualified_theorems,
    extract_soundness_theorems,
};
use super::types::{
    EXPECTED_REWRITE_RULE_COUNT, PINNED_KERNEL_CHECKERS, PINNED_KERNEL_SOUNDNESS_THEOREMS,
    PINNED_STANDALONE_SOUNDNESS_THEOREMS,
};
use crate::runner::{run_lake_env_lean_stdin, validate_lean_root};
use crate::AxiomAuditReport;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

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
    let snippet = build_lean_audit_script(
        &requested_modules,
        &olean_inventory.extra_workspace_oleans,
        &rust_ids,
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
