//! Lake build invocation and dynamic `.olean` discovery across Lake's live
//! `LEAN_PATH` and the full Lean workspace directory tree.

use crate::runner::{find_lake, path_with_lake_dir};
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub(crate) fn run_lake_build(lean_root: &Path) -> Result<(), String> {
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

pub(crate) fn lean_file_to_module_parts(lean_root: &Path, file: &Path) -> Result<Vec<String>, String> {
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
pub(crate) struct DiscoveredOlean {
    pub(crate) mod_name: String,
    pub(crate) parts: Vec<String>,
    pub(crate) candidate_lean: PathBuf,
}

#[derive(Debug)]
pub(crate) struct OleanInventory {
    pub(crate) on_path_modules: Vec<DiscoveredOlean>,
    pub(crate) extra_workspace_oleans: Vec<PathBuf>,
}

/// Query Lean's canonical sysroot prefix via `lake env lean --print-prefix` inside `lean_root`.
pub(crate) fn query_lean_sysroot(lean_root: &Path) -> Result<PathBuf, String> {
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
pub(crate) fn query_lake_lean_path(lean_root: &Path, sysroot_canon: &Path) -> Result<Vec<PathBuf>, String> {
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
pub(crate) fn collect_built_oleans(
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

pub(crate) fn olean_exists_for_module(lean_path_dirs: &[PathBuf], parts: &[String]) -> bool {
    let mut rel = PathBuf::new();
    for p in parts {
        rel.push(p);
    }
    rel.set_extension("olean");
    lean_path_dirs
        .iter()
        .any(|dir| dir.join(&rel).is_file() || dir.join("lean").join(&rel).is_file())
}
