use super::catalog::{find_catalog_package, find_pack_spec, ALLOWED_LICENSES};
use super::fs_hash::{hash_oven_directory, hash_registry_package};
use super::local_trust::{
    compute_files_blake3, is_safe_relative_subpath, read_regular_file_under,
};
use super::lock::{
    inspect_path_dep_metadata, load_existing_lockfile, parse_dep_value, probe_pack,
    require_kitchen, resolve_dep_path,
};
use super::semver::is_revoked_version;
use crate::common::short_digest;
use crate::kitchen::{build_lockfile, recompute_workspace_blake3, LoadedKitchen};
use crate::render::{make_table, render_card, RenderConfig};
use comfy_table::Cell;
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

fn collect_pack_files(
    dir: &Path,
    canon_root: &Path,
    base: &Path,
    out: &mut BTreeSet<String>,
) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("failed to read pack dir `{}`: {e}", dir.display()))?;
    let mut paths = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| format!("directory entry error: {e}"))?;
        paths.push(entry.path());
    }
    paths.sort();
    for p in paths {
        let meta = fs::symlink_metadata(&p)
            .map_err(|e| format!("failed to stat `{}`: {e}", p.display()))?;
        if meta.file_type().is_symlink() {
            return Err(format!(
                "unexpected symlink `{}` inside installed pack directory",
                p.display()
            ));
        }
        let canon = fs::canonicalize(&p)
            .map_err(|e| format!("failed to canonicalize `{}`: {e}", p.display()))?;
        if !canon.starts_with(canon_root) {
            return Err(format!(
                "pack file `{}` escapes install directory",
                p.display()
            ));
        }
        if meta.is_dir() {
            collect_pack_files(&p, canon_root, base, out)?;
        } else if meta.is_file() {
            let rel = p
                .strip_prefix(base)
                .map_err(|_| format!("failed to relativize `{}`", p.display()))?;
            let parts: Vec<String> = rel
                .components()
                .map(|c| c.as_os_str().to_string_lossy().to_string())
                .collect();
            out.insert(parts.join("/"));
        } else {
            return Err(format!(
                "unexpected non-regular entry `{}` inside installed pack directory",
                p.display()
            ));
        }
    }
    Ok(())
}

#[derive(Debug, Serialize)]
struct AuditFinding {
    severity: String,
    category: String,
    target: String,
    message: String,
}

fn find_deny_toml(start_dir: &Path) -> Option<PathBuf> {
    let mut cur = start_dir.to_path_buf();
    loop {
        let c1 = cur.join("compiler").join("deny.toml");
        if c1.is_file() {
            return Some(c1);
        }
        let c2 = cur.join("deny.toml");
        if c2.is_file() {
            return Some(c2);
        }
        if !cur.pop() {
            return None;
        }
    }
}

pub(super) fn is_license_allowed(lic: &str) -> bool {
    let trimmed = lic.trim();
    ALLOWED_LICENSES
        .iter()
        .any(|allowed| allowed.eq_ignore_ascii_case(trimmed))
}

pub(super) fn cmd_audit(loaded_kitchen: Option<&LoadedKitchen>, cfg: &RenderConfig) -> i32 {
    let kitchen = match require_kitchen(loaded_kitchen, "pantry audit", cfg) {
        Ok(k) => k,
        Err(code) => return code,
    };

    let mut findings: Vec<AuditFinding> = Vec::new();
    let mut verified_digests = 0usize;

    // 1. License hygiene in ProofOven.kitchen
    let effective_license = kitchen
        .manifest
        .project
        .license
        .as_deref()
        .unwrap_or("MIT");
    if !is_license_allowed(effective_license) {
        findings.push(AuditFinding {
            severity: "error".to_string(),
            category: "license".to_string(),
            target: kitchen.path.display().to_string(),
            message: format!(
                "disallowed project license `{effective_license}` (expected an allowed permissive license such as MIT)"
            ),
        });
    }

    // 2. Inspect compiler/deny.toml if present
    let deny_toml_path = find_deny_toml(&kitchen.dir);
    if let Some(ref deny_path) = deny_toml_path {
        let deny_root = deny_path.parent().unwrap_or(&kitchen.dir);
        match read_regular_file_under(deny_root, deny_path)
            .and_then(|b| String::from_utf8(b).map_err(|e| format!("invalid UTF-8: {e}")))
        {
            Ok(raw) => {
                if !raw.contains("MIT") && !raw.contains("Apache-2.0") {
                    findings.push(AuditFinding {
                        severity: "warning".to_string(),
                        category: "license".to_string(),
                        target: deny_path.display().to_string(),
                        message: "deny.toml does not list MIT / Apache-2.0 in allowed licenses"
                            .to_string(),
                    });
                }
            }
            Err(e) => {
                findings.push(AuditFinding {
                    severity: "warning".to_string(),
                    category: "license".to_string(),
                    target: deny_path.display().to_string(),
                    message: format!("failed to read deny.toml: {e}"),
                });
            }
        }
    }

    // 2b. Check manifest dependencies for revoked/yanked versions even if lockfile is missing
    for (dep_name, dep_val) in &kitchen.manifest.dependencies {
        let parsed = parse_dep_value(dep_val);
        if is_revoked_version(&parsed.req) {
            findings.push(AuditFinding {
                severity: "error".to_string(),
                category: "revoked".to_string(),
                target: dep_name.clone(),
                message: format!(
                    "manifest dependency `{dep_name}` specifies revoked/yanked requirement `{}`",
                    parsed.req
                ),
            });
        }
    }

    // 3. Verify proofoven.lock digests and entries
    let lock_opt = match load_existing_lockfile(&kitchen.dir) {
        Ok(l) => l,
        Err(e) => {
            findings.push(AuditFinding {
                severity: "error".to_string(),
                category: "lockfile".to_string(),
                target: kitchen.dir.join("proofoven.lock").display().to_string(),
                message: e,
            });
            None
        }
    };

    if let Some(ref lock) = lock_opt {
        // Verify manifest digest (must be present)
        match lock.manifest_blake3 {
            Some(ref locked_mh) => match read_regular_file_under(&kitchen.dir, &kitchen.path) {
                Ok(bytes) => {
                    let actual = blake3::hash(&bytes).to_hex().to_string();
                    if actual != *locked_mh {
                        findings.push(AuditFinding {
                            severity: "error".to_string(),
                            category: "digest".to_string(),
                            target: "ProofOven.kitchen".to_string(),
                            message: format!(
                                "manifest BLAKE3 mismatch (locked {}, actual {}) — run `oven pantry up`",
                                short_digest(locked_mh),
                                short_digest(&actual)
                            ),
                        });
                    } else {
                        verified_digests += 1;
                    }
                }
                Err(e) => findings.push(AuditFinding {
                    severity: "error".to_string(),
                    category: "missing".to_string(),
                    target: "ProofOven.kitchen".to_string(),
                    message: format!("failed to read manifest: {e}"),
                }),
            },
            None => findings.push(AuditFinding {
                severity: "error".to_string(),
                category: "digest".to_string(),
                target: "ProofOven.kitchen".to_string(),
                message: "proofoven.lock is missing `manifest_blake3`".to_string(),
            }),
        }

        // Verify workspace completeness (no unlisted .oven files)
        match build_lockfile(Some(kitchen)) {
            Ok(fresh) => {
                for rel in fresh.files.keys() {
                    if !lock.files.contains_key(rel) {
                        findings.push(AuditFinding {
                            severity: "error".to_string(),
                            category: "unlisted".to_string(),
                            target: rel.clone(),
                            message: "workspace `.oven` file is not recorded in proofoven.lock"
                                .to_string(),
                        });
                    }
                }
            }
            Err(e) => findings.push(AuditFinding {
                severity: "error".to_string(),
                category: "workspace".to_string(),
                target: kitchen.dir.display().to_string(),
                message: e,
            }),
        }
        if lock.file_count != lock.files.len() {
            findings.push(AuditFinding {
                severity: "error".to_string(),
                category: "digest".to_string(),
                target: "proofoven.lock".to_string(),
                message: format!(
                    "lockfile `file_count` ({}) does not match recorded file entries ({})",
                    lock.file_count,
                    lock.files.len()
                ),
            });
        }

        // Verify workspace_blake3 aggregate digest
        let mut recomputed = lock.clone();
        recompute_workspace_blake3(&mut recomputed);
        if recomputed.workspace_blake3 != lock.workspace_blake3 {
            findings.push(AuditFinding {
                severity: "error".to_string(),
                category: "digest".to_string(),
                target: "workspace_blake3".to_string(),
                message: format!(
                    "workspace BLAKE3 mismatch (locked {}, actual {})",
                    short_digest(&lock.workspace_blake3),
                    short_digest(&recomputed.workspace_blake3)
                ),
            });
        } else {
            verified_digests += 1;
        }

        // Verify workspace .oven file digests
        for (rel, locked_hex) in &lock.files {
            if !is_safe_relative_subpath(rel) {
                findings.push(AuditFinding {
                    severity: "error".to_string(),
                    category: "path".to_string(),
                    target: rel.clone(),
                    message: "unsafe relative path recorded in proofoven.lock".to_string(),
                });
                continue;
            }
            let full = kitchen.dir.join(rel);
            match read_regular_file_under(&kitchen.dir, &full) {
                Ok(bytes) => {
                    let actual = blake3::hash(&bytes).to_hex().to_string();
                    if actual != *locked_hex {
                        findings.push(AuditFinding {
                            severity: "error".to_string(),
                            category: "digest".to_string(),
                            target: rel.clone(),
                            message: format!(
                                "file BLAKE3 mismatch (locked {}, actual {})",
                                short_digest(locked_hex),
                                short_digest(&actual)
                            ),
                        });
                    } else {
                        verified_digests += 1;
                    }
                }
                Err(_) => {
                    findings.push(AuditFinding {
                        severity: "error".to_string(),
                        category: "missing".to_string(),
                        target: rel.clone(),
                        message: "locked `.oven` file is missing from workspace".to_string(),
                    });
                }
            }
        }

        // Verify all manifest dependencies are locked with matching req/path
        for (dep_name, dep_val) in &kitchen.manifest.dependencies {
            let parsed = parse_dep_value(dep_val);
            match lock.packages.get(dep_name) {
                None => findings.push(AuditFinding {
                    severity: "error".to_string(),
                    category: "unlocked".to_string(),
                    target: dep_name.clone(),
                    message: "dependency in ProofOven.kitchen is missing from proofoven.lock"
                        .to_string(),
                }),
                Some(locked_pkg) => {
                    if locked_pkg.req != parsed.req || locked_pkg.path != parsed.path {
                        findings.push(AuditFinding {
                            severity: "error".to_string(),
                            category: "mismatch".to_string(),
                            target: dep_name.clone(),
                            message: format!(
                                "manifest dependency spec (req `{}`, path {:?}) differs from proofoven.lock (req `{}`, path {:?})",
                                parsed.req, parsed.path, locked_pkg.req, locked_pkg.path
                            ),
                        });
                    }
                }
            }
        }

        for (name, pkg) in &lock.packages {
            if pkg.revoked || is_revoked_version(&pkg.version) {
                findings.push(AuditFinding {
                    severity: "error".to_string(),
                    category: "revoked".to_string(),
                    target: name.clone(),
                    message: format!("package `{name}` v{} is marked revoked/yanked", pkg.version),
                });
            }
            if let Some(ref lic) = pkg.license
                && !is_license_allowed(lic)
            {
                findings.push(AuditFinding {
                    severity: "error".to_string(),
                    category: "license".to_string(),
                    target: name.clone(),
                    message: format!("disallowed dependency license `{lic}`"),
                });
            }
            if let Some(ref p_str) = pkg.path {
                let abs_dir = resolve_dep_path(&kitchen.dir, p_str);
                match hash_oven_directory(name, &abs_dir) {
                    Ok((actual_hex, actual_count, _)) => {
                        if actual_hex != pkg.blake3 {
                            findings.push(AuditFinding {
                                severity: "error".to_string(),
                                category: "digest".to_string(),
                                target: name.clone(),
                                message: format!(
                                    "path dependency BLAKE3 mismatch (locked {}, actual {})",
                                    short_digest(&pkg.blake3),
                                    short_digest(&actual_hex)
                                ),
                            });
                        } else if actual_count != pkg.file_count {
                            findings.push(AuditFinding {
                                severity: "error".to_string(),
                                category: "digest".to_string(),
                                target: name.clone(),
                                message: format!(
                                    "path dependency file_count mismatch (locked {}, actual {})",
                                    pkg.file_count, actual_count
                                ),
                            });
                        } else {
                            verified_digests += 1;
                        }
                    }
                    Err(e) => {
                        findings.push(AuditFinding {
                            severity: "error".to_string(),
                            category: "broken".to_string(),
                            target: name.clone(),
                            message: e,
                        });
                    }
                }
                let cat_lic = find_catalog_package(name).map(|c| c.license);
                let mut visited = BTreeSet::new();
                match inspect_path_dep_metadata(name, &abs_dir, cat_lic, &mut visited) {
                    Ok(real_lic) => {
                        if let Some(ref rl) = real_lic
                            && !is_license_allowed(rl)
                        {
                            findings.push(AuditFinding {
                                severity: "error".to_string(),
                                category: "license".to_string(),
                                target: name.clone(),
                                message: format!("path dependency declares disallowed license `{rl}`"),
                            });
                        } else if pkg.license.is_some() && real_lic.is_some() && pkg.license != real_lic {
                            findings.push(AuditFinding {
                                severity: "error".to_string(),
                                category: "license".to_string(),
                                target: name.clone(),
                                message: format!(
                                    "path dependency license mismatch (locked {:?}, manifest {:?})",
                                    pkg.license, real_lic
                                ),
                            });
                        }
                    }
                    Err(e) => findings.push(AuditFinding {
                        severity: "error".to_string(),
                        category: "dependency".to_string(),
                        target: name.clone(),
                        message: e,
                    }),
                }
            } else if let Some(cat) = find_catalog_package(name) {
                let expected = hash_registry_package(name, &pkg.version, cat.license);
                if pkg.blake3 != expected {
                    findings.push(AuditFinding {
                        severity: "error".to_string(),
                        category: "digest".to_string(),
                        target: name.clone(),
                        message: format!(
                            "catalog package BLAKE3 mismatch (locked {}, expected {})",
                            short_digest(&pkg.blake3),
                            short_digest(&expected)
                        ),
                    });
                } else {
                    verified_digests += 1;
                }
            } else {
                findings.push(AuditFinding {
                    severity: "error".to_string(),
                    category: "broken".to_string(),
                    target: name.clone(),
                    message: format!("unknown non-path package `{name}` in proofoven.lock"),
                });
            }
        }

        // Verify all manifest packs are locked
        for pack_name in kitchen.manifest.pantry.packs.keys() {
            if !lock.packs.contains_key(pack_name) {
                findings.push(AuditFinding {
                    severity: "error".to_string(),
                    category: "unlocked".to_string(),
                    target: pack_name.clone(),
                    message: "pack in ProofOven.kitchen is missing from proofoven.lock"
                        .to_string(),
                });
            }
        }

        let canon_kitchen = fs::canonicalize(&kitchen.dir).unwrap_or_else(|_| kitchen.dir.clone());
        for (pack_name, pack) in &lock.packs {
            let Some(spec) = find_pack_spec(pack_name) else {
                findings.push(AuditFinding {
                    severity: "error".to_string(),
                    category: "broken".to_string(),
                    target: pack_name.clone(),
                    message: format!("unknown Tier 2 pack `{pack_name}` in proofoven.lock"),
                });
                continue;
            };

            if let Some(rel_dir) = pack.detected.get("install_dir") {
                if !is_safe_relative_subpath(rel_dir) {
                    findings.push(AuditFinding {
                        severity: "error".to_string(),
                        category: "path".to_string(),
                        target: pack_name.clone(),
                        message: format!("unsafe pack `install_dir` `{rel_dir}`"),
                    });
                    continue;
                }
                let install_abs = kitchen.dir.join(rel_dir);
                let canon_install = match fs::canonicalize(&install_abs) {
                    Ok(p) => p,
                    Err(e) => {
                        findings.push(AuditFinding {
                            severity: "error".to_string(),
                            category: "missing".to_string(),
                            target: pack_name.clone(),
                            message: format!(
                                "mirror-installed pack directory `{}` is missing: {e}",
                                install_abs.display()
                            ),
                        });
                        continue;
                    }
                };
                if !canon_install.starts_with(&canon_kitchen) {
                    findings.push(AuditFinding {
                        severity: "error".to_string(),
                        category: "path".to_string(),
                        target: pack_name.clone(),
                        message: format!(
                            "pack `install_dir` `{rel_dir}` escapes workspace root"
                        ),
                    });
                    continue;
                }
                let receipt_path = install_abs.join("pack.receipt.json");
                let receipt_raw = match read_regular_file_under(&install_abs, &receipt_path)
                    .and_then(|b| String::from_utf8(b).map_err(|e| format!("invalid UTF-8: {e}")))
                {
                    Ok(s) => s,
                    Err(e) => {
                        findings.push(AuditFinding {
                            severity: "error".to_string(),
                            category: "missing".to_string(),
                            target: pack_name.clone(),
                            message: format!("missing pack.receipt.json: {e}"),
                        });
                        continue;
                    }
                };
                let receipt: serde_json::Value = match serde_json::from_str(&receipt_raw) {
                    Ok(v) => v,
                    Err(e) => {
                        findings.push(AuditFinding {
                            severity: "error".to_string(),
                            category: "digest".to_string(),
                            target: pack_name.clone(),
                            message: format!("invalid JSON in pack.receipt.json: {e}"),
                        });
                        continue;
                    }
                };
                let rec_b3 = receipt.get("blake3").and_then(|v| v.as_str()).unwrap_or("");
                if rec_b3.is_empty() || rec_b3 != pack.blake3 {
                    findings.push(AuditFinding {
                        severity: "error".to_string(),
                        category: "digest".to_string(),
                        target: pack_name.clone(),
                        message: format!(
                            "pack BLAKE3 mismatch against pack.receipt.json (locked {}, receipt {})",
                            short_digest(&pack.blake3),
                            short_digest(rec_b3)
                        ),
                    });
                } else {
                    verified_digests += 1;
                }
                if let Some(locked_sha) = pack.detected.get("sha256") {
                    let rec_sha = receipt.get("sha256").and_then(|v| v.as_str()).unwrap_or("");
                    if rec_sha != locked_sha {
                        findings.push(AuditFinding {
                            severity: "error".to_string(),
                            category: "digest".to_string(),
                            target: pack_name.clone(),
                            message: "pack SHA-256 mismatch against pack.receipt.json".to_string(),
                        });
                    }
                }
                let Some(file_map) = receipt.get("file_blake3s").and_then(|v| v.as_object()) else {
                    findings.push(AuditFinding {
                        severity: "error".to_string(),
                        category: "digest".to_string(),
                        target: pack_name.clone(),
                        message: "pack.receipt.json is missing per-file `file_blake3s` digests"
                            .to_string(),
                    });
                    continue;
                };
                let mut expected_files = BTreeSet::new();
                let mut receipt_file_map: BTreeMap<String, String> = BTreeMap::new();
                let mut verified_file_map: BTreeMap<String, String> = BTreeMap::new();
                let mut all_file_entries_valid = true;
                for (rel_file, expected_val) in file_map {
                    let Some(expected_hex) = expected_val.as_str() else {
                        all_file_entries_valid = false;
                        findings.push(AuditFinding {
                            severity: "error".to_string(),
                            category: "digest".to_string(),
                            target: format!("{pack_name}:{rel_file}"),
                            message: "non-string digest in pack.receipt.json `file_blake3s`"
                                .to_string(),
                        });
                        continue;
                    };
                    if !is_safe_relative_subpath(rel_file) {
                        all_file_entries_valid = false;
                        findings.push(AuditFinding {
                            severity: "error".to_string(),
                            category: "path".to_string(),
                            target: format!("{pack_name}:{rel_file}"),
                            message: "unsafe file path in pack.receipt.json".to_string(),
                        });
                        continue;
                    }
                    expected_files.insert(rel_file.clone());
                    receipt_file_map.insert(rel_file.clone(), expected_hex.to_string());
                    let full_fp = install_abs.join(rel_file);
                    match read_regular_file_under(&install_abs, &full_fp) {
                        Ok(bytes) => {
                            let actual_hex = blake3::hash(&bytes).to_hex().to_string();
                            if actual_hex != expected_hex {
                                all_file_entries_valid = false;
                                findings.push(AuditFinding {
                                    severity: "error".to_string(),
                                    category: "digest".to_string(),
                                    target: format!("{pack_name}:{rel_file}"),
                                    message: format!(
                                        "pack file BLAKE3 mismatch (expected {}, actual {})",
                                        short_digest(expected_hex),
                                        short_digest(&actual_hex)
                                    ),
                                });
                            } else {
                                verified_file_map.insert(rel_file.clone(), actual_hex);
                                verified_digests += 1;
                            }
                        }
                        Err(e) => {
                            all_file_entries_valid = false;
                            findings.push(AuditFinding {
                                severity: "error".to_string(),
                                category: "missing".to_string(),
                                target: format!("{pack_name}:{rel_file}"),
                                message: format!("installed pack file missing/unreadable: {e}"),
                            });
                        }
                    }
                }
                match pack.files_blake3 {
                    None => {
                        findings.push(AuditFinding {
                            severity: "error".to_string(),
                            category: "digest".to_string(),
                            target: pack_name.clone(),
                            message: "proofoven.lock is missing `files_blake3` for mirror-installed pack (run `oven pantry install` with `--mirror`)"
                                .to_string(),
                        });
                    }
                    Some(ref locked_fb3) => {
                        let receipt_fb3_calc = compute_files_blake3(&receipt_file_map);
                        if locked_fb3 != &receipt_fb3_calc {
                            findings.push(AuditFinding {
                                severity: "error".to_string(),
                                category: "digest".to_string(),
                                target: pack_name.clone(),
                                message: format!(
                                    "pack `files_blake3` mismatch against pack.receipt.json `file_blake3s` (locked {}, actual {})",
                                    short_digest(locked_fb3),
                                    short_digest(&receipt_fb3_calc)
                                ),
                            });
                        } else if let Some(rec_fb3) = receipt.get("files_blake3").and_then(|v| v.as_str())
                            && rec_fb3 != locked_fb3.as_str()
                        {
                            findings.push(AuditFinding {
                                severity: "error".to_string(),
                                category: "digest".to_string(),
                                target: pack_name.clone(),
                                message: format!(
                                    "pack.receipt.json `files_blake3` mismatch against proofoven.lock (locked {}, receipt {})",
                                    short_digest(locked_fb3),
                                    short_digest(rec_fb3)
                                ),
                            });
                        } else if all_file_entries_valid
                            && compute_files_blake3(&verified_file_map) == *locked_fb3
                        {
                            verified_digests += 1;
                        } else {
                            findings.push(AuditFinding {
                                severity: "error".to_string(),
                                category: "digest".to_string(),
                                target: pack_name.clone(),
                                message: "recomputed on-disk `files_blake3` does not match proofoven.lock"
                                    .to_string(),
                            });
                        }
                    }
                }
                let mut actual_files = BTreeSet::new();
                match collect_pack_files(&install_abs, &canon_install, &install_abs, &mut actual_files) {
                    Ok(()) => {
                        for rel_actual in actual_files {
                            if rel_actual != "pack.receipt.json" && !expected_files.contains(&rel_actual) {
                                findings.push(AuditFinding {
                                    severity: "error".to_string(),
                                    category: "unlisted".to_string(),
                                    target: format!("{pack_name}:{rel_actual}"),
                                    message: "unlisted extra file found inside installed pack directory"
                                        .to_string(),
                                });
                            }
                        }
                    }
                    Err(e) => findings.push(AuditFinding {
                        severity: "error".to_string(),
                        category: "path".to_string(),
                        target: pack_name.clone(),
                        message: e,
                    }),
                }
            } else {
                if pack.files_blake3.is_some() {
                    findings.push(AuditFinding {
                        severity: "error".to_string(),
                        category: "digest".to_string(),
                        target: pack_name.clone(),
                        message: "proofoven.lock records `files_blake3` without `install_dir`"
                            .to_string(),
                    });
                }
                let expected = probe_pack(spec);
                if pack.blake3 != expected.blake3 {
                    findings.push(AuditFinding {
                        severity: "error".to_string(),
                        category: "digest".to_string(),
                        target: pack_name.clone(),
                        message: format!(
                            "pack BLAKE3 mismatch (locked {}, expected {})",
                            short_digest(&pack.blake3),
                            short_digest(&expected.blake3)
                        ),
                    });
                } else {
                    verified_digests += 1;
                }
            }
        }
    } else if !kitchen.manifest.dependencies.is_empty() || !kitchen.manifest.pantry.packs.is_empty()
    {
        findings.push(AuditFinding {
            severity: "error".to_string(),
            category: "lockfile".to_string(),
            target: "proofoven.lock".to_string(),
            message: "proofoven.lock is missing while dependencies/packs are declared".to_string(),
        });
    }

    let error_count = findings.iter().filter(|f| f.severity == "error").count();
    let warning_count = findings.iter().filter(|f| f.severity == "warning").count();
    let ok = error_count == 0;

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": ok,
            "license": effective_license,
            "deny_toml": deny_toml_path.as_ref().map(|p| p.display().to_string()),
            "verified_digests": verified_digests,
            "error_count": error_count,
            "warning_count": warning_count,
            "findings": findings,
        }));
    } else {
        let badge = if ok {
            cfg.emerald("✓ AUDIT PASS")
        } else {
            cfg.crimson("✗ AUDIT FAILED")
        };
        let accent = if ok { (52, 211, 153) } else { (239, 68, 68) };
        let mut sec = vec![
            format!("License    {effective_license}"),
            format!(
                "deny.toml  {}",
                deny_toml_path
                    .as_ref()
                    .map(|p| p.display().to_string())
                    .unwrap_or_else(|| "not present (checked ProofOven.kitchen license hygiene)".to_string())
            ),
            format!("Digests    {verified_digests} BLAKE3 digest(s) verified"),
            format!("Findings   {error_count} error(s), {warning_count} warning(s)"),
        ];
        if !findings.is_empty() {
            let mut tbl = make_table(&["Severity", "Category", "Target", "Detail"], cfg);
            for f in &findings {
                tbl.add_row(vec![
                    Cell::new(&f.severity),
                    Cell::new(&f.category),
                    Cell::new(&f.target),
                    Cell::new(&f.message),
                ]);
            }
            sec.extend(tbl.to_string().lines().map(str::to_string));
        }
        print!(
            "{}",
            render_card("ProofOven Pantry Audit", &badge, &[sec], cfg, Some(accent))
        );
    }

    if ok { 0 } else { 1 }
}
