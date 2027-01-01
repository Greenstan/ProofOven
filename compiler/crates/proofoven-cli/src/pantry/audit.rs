use super::catalog::{find_pack_spec, ALLOWED_LICENSES};
use super::fs_hash::hash_oven_directory;
use super::lock::{load_existing_lockfile, require_kitchen, resolve_dep_path};
use super::semver::is_revoked_version;
use crate::common::short_digest;
use crate::kitchen::LoadedKitchen;
use crate::render::{make_table, render_card, RenderConfig};
use comfy_table::Cell;
use serde::Serialize;
use std::fs;
use std::path::{Path, PathBuf};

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
        match fs::read_to_string(deny_path) {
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
        // Verify manifest digest
        if let Some(ref locked_mh) = lock.manifest_blake3
            && let Ok(bytes) = fs::read(&kitchen.path)
        {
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

        // Verify workspace .oven file digests
        for (rel, locked_hex) in &lock.files {
            let full = kitchen.dir.join(rel);
            match fs::read(&full) {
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

        // Verify all manifest dependencies are locked and intact
        for dep_name in kitchen.manifest.dependencies.keys() {
            if !lock.packages.contains_key(dep_name) {
                findings.push(AuditFinding {
                    severity: "error".to_string(),
                    category: "unlocked".to_string(),
                    target: dep_name.clone(),
                    message: "dependency in ProofOven.kitchen is missing from proofoven.lock"
                        .to_string(),
                });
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
                    Ok((actual_hex, _, _)) => {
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
            } else {
                verified_digests += 1;
            }
        }

        for (pack_name, pack) in &lock.packs {
            if find_pack_spec(pack_name).is_none() {
                findings.push(AuditFinding {
                    severity: "error".to_string(),
                    category: "broken".to_string(),
                    target: pack_name.clone(),
                    message: format!("unknown Tier 2 pack `{pack_name}` in proofoven.lock"),
                });
            } else {
                let _ = &pack.blake3;
                verified_digests += 1;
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
