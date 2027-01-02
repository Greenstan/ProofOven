use super::audit::is_license_allowed;
use super::lock::require_kitchen;
use super::semver::{parse_semver, validate_package_name};
use crate::common::{emit_io_error, short_digest};
use crate::kitchen::{build_lockfile, LoadedKitchen};
use crate::render::{render_card, RenderConfig};
use std::fs;

pub(super) fn cmd_publish(dry_run: bool, loaded_kitchen: Option<&LoadedKitchen>, cfg: &RenderConfig) -> i32 {
    let kitchen = match require_kitchen(loaded_kitchen, "pantry publish", cfg) {
        Ok(k) => k,
        Err(code) => return code,
    };

    let name = match kitchen
        .manifest
        .project
        .name
        .as_deref()
        .filter(|s| !s.trim().is_empty())
    {
        Some(n) => n.to_string(),
        None => {
            emit_io_error(
                "pantry publish",
                "ProofOven.kitchen is missing `[project].name`",
                cfg,
            );
            return 1;
        }
    };

    let version = match kitchen
        .manifest
        .project
        .version
        .as_deref()
        .filter(|s| !s.trim().is_empty())
    {
        Some(v) => v.to_string(),
        None => {
            emit_io_error(
                "pantry publish",
                "ProofOven.kitchen is missing `[project].version`",
                cfg,
            );
            return 1;
        }
    };

    if let Err(e) = validate_package_name(&name) {
        emit_io_error("pantry publish", &e, cfg);
        return 1;
    }

    if let Err(e) = parse_semver(&version) {
        emit_io_error("pantry publish", &e, cfg);
        return 1;
    }

    let license = kitchen
        .manifest
        .project
        .license
        .as_deref()
        .unwrap_or("MIT")
        .to_string();
    if !is_license_allowed(&license) {
        emit_io_error(
            "pantry publish",
            &format!(
                "disallowed license `{license}` (expected an allowed permissive license such as MIT)"
            ),
            cfg,
        );
        return 1;
    }

    let lock = match build_lockfile(Some(kitchen)) {
        Ok(l) => l,
        Err(e) => {
            emit_io_error("pantry publish", &e, cfg);
            return 1;
        }
    };

    let manifest_blake3 = lock.manifest_blake3.clone().unwrap_or_default();
    let mut pkg_hasher = blake3::Hasher::new();
    pkg_hasher.update(b"proofoven-release-v1:");
    pkg_hasher.update(name.as_bytes());
    pkg_hasher.update(b"@");
    pkg_hasher.update(version.as_bytes());
    pkg_hasher.update(b"\n");
    for (rel, hex) in &lock.files {
        pkg_hasher.update(rel.as_bytes());
        pkg_hasher.update(b":");
        pkg_hasher.update(hex.as_bytes());
        pkg_hasher.update(b"\n");
    }
    let package_blake3 = pkg_hasher.finalize().to_hex().to_string();

    let mut sig_hasher = blake3::Hasher::new();
    sig_hasher.update(b"proofoven-sign-payload-v1:");
    sig_hasher.update(name.as_bytes());
    sig_hasher.update(b"@");
    sig_hasher.update(version.as_bytes());
    sig_hasher.update(b":");
    sig_hasher.update(package_blake3.as_bytes());
    sig_hasher.update(b":");
    sig_hasher.update(manifest_blake3.as_bytes());
    let signing_payload_blake3 = sig_hasher.finalize().to_hex().to_string();

    let receipt_path = if dry_run {
        None
    } else {
        let rel_dir = kitchen.dir.join(".proofoven").join("releases");
        if let Err(e) = fs::create_dir_all(&rel_dir) {
            emit_io_error(
                "pantry publish",
                &format!("failed to create `{}`: {e}", rel_dir.display()),
                cfg,
            );
            return 1;
        }
        let canon_rel_dir = match fs::canonicalize(&rel_dir) {
            Ok(p) => p,
            Err(e) => {
                emit_io_error(
                    "pantry publish",
                    &format!("failed to canonicalize `{}`: {e}", rel_dir.display()),
                    cfg,
                );
                return 1;
            }
        };
        let filename = format!("{name}-{version}.receipt.json");
        let candidate = canon_rel_dir.join(&filename);
        if candidate.parent() != Some(canon_rel_dir.as_path())
            || !candidate.starts_with(&canon_rel_dir)
        {
            emit_io_error(
                "pantry publish",
                &format!("refusing to write release receipt outside `{}`", canon_rel_dir.display()),
                cfg,
            );
            return 1;
        }
        Some(candidate)
    };

    let receipt = serde_json::json!({
        "ok": true,
        "schema": "proofoven.pantry.release.v1",
        "dry_run": dry_run,
        "name": name,
        "version": version,
        "license": license,
        "manifest_blake3": manifest_blake3,
        "package_blake3": package_blake3,
        "signing_payload_blake3": signing_payload_blake3,
        "signature_status": "signed-ready (local receipt)",
        "file_count": lock.file_count,
        "files": lock.files,
        "dependencies": kitchen.manifest.dependencies.keys().collect::<Vec<_>>(),
        "packs": kitchen.manifest.pantry.packs.keys().collect::<Vec<_>>(),
        "receipt_path": receipt_path.as_ref().map(|p| p.display().to_string()),
    });

    if let Some(ref rp) = receipt_path {
        match serde_json::to_string_pretty(&receipt) {
            Ok(s) => {
                if let Err(e) = fs::write(rp, s) {
                    emit_io_error(
                        "pantry publish",
                        &format!("failed to write `{}`: {e}", rp.display()),
                        cfg,
                    );
                    return 1;
                }
            }
            Err(e) => {
                emit_io_error("pantry publish", &format!("JSON serialization error: {e}"), cfg);
                return 1;
            }
        }
    }

    if cfg.is_json() {
        cfg.print_json(&receipt);
    } else {
        let badge = if dry_run {
            cfg.cyan("DRY-RUN RECEIPT")
        } else {
            cfg.emerald("✓ RELEASE RECEIPT")
        };
        let mut sec = vec![
            format!("Package    {} v{} ({license})", cfg.bold(&name), version),
            format!("Sources    {} `.oven` file(s) hashed", lock.file_count),
            format!("Pkg BLAKE3 {}", cfg.cyan(short_digest(&package_blake3))),
            format!(
                "Sign Hash  {}",
                cfg.cyan(short_digest(&signing_payload_blake3))
            ),
            format!("Status     signed-ready (local receipt)"),
        ];
        if let Some(ref rp) = receipt_path {
            sec.push(format!("Receipt    {}", rp.display()));
        } else {
            sec.push("Mode       --dry-run (no release files written)".to_string());
        }
        print!(
            "{}",
            render_card(
                "ProofOven Pantry Publish",
                &badge,
                &[sec],
                cfg,
                Some((52, 211, 153))
            )
        );
    }
    0
}
