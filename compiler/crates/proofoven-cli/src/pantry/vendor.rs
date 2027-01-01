use super::fs_hash::{collect_oven_files, normalize_rel_path};
use super::lock::{
    load_existing_lockfile, require_kitchen, resolve_dep_path, sync_lockfile_from_manifest,
};
use crate::common::{emit_io_error, short_digest};
use crate::kitchen::LoadedKitchen;
use crate::render::{render_card, RenderConfig};
use serde::Serialize;
use std::fs;
use std::path::Path;

#[derive(Debug, Serialize)]
struct VendoredPackageInfo {
    name: String,
    version: String,
    source: String,
    blake3: String,
    file_count: usize,
    dest: Option<String>,
}

pub(super) fn cmd_vendor(
    out_override: Option<&Path>,
    loaded_kitchen: Option<&LoadedKitchen>,
    cfg: &RenderConfig,
) -> i32 {
    let kitchen = match require_kitchen(loaded_kitchen, "pantry vendor", cfg) {
        Ok(k) => k,
        Err(code) => return code,
    };

    let out_dir = match out_override {
        Some(p) => p.to_path_buf(),
        None => kitchen.dir.join(".proofoven").join("pantry"),
    };

    // Ensure lockfile is up to date
    let existing = match load_existing_lockfile(&kitchen.dir) {
        Ok(l) => l,
        Err(e) => {
            emit_io_error("pantry vendor", &e, cfg);
            return 1;
        }
    };
    let (lock_path, lock) = match sync_lockfile_from_manifest(&kitchen.path, existing) {
        Ok(x) => x,
        Err(e) => {
            emit_io_error("pantry vendor", &e, cfg);
            return 1;
        }
    };

    if let Err(e) = fs::create_dir_all(&out_dir) {
        emit_io_error(
            "pantry vendor",
            &format!("failed to create `{}`: {e}", out_dir.display()),
            cfg,
        );
        return 1;
    }

    let mut vendored_packages: Vec<VendoredPackageInfo> = Vec::new();
    let packages_root = out_dir.join("packages");

    for (name, pkg) in &lock.packages {
        if let Some(ref p_str) = pkg.path {
            let src_dir = resolve_dep_path(&kitchen.dir, p_str);
            let mut oven_files = Vec::new();
            if let Err(e) = collect_oven_files(&src_dir, &mut oven_files) {
                emit_io_error(name, &e, cfg);
                return 1;
            }
            let dest_dir = packages_root.join(name);
            if let Err(e) = fs::create_dir_all(&dest_dir) {
                emit_io_error(
                    name,
                    &format!("failed to create `{}`: {e}", dest_dir.display()),
                    cfg,
                );
                return 1;
            }
            for src_file in &oven_files {
                let rel = normalize_rel_path(src_file, &src_dir);
                let dst_file = dest_dir.join(&rel);
                if let Some(parent) = dst_file.parent()
                    && let Err(e) = fs::create_dir_all(parent)
                {
                    emit_io_error(name, &format!("failed to create `{}`: {e}", parent.display()), cfg);
                    return 1;
                }
                if let Err(e) = fs::copy(src_file, &dst_file) {
                    emit_io_error(
                        name,
                        &format!(
                            "failed to vendor `{}` -> `{}`: {e}",
                            src_file.display(),
                            dst_file.display()
                        ),
                        cfg,
                    );
                    return 1;
                }
            }
            vendored_packages.push(VendoredPackageInfo {
                name: name.clone(),
                version: pkg.version.clone(),
                source: pkg.source.clone(),
                blake3: pkg.blake3.clone(),
                file_count: oven_files.len(),
                dest: Some(dest_dir.display().to_string()),
            });
        } else {
            vendored_packages.push(VendoredPackageInfo {
                name: name.clone(),
                version: pkg.version.clone(),
                source: pkg.source.clone(),
                blake3: pkg.blake3.clone(),
                file_count: 0,
                dest: None,
            });
        }
    }

    // Snapshot proofoven.lock into vendor dir
    let lock_snapshot = out_dir.join("proofoven.lock");
    if let Err(e) = fs::copy(&lock_path, &lock_snapshot) {
        emit_io_error(
            "pantry vendor",
            &format!("failed to snapshot lockfile: {e}"),
            cfg,
        );
        return 1;
    }

    let vendor_manifest = serde_json::json!({
        "schema": "proofoven.pantry.vendor.v1",
        "airgapped_ready": true,
        "manifest_blake3": lock.manifest_blake3,
        "workspace_blake3": lock.workspace_blake3,
        "lockfile_snapshot": lock_snapshot.display().to_string(),
        "vendored_packages": vendored_packages,
        "packs": lock.packs,
    });
    let manifest_json_path = out_dir.join("vendor-manifest.json");
    match serde_json::to_string_pretty(&vendor_manifest) {
        Ok(s) => {
            if let Err(e) = fs::write(&manifest_json_path, s) {
                emit_io_error(
                    "pantry vendor",
                    &format!("failed to write `{}`: {e}", manifest_json_path.display()),
                    cfg,
                );
                return 1;
            }
        }
        Err(e) => {
            emit_io_error("pantry vendor", &format!("JSON serialization error: {e}"), cfg);
            return 1;
        }
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "action": "vendor",
            "out_dir": out_dir.display().to_string(),
            "vendor_manifest": manifest_json_path.display().to_string(),
            "lockfile_snapshot": lock_snapshot.display().to_string(),
            "vendored_packages": vendored_packages,
            "pack_count": lock.packs.len(),
            "workspace_blake3": lock.workspace_blake3,
        }));
    } else {
        let sec = vec![
            format!("Output Dir {}", cfg.bold(&out_dir.display().to_string())),
            format!("Snapshot   {}", lock_snapshot.display()),
            format!("Manifest   {}", manifest_json_path.display()),
            format!(
                "Packages   {} package(s) vendored, {} pack(s) recorded",
                vendored_packages.len(),
                lock.packs.len()
            ),
            format!(
                "Workspace  {}",
                cfg.cyan(short_digest(&lock.workspace_blake3))
            ),
        ];
        print!(
            "{}",
            render_card(
                "ProofOven Pantry Vendor",
                &cfg.emerald("✓ VENDORED"),
                &[sec],
                cfg,
                Some((52, 211, 153))
            )
        );
    }
    0
}
