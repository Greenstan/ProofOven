use super::catalog::PackSpec;
use super::fs_hash::{normalize_rel_path, sha256_hex};
use super::local_trust::{compute_files_blake3, read_regular_file_under};
use super::mirror::{
    copy_extracted_files, locate_mirror_pack_payload, resolve_mirror_path, try_extract_tar,
    validate_extracted_pack,
};
use crate::common::emit_io_error;
use crate::kitchen::{LoadedKitchen, LockedPack};
use crate::render::RenderConfig;
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

pub(super) struct MirrorInstallResult {
    pub(super) sha256: String,
    pub(super) blake3: String,
    pub(super) install_dir: PathBuf,
    pub(super) payload_filename: String,
    pub(super) extracted_files: Vec<String>,
}

pub(super) fn install_pack_from_mirror(
    kitchen: &LoadedKitchen,
    spec: &PackSpec,
    target: &str,
    mirror_raw: &str,
    probed: &mut LockedPack,
    cfg: &RenderConfig,
) -> Result<MirrorInstallResult, i32> {
    let mirror_dir = resolve_mirror_path(mirror_raw);
    let located = match locate_mirror_pack_payload(&mirror_dir, target) {
        Ok(l) => l,
        Err(e) => {
            emit_io_error(target, &e, cfg);
            return Err(1);
        }
    };

    let pack_short = target.strip_prefix("@pack/").unwrap_or(target);
    let staging_root = kitchen.dir.join(".proofoven/pantry/.staging");
    let staging_dir = staging_root.join(format!("{pack_short}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&staging_dir);
    if let Err(e) = fs::create_dir_all(&staging_dir) {
        emit_io_error(
            target,
            &format!("failed to create staging dir `{}`: {e}", staging_dir.display()),
            cfg,
        );
        return Err(1);
    }

    let staged_payload = staging_dir.join(&located.payload_filename);
    if let Err(e) = fs::copy(&located.payload_path, &staged_payload) {
        let _ = fs::remove_dir_all(&staging_dir);
        emit_io_error(
            target,
            &format!(
                "failed to stage payload from `{}`: {e}",
                located.payload_path.display()
            ),
            cfg,
        );
        return Err(1);
    }

    let payload_bytes = match read_regular_file_under(&staging_dir, &staged_payload) {
        Ok(b) => b,
        Err(e) => {
            let _ = fs::remove_dir_all(&staging_dir);
            emit_io_error(target, &format!("failed to read staged payload: {e}"), cfg);
            return Err(1);
        }
    };

    let actual_sha256 = sha256_hex(&payload_bytes);
    let expected_norm = located.expected_sha256.trim().to_ascii_lowercase();
    if actual_sha256 != expected_norm {
        // Clean rollback: delete staging files and do NOT mutate ProofOven.kitchen or proofoven.lock.
        let _ = fs::remove_dir_all(&staging_dir);
        let _ = fs::remove_dir(&staging_root);
        let msg = format!(
            "E_PANTRY_SHA256_MISMATCH: SHA-256 verification failed for `{target}` ({}): expected `{expected_norm}`, got `{actual_sha256}`; rolled back staging files without modifying ProofOven.kitchen or proofoven.lock",
            located.payload_filename
        );
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "code": "E_PANTRY_SHA256_MISMATCH",
                "target": target,
                "mirror": mirror_raw,
                "file": located.payload_filename,
                "expected_sha256": expected_norm,
                "actual_sha256": actual_sha256,
                "rolled_back": true,
                "error": msg,
            }));
        } else {
            emit_io_error(target, &msg, cfg);
        }
        return Err(1);
    }

    let actual_blake3 = blake3::hash(&payload_bytes).to_hex().to_string();
    let staged_extract_dir = staging_dir.join("extracted");
    if let Err(e) = fs::create_dir_all(&staged_extract_dir) {
        let _ = fs::remove_dir_all(&staging_dir);
        emit_io_error(
            target,
            &format!(
                "failed to create staging extract dir `{}`: {e}",
                staged_extract_dir.display()
            ),
            cfg,
        );
        return Err(1);
    }

    let extracted_files = match try_extract_tar(&payload_bytes, &staged_extract_dir) {
        Ok(files) => match validate_extracted_pack(spec, &files) {
            Ok(()) => files,
            Err(reason) => {
                let _ = fs::remove_dir_all(&staging_dir);
                let _ = fs::remove_dir(&staging_root);
                let msg = format!(
                    "E_PANTRY_INVALID_ARCHIVE: mirror payload validation failed for `{target}` ({}): {reason}; rolled back staging files without modifying ProofOven.kitchen or proofoven.lock",
                    located.payload_filename
                );
                if cfg.is_json() {
                    cfg.print_json(&serde_json::json!({
                        "ok": false,
                        "code": "E_PANTRY_INVALID_ARCHIVE",
                        "target": target,
                        "mirror": mirror_raw,
                        "file": located.payload_filename,
                        "rolled_back": true,
                        "error": msg,
                    }));
                } else {
                    emit_io_error(target, &msg, cfg);
                }
                return Err(1);
            }
        },
        Err(e) => {
            let _ = fs::remove_dir_all(&staging_dir);
            let _ = fs::remove_dir(&staging_root);
            let msg = format!(
                "E_PANTRY_INVALID_ARCHIVE: failed to extract pack archive `{}` for `{target}`: {e}; rolled back staging files without modifying ProofOven.kitchen or proofoven.lock",
                located.payload_filename
            );
            if cfg.is_json() {
                cfg.print_json(&serde_json::json!({
                    "ok": false,
                    "code": "E_PANTRY_INVALID_ARCHIVE",
                    "target": target,
                    "mirror": mirror_raw,
                    "file": located.payload_filename,
                    "rolled_back": true,
                    "error": msg,
                }));
            } else {
                emit_io_error(target, &msg, cfg);
            }
            return Err(1);
        }
    };

    let packs_root = kitchen.dir.join(".proofoven/pantry/packs");
    if let Err(e) = fs::create_dir_all(&packs_root) {
        let _ = fs::remove_dir_all(&staging_dir);
        let _ = fs::remove_dir(&staging_root);
        emit_io_error(
            target,
            &format!("failed to create packs root `{}`: {e}", packs_root.display()),
            cfg,
        );
        return Err(1);
    }
    if let (Ok(canon_kitchen), Ok(canon_packs)) = (
        fs::canonicalize(&kitchen.dir),
        fs::canonicalize(&packs_root),
    ) && !canon_packs.starts_with(&canon_kitchen)
    {
        let _ = fs::remove_dir_all(&staging_dir);
        let _ = fs::remove_dir(&staging_root);
        emit_io_error(
            target,
            "refusing to install pack: `.proofoven/pantry/packs` escapes workspace root",
            cfg,
        );
        return Err(1);
    }

    let install_dir = packs_root.join(pack_short);
    if let Ok(meta) = fs::symlink_metadata(&install_dir)
        && meta.file_type().is_symlink()
    {
        let _ = fs::remove_dir_all(&staging_dir);
        let _ = fs::remove_dir(&staging_root);
        emit_io_error(
            target,
            &format!(
                "refusing to install pack: pre-existing symlink at `{}`",
                install_dir.display()
            ),
            cfg,
        );
        return Err(1);
    }

    let tmp_install_dir = packs_root.join(format!(".tmp-{pack_short}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_install_dir);
    if let Err(e) =
        copy_extracted_files(&staged_extract_dir, &tmp_install_dir, &extracted_files)
    {
        let _ = fs::remove_dir_all(&tmp_install_dir);
        let _ = fs::remove_dir_all(&staging_dir);
        let _ = fs::remove_dir(&staging_root);
        emit_io_error(target, &e, cfg);
        return Err(1);
    }

    let mut file_blake3s: BTreeMap<String, String> = BTreeMap::new();
    for rel in &extracted_files {
        let installed_file = tmp_install_dir.join(rel);
        match read_regular_file_under(&tmp_install_dir, &installed_file) {
            Ok(bytes) => {
                file_blake3s.insert(rel.clone(), blake3::hash(&bytes).to_hex().to_string());
            }
            Err(e) => {
                let _ = fs::remove_dir_all(&tmp_install_dir);
                let _ = fs::remove_dir_all(&staging_dir);
                let _ = fs::remove_dir(&staging_root);
                emit_io_error(
                    target,
                    &format!("failed to hash extracted pack file `{rel}`: {e}"),
                    cfg,
                );
                return Err(1);
            }
        }
    }
    let files_blake3 = compute_files_blake3(&file_blake3s);

    let has_live_binary = spec
        .binaries
        .iter()
        .any(|b| probed.detected.contains_key(*b));
    let pack_status = if has_live_binary {
        "available".to_string()
    } else {
        "installed-mirror".to_string()
    };

    let receipt = serde_json::json!({
        "pack": target,
        "version": spec.version,
        "status": pack_status,
        "sha256": actual_sha256,
        "blake3": actual_blake3,
        "files_blake3": files_blake3,
        "payload_file": located.payload_filename,
        "extracted_files": extracted_files,
        "file_blake3s": file_blake3s,
        "mirror": mirror_raw,
    });
    if let Ok(receipt_str) = serde_json::to_string_pretty(&receipt) {
        if let Err(e) = fs::write(tmp_install_dir.join("pack.receipt.json"), receipt_str) {
            let _ = fs::remove_dir_all(&tmp_install_dir);
            let _ = fs::remove_dir_all(&staging_dir);
            let _ = fs::remove_dir(&staging_root);
            emit_io_error(
                target,
                &format!("failed to write pack receipt: {e}"),
                cfg,
            );
            return Err(1);
        }
    }

    let backup_dir = packs_root.join(format!(".bak-{pack_short}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&backup_dir);
    let had_existing = install_dir.exists();
    if had_existing {
        if let Err(e) = fs::rename(&install_dir, &backup_dir) {
            let _ = fs::remove_dir_all(&tmp_install_dir);
            let _ = fs::remove_dir_all(&staging_dir);
            let _ = fs::remove_dir(&staging_root);
            emit_io_error(
                target,
                &format!("failed to move existing pack aside: {e}"),
                cfg,
            );
            return Err(1);
        }
    }
    if let Err(e) = fs::rename(&tmp_install_dir, &install_dir) {
        if had_existing {
            let _ = fs::rename(&backup_dir, &install_dir);
        }
        let _ = fs::remove_dir_all(&tmp_install_dir);
        let _ = fs::remove_dir_all(&staging_dir);
        let _ = fs::remove_dir(&staging_root);
        emit_io_error(
            target,
            &format!("failed to finalize atomic pack install: {e}"),
            cfg,
        );
        return Err(1);
    }
    if had_existing {
        let _ = fs::remove_dir_all(&backup_dir);
    }

    // Clean up staging directory after successful install.
    let _ = fs::remove_dir_all(&staging_dir);
    let _ = fs::remove_dir(&staging_root);

    probed.status = pack_status;
    probed.blake3 = actual_blake3.clone();
    probed.files_blake3 = Some(files_blake3);
    probed
        .detected
        .insert("sha256".to_string(), actual_sha256.clone());
    probed
        .detected
        .insert("payload".to_string(), located.payload_filename.clone());
    probed.detected.insert(
        "install_dir".to_string(),
        normalize_rel_path(&install_dir, &kitchen.dir),
    );

    Ok(MirrorInstallResult {
        sha256: actual_sha256,
        blake3: actual_blake3,
        install_dir,
        payload_filename: located.payload_filename,
        extracted_files,
    })
}
