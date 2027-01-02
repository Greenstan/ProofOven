use super::catalog::PackSpec;
use super::fs_hash::normalize_rel_path;
use super::local_trust::{compute_files_blake3, read_regular_file_under};
use super::lock::probe_pack;
use crate::kitchen::LockedPack;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};

pub(super) fn resolve_mirror_path(mirror: &str) -> PathBuf {
    let trimmed = mirror.trim();
    if let Some(rest) = trimmed.strip_prefix("file://") {
        PathBuf::from(rest)
    } else {
        PathBuf::from(trimmed)
    }
}

pub(super) struct MirrorPackPayload {
    pub(super) payload_path: PathBuf,
    pub(super) payload_filename: String,
    pub(super) expected_sha256: String,
}

fn extract_manifest_entry(
    val: &serde_json::Value,
    pack_target: &str,
    pack_short: &str,
) -> Option<(String, String)> {
    // Direct form: { "file": "...", "sha256": "..." }
    if let (Some(f), Some(s)) = (
        val.get("file").and_then(|v| v.as_str()),
        val.get("sha256").and_then(|v| v.as_str()),
    ) {
        return Some((f.to_string(), s.to_string()));
    }
    // Nested under "packs": { "@pack/smt": { "file": ..., "sha256": ... } }
    if let Some(packs) = val.get("packs") {
        for key in [pack_target, pack_short] {
            if let Some(entry) = packs.get(key)
                && let (Some(f), Some(s)) = (
                    entry.get("file").and_then(|v| v.as_str()),
                    entry.get("sha256").and_then(|v| v.as_str()),
                )
            {
                return Some((f.to_string(), s.to_string()));
            }
        }
    }
    // Top-level keyed by pack name
    for key in [pack_target, pack_short] {
        if let Some(entry) = val.get(key)
            && let (Some(f), Some(s)) = (
                entry.get("file").and_then(|v| v.as_str()),
                entry.get("sha256").and_then(|v| v.as_str()),
            )
        {
            return Some((f.to_string(), s.to_string()));
        }
    }
    None
}

fn validate_mirror_rel_file(file_name: &str) -> Result<(), String> {
    if !is_safe_tar_rel_path(file_name) {
        return Err(format!(
            "unsafe mirror payload path `{file_name}` (absolute paths and traversal are forbidden)"
        ));
    }
    Ok(())
}

fn ensure_contained(path: &Path, canon_root: &Path, label: &str) -> Result<PathBuf, String> {
    let canon = fs::canonicalize(path)
        .map_err(|e| format!("failed to canonicalize {label} `{}`: {e}", path.display()))?;
    if !canon.starts_with(canon_root) {
        return Err(format!(
            "{label} `{}` escapes mirror root `{}`",
            path.display(),
            canon_root.display()
        ));
    }
    Ok(canon)
}

pub(super) fn locate_mirror_pack_payload(
    mirror_dir: &Path,
    pack_target: &str,
) -> Result<MirrorPackPayload, String> {
    if !mirror_dir.exists() {
        return Err(format!(
            "mirror directory `{}` does not exist",
            mirror_dir.display()
        ));
    }
    let canon_mirror = fs::canonicalize(mirror_dir)
        .map_err(|e| format!("failed to canonicalize mirror `{}`: {e}", mirror_dir.display()))?;
    let pack_short = pack_target.strip_prefix("@pack/").unwrap_or(pack_target);
    if !is_safe_tar_rel_path(pack_short) || pack_short.contains('/') {
        return Err(format!("unsafe pack target `{pack_target}`"));
    }
    let manifest_candidates = [
        mirror_dir.join(format!("{pack_short}.manifest.json")),
        mirror_dir.join(pack_short).join("manifest.json"),
        mirror_dir.join("manifest.json"),
    ];
    for mf in &manifest_candidates {
        if mf.is_file() {
            ensure_contained(mf, &canon_mirror, "mirror manifest")?;
            let raw_bytes = read_regular_file_under(&canon_mirror, mf)
                .map_err(|e| format!("failed to read mirror manifest `{}`: {e}", mf.display()))?;
            let raw = String::from_utf8(raw_bytes).map_err(|e| {
                format!("invalid UTF-8 in mirror manifest `{}`: {e}", mf.display())
            })?;
            let json: serde_json::Value = serde_json::from_str(&raw)
                .map_err(|e| format!("invalid JSON in mirror manifest `{}`: {e}", mf.display()))?;
            if let Some((file_name, expected_sha256)) =
                extract_manifest_entry(&json, pack_target, pack_short)
            {
                validate_mirror_rel_file(&file_name)?;
                let base = mf.parent().unwrap_or(mirror_dir);
                let cand1 = base.join(&file_name);
                let payload_path = if cand1.exists() {
                    cand1
                } else {
                    mirror_dir.join(&file_name)
                };
                if !payload_path.is_file() {
                    return Err(format!(
                        "mirror payload `{}` referenced by `{}` not found",
                        payload_path.display(),
                        mf.display()
                    ));
                }
                ensure_contained(&payload_path, &canon_mirror, "mirror payload")?;
                let filename = Path::new(&file_name)
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or(&file_name)
                    .to_string();
                return Ok(MirrorPackPayload {
                    payload_path,
                    payload_filename: filename,
                    expected_sha256,
                });
            }
        }
    }

    // Fallback: <pack_short>.tar or <pack_short>.bundle + <pack_short>.sha256
    for ext in ["tar", "bundle"] {
        let candidate = mirror_dir.join(format!("{pack_short}.{ext}"));
        let sha_sidecar = mirror_dir.join(format!("{pack_short}.{ext}.sha256"));
        let sha_alt = mirror_dir.join(format!("{pack_short}.sha256"));
        if candidate.is_file() {
            ensure_contained(&candidate, &canon_mirror, "mirror payload")?;
            let sha_file = if sha_sidecar.is_file() {
                Some(sha_sidecar)
            } else if sha_alt.is_file() {
                Some(sha_alt)
            } else {
                None
            };
            if let Some(sf) = sha_file {
                ensure_contained(&sf, &canon_mirror, "mirror sha256 sidecar")?;
                let raw_bytes = read_regular_file_under(&canon_mirror, &sf)
                    .map_err(|e| format!("failed to read `{}`: {e}", sf.display()))?;
                let raw = String::from_utf8(raw_bytes)
                    .map_err(|e| format!("invalid UTF-8 in `{}`: {e}", sf.display()))?;
                let expected_sha256 = raw
                    .split_whitespace()
                    .next()
                    .unwrap_or("")
                    .trim()
                    .to_string();
                return Ok(MirrorPackPayload {
                    payload_filename: format!("{pack_short}.{ext}"),
                    payload_path: candidate,
                    expected_sha256,
                });
            }
        }
    }

    Err(format!(
        "no manifest.json or verified payload found for `{pack_target}` in mirror `{}`",
        mirror_dir.display()
    ))
}

fn parse_tar_octal(field: &[u8]) -> Option<usize> {
    let s = std::str::from_utf8(field).ok()?;
    let trimmed = s.trim_matches(|c: char| c == '\0' || c.is_ascii_whitespace());
    if trimmed.is_empty() {
        return Some(0);
    }
    usize::from_str_radix(trimmed, 8).ok()
}

fn verify_tar_header_checksum(header: &[u8]) -> Result<(), String> {
    let expected = parse_tar_octal(&header[148..156])
        .ok_or_else(|| "invalid octal checksum in tar header".to_string())?;
    let mut sum = 0usize;
    for (i, &b) in header.iter().enumerate() {
        if (148..156).contains(&i) {
            sum += b' ' as usize;
        } else {
            sum += b as usize;
        }
    }
    if sum != expected {
        return Err(format!(
            "tar header checksum mismatch (expected {expected:#o}, got {sum:#o})"
        ));
    }
    Ok(())
}

pub(super) fn is_safe_tar_rel_path(raw: &str) -> bool {
    if raw.is_empty() || raw.contains('\\') || raw.contains('\0') {
        return false;
    }
    let rel = Path::new(raw);
    !rel.is_absolute()
        && !rel
            .components()
            .any(|c| matches!(c, Component::ParentDir | Component::RootDir | Component::Prefix(_)))
}

/// Extract a POSIX/ustar `.tar` archive into `dest_dir`.
/// Returns `Ok(extracted_files)` if `bytes` is a valid tar archive, or `Ok(vec![])` if not a tar archive.
pub(super) fn try_extract_tar(bytes: &[u8], dest_dir: &Path) -> Result<Vec<String>, String> {
    if bytes.len() < 512 || bytes.len() % 512 != 0 {
        return Ok(Vec::new());
    }
    let has_ustar = &bytes[257..262] == b"ustar";
    if !has_ustar {
        return Ok(Vec::new());
    }

    let mut extracted = Vec::new();
    let mut offset = 0usize;
    while offset + 512 <= bytes.len() {
        let header = &bytes[offset..offset + 512];
        if header.iter().all(|&b| b == 0) {
            break;
        }
        verify_tar_header_checksum(header)?;
        let mode = parse_tar_octal(&header[100..108])
            .ok_or_else(|| "invalid octal mode in tar archive".to_string())?;
        let name_end = header[0..100]
            .iter()
            .position(|&b| b == 0)
            .unwrap_or(100);
        let base_name = std::str::from_utf8(&header[0..name_end])
            .map_err(|_| "invalid UTF-8 filename in tar archive".to_string())?
            .trim();
        let prefix_end = header[345..500]
            .iter()
            .position(|&b| b == 0)
            .unwrap_or(155);
        let prefix = std::str::from_utf8(&header[345..345 + prefix_end])
            .map_err(|_| "invalid UTF-8 ustar prefix in tar archive".to_string())?
            .trim();
        let full_name = if prefix.is_empty() {
            base_name.to_string()
        } else if base_name.is_empty() {
            prefix.to_string()
        } else {
            format!("{prefix}/{base_name}")
        };
        let size = parse_tar_octal(&header[124..136])
            .ok_or_else(|| "invalid octal size in tar archive".to_string())?;
        let typeflag = header[156];
        let data_start = offset + 512;
        let data_end = data_start
            .checked_add(size)
            .ok_or_else(|| "tar entry size overflow".to_string())?;
        if data_end > bytes.len() {
            return Err("truncated tar archive entry".to_string());
        }

        if !full_name.is_empty() {
            if !is_safe_tar_rel_path(&full_name) {
                return Err(format!("unsafe path `{full_name}` in tar archive"));
            }
            if matches!(typeflag, b'1' | b'2') {
                return Err(format!(
                    "refusing symlink/hardlink entry `{full_name}` in tar archive"
                ));
            }
            let out_path = dest_dir.join(&full_name);
            if typeflag == b'5' {
                fs::create_dir_all(&out_path)
                    .map_err(|e| format!("failed to create dir `{}`: {e}", out_path.display()))?;
            } else if typeflag == b'0' || typeflag == 0 {
                if let Some(parent) = out_path.parent() {
                    fs::create_dir_all(parent).map_err(|e| {
                        format!("failed to create dir `{}`: {e}", parent.display())
                    })?;
                }
                fs::write(&out_path, &bytes[data_start..data_end])
                    .map_err(|e| format!("failed to extract `{}`: {e}", out_path.display()))?;
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    let safe_mode = if (mode & 0o111) != 0 { 0o755 } else { 0o644 };
                    fs::set_permissions(&out_path, fs::Permissions::from_mode(safe_mode)).map_err(
                        |e| format!("failed to set mode on `{}`: {e}", out_path.display()),
                    )?;
                }
                #[cfg(not(unix))]
                let _ = mode;
                extracted.push(full_name);
            }
        }

        let padded_size = size.div_ceil(512) * 512;
        offset = data_start
            .checked_add(padded_size)
            .ok_or_else(|| "tar offset overflow".to_string())?;
    }

    Ok(extracted)
}

/// Check whether an extracted archive entry corresponds to one of `spec`'s expected binaries.
fn is_matching_pack_binary(spec: &PackSpec, rel_path: &str) -> bool {
    let Some(file_name) = Path::new(rel_path).file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    spec.binaries.iter().any(|bin| {
        file_name == *bin
            || file_name
                .strip_prefix(bin)
                .is_some_and(|rest| rest.starts_with('.'))
    })
}

/// Validate that a mirror-extracted archive actually contains expected pack entries.
pub(super) fn validate_extracted_pack(spec: &PackSpec, extracted_files: &[String]) -> Result<(), String> {
    if extracted_files.is_empty() {
        return Err(format!(
            "archive for `{}` is not a valid ustar tar pack or contains no files",
            spec.name
        ));
    }
    let has_expected_binary = extracted_files
        .iter()
        .any(|rel| is_matching_pack_binary(spec, rel));
    if !has_expected_binary {
        return Err(format!(
            "archive for `{}` does not contain any expected pack binary ({})",
            spec.name,
            spec.binaries.join(", ")
        ));
    }
    Ok(())
}

/// Copy validated files from a staging extraction directory into the final install dir.
pub(super) fn copy_extracted_files(
    src_root: &Path,
    dest_root: &Path,
    files: &[String],
) -> Result<(), String> {
    fs::create_dir_all(dest_root)
        .map_err(|e| format!("failed to create pack install dir `{}`: {e}", dest_root.display()))?;
    for rel in files {
        if !is_safe_tar_rel_path(rel) {
            return Err(format!("unsafe extracted file path `{rel}`"));
        }
        let src = src_root.join(rel);
        let dst = dest_root.join(rel);
        let src_meta = fs::symlink_metadata(&src)
            .map_err(|e| format!("failed to stat `{}`: {e}", src.display()))?;
        if src_meta.file_type().is_symlink() || !src_meta.is_file() {
            return Err(format!("refusing to copy non-regular pack entry `{rel}`"));
        }
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create dir `{}`: {e}", parent.display()))?;
        }
        fs::copy(&src, &dst).map_err(|e| {
            format!(
                "failed to install `{}` into `{}`: {e}",
                src.display(),
                dst.display()
            )
        })?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = src_meta.permissions().mode() & 0o777;
            let safe_mode = if (mode & 0o111) != 0 { 0o755 } else { 0o644 };
            fs::set_permissions(&dst, fs::Permissions::from_mode(safe_mode)).map_err(|e| {
                format!("failed to preserve permissions on `{}`: {e}", dst.display())
            })?;
        }
    }
    Ok(())
}

fn read_pack_receipt(install_dir: &Path) -> Option<serde_json::Value> {
    let receipt_path = install_dir.join("pack.receipt.json");
    let bytes = read_regular_file_under(install_dir, &receipt_path).ok()?;
    serde_json::from_slice(&bytes).ok()
}

/// Re-probe a Tier 2 pack while preserving verified mirror provenance metadata
/// (`sha256`, `payload`, `install_dir`, `blake3`, `files_blake3`, and honest mirror status).
pub(super) fn refresh_pack_with_mirror_metadata(
    spec: &PackSpec,
    prev: Option<&LockedPack>,
    kitchen_dir: &Path,
) -> LockedPack {
    let mut refreshed = probe_pack(spec);
    let pack_short = spec.name.strip_prefix("@pack/").unwrap_or(spec.name);
    let default_install_dir = kitchen_dir.join(".proofoven/pantry/packs").join(pack_short);
    let receipt = read_pack_receipt(&default_install_dir);

    let prev_sha = prev.and_then(|p| p.detected.get("sha256")).cloned();
    let prev_payload = prev.and_then(|p| p.detected.get("payload")).cloned();
    let prev_install_dir = prev.and_then(|p| p.detected.get("install_dir")).cloned();
    let prev_files_b3 = prev.and_then(|p| p.files_blake3.clone());

    let receipt_sha = receipt
        .as_ref()
        .and_then(|r| r.get("sha256"))
        .and_then(|v| v.as_str())
        .map(str::to_string);
    let receipt_payload = receipt
        .as_ref()
        .and_then(|r| r.get("payload_file"))
        .and_then(|v| v.as_str())
        .map(str::to_string);
    let receipt_blake3 = receipt
        .as_ref()
        .and_then(|r| r.get("blake3"))
        .and_then(|v| v.as_str())
        .map(str::to_string);
    let receipt_files_b3 = receipt.as_ref().and_then(|r| {
        r.get("files_blake3")
            .and_then(|v| v.as_str())
            .map(str::to_string)
            .or_else(|| {
                let obj = r.get("file_blake3s")?.as_object()?;
                let mut map = BTreeMap::new();
                for (k, v) in obj {
                    map.insert(k.clone(), v.as_str()?.to_string());
                }
                Some(compute_files_blake3(&map))
            })
    });

    let sha256 = prev_sha.or(receipt_sha);
    let payload = prev_payload.or(receipt_payload);
    let has_mirror = sha256.is_some() || prev_install_dir.is_some() || receipt.is_some();

    if has_mirror {
        if let Some(sha) = sha256 {
            refreshed.detected.insert("sha256".to_string(), sha);
        }
        if let Some(pf) = payload {
            refreshed.detected.insert("payload".to_string(), pf);
        }
        let install_rel = prev_install_dir.unwrap_or_else(|| {
            normalize_rel_path(&default_install_dir, kitchen_dir)
        });
        let install_abs = kitchen_dir.join(&install_rel);
        refreshed
            .detected
            .insert("install_dir".to_string(), install_rel);

        if let Some(b3) = receipt_blake3.or_else(|| prev.map(|p| p.blake3.clone())) {
            refreshed.blake3 = b3;
        }
        refreshed.files_blake3 = prev_files_b3.or(receipt_files_b3);

        // Only report "available" when a live pack binary was detected on PATH;
        // otherwise keep "installed-mirror" if the verified mirror dir is intact.
        let has_live_binary = spec
            .binaries
            .iter()
            .any(|b| refreshed.detected.contains_key(*b));
        refreshed.status = if has_live_binary {
            "available".to_string()
        } else if install_abs.is_dir() && install_abs.join("pack.receipt.json").is_file() {
            "installed-mirror".to_string()
        } else {
            "missing-binary".to_string()
        };
    }

    refreshed
}
