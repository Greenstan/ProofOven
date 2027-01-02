use crate::kitchen::{LockedPack, Lockfile};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};

/// Compute a domain-separated BLAKE3 digest over sorted `(rel_path, file_blake3)` entries.
/// Each entry count, relative path length, and hex digest length is prefixed with `u64::to_be_bytes`
/// so concatenation is unambiguous.
pub(crate) fn compute_files_blake3(file_blake3s: &BTreeMap<String, String>) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"proofoven-pack-files-v1\0");
    hasher.update(&(file_blake3s.len() as u64).to_be_bytes());
    for (rel_path, hash) in file_blake3s {
        hasher.update(&(rel_path.len() as u64).to_be_bytes());
        hasher.update(rel_path.as_bytes());
        hasher.update(&(hash.len() as u64).to_be_bytes());
        hasher.update(hash.as_bytes());
    }
    hasher.finalize().to_hex().to_string()
}

pub(crate) fn is_safe_relative_subpath(rel: &str) -> bool {
    if rel.is_empty() || rel.contains('\\') || rel.contains('\0') {
        return false;
    }
    let p = Path::new(rel);
    !p.is_absolute()
        && !p
            .components()
            .any(|c| matches!(c, Component::ParentDir | Component::RootDir | Component::Prefix(_)))
}

/// Read `path` only after verifying it is a regular non-symlink file contained under `root`.
/// Rejects symlinks, FIFOs, sockets, devices, directories, and path escapes before opening.
pub(crate) fn read_regular_file_under(root: &Path, path: &Path) -> Result<Vec<u8>, String> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| format!("failed to stat `{}`: {e}", path.display()))?;
    if meta.file_type().is_symlink() {
        return Err(format!(
            "refusing to read symlink `{}`",
            path.display()
        ));
    }
    if !meta.is_file() {
        return Err(format!(
            "refusing to read non-regular file `{}`",
            path.display()
        ));
    }
    let canon_root = fs::canonicalize(root)
        .map_err(|e| format!("failed to canonicalize root `{}`: {e}", root.display()))?;
    let canon_path = fs::canonicalize(path)
        .map_err(|e| format!("failed to canonicalize `{}`: {e}", path.display()))?;
    if !canon_path.starts_with(&canon_root) {
        return Err(format!(
            "refusing to read `{}` escaping root `{}`",
            path.display(),
            root.display()
        ));
    }
    fs::read(&canon_path).map_err(|e| format!("failed to read `{}`: {e}", path.display()))
}

fn trust_local_pantry_env() -> bool {
    std::env::var("PROOFOVEN_TRUST_LOCAL_PANTRY").as_deref() == Ok("1")
}

fn non_symlink_dir_under(root: &Path, dir: &Path) -> Option<PathBuf> {
    let meta = fs::symlink_metadata(dir).ok()?;
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return None;
    }
    let canon_root = fs::canonicalize(root).ok()?;
    let canon_dir = fs::canonicalize(dir).ok()?;
    if !canon_dir.starts_with(&canon_root) {
        return None;
    }
    Some(canon_dir)
}

fn verify_ancestor_pack_receipt(
    ancestor: &Path,
    pack_short: &str,
) -> Option<(PathBuf, BTreeMap<String, String>)> {
    let lock_path = ancestor.join("proofoven.lock");
    let lock_bytes = read_regular_file_under(ancestor, &lock_path).ok()?;
    let lock_raw = std::str::from_utf8(&lock_bytes).ok()?;
    let lock: Lockfile = toml::from_str(lock_raw).ok()?;
    let pack_key = format!("@pack/{pack_short}");
    let locked: &LockedPack = lock.packs.get(&pack_key)?;
    let expected_fb3 = locked
        .files_blake3
        .as_deref()
        .filter(|s| !s.is_empty())?;

    let install_rel_default = format!(".proofoven/pantry/packs/{pack_short}");
    let install_dir = ancestor.join(&install_rel_default);
    let canon_install = non_symlink_dir_under(ancestor, &install_dir)?;
    if let Some(rel_dir) = locked.detected.get("install_dir") {
        if !is_safe_relative_subpath(rel_dir) {
            return None;
        }
        let locked_install_canon = non_symlink_dir_under(ancestor, &ancestor.join(rel_dir))?;
        if locked_install_canon != canon_install {
            return None;
        }
    }

    let receipt_path = canon_install.join("pack.receipt.json");
    let receipt_bytes = read_regular_file_under(&canon_install, &receipt_path).ok()?;
    let receipt: serde_json::Value = serde_json::from_slice(&receipt_bytes).ok()?;

    let rec_b3 = receipt.get("blake3").and_then(|v| v.as_str()).unwrap_or("");
    if rec_b3.is_empty() || rec_b3 != locked.blake3 {
        return None;
    }
    if let Some(locked_sha) = locked.detected.get("sha256") {
        let rec_sha = receipt.get("sha256").and_then(|v| v.as_str()).unwrap_or("");
        if rec_sha != locked_sha {
            return None;
        }
    }
    let rec_fb3 = receipt
        .get("files_blake3")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    if rec_fb3 != expected_fb3 {
        return None;
    }
    let file_obj = receipt.get("file_blake3s").and_then(|v| v.as_object())?;
    let mut file_map = BTreeMap::new();
    for (rel_file, expected_val) in file_obj {
        let expected_hex = expected_val.as_str()?;
        if !is_safe_relative_subpath(rel_file) {
            return None;
        }
        file_map.insert(rel_file.clone(), expected_hex.to_string());
    }
    if compute_files_blake3(&file_map) != expected_fb3 {
        return None;
    }
    Some((canon_install, file_map))
}

fn push_install_dirs(install_dir: &Path, out: &mut Vec<PathBuf>) {
    let bin_dir = install_dir.join("bin");
    if let Some(canon_bin) = non_symlink_dir_under(install_dir, &bin_dir)
        && !out.contains(&canon_bin)
    {
        out.push(canon_bin);
    }
    let buf = install_dir.to_path_buf();
    if !out.contains(&buf) {
        out.push(buf);
    }
}

/// Return repository-local `<ancestor>/.proofoven/pantry/packs/<pack_short>/{bin,.}`
/// directories ONLY when either `PROOFOVEN_TRUST_LOCAL_PANTRY=1` is set OR
/// `<ancestor>/proofoven.lock` locks `@pack/<pack_short>` with matching `files_blake3`
/// and verified regular-file `pack.receipt.json` `file_blake3s` digests.
pub(crate) fn verified_local_pack_dirs(pack_short: &str) -> Vec<PathBuf> {
    if !is_safe_relative_subpath(pack_short) || pack_short.contains('/') {
        return Vec::new();
    }
    let trust_env = trust_local_pantry_env();
    let mut dirs = Vec::new();
    let Ok(mut cur) = std::env::current_dir() else {
        return dirs;
    };
    loop {
        let local_base = cur.join(".proofoven/pantry/packs").join(pack_short);
        if local_base.exists() {
            if trust_env {
                if let Some(canon_install) = non_symlink_dir_under(&cur, &local_base) {
                    push_install_dirs(&canon_install, &mut dirs);
                }
            } else if let Some((canon_install, file_map)) =
                verify_ancestor_pack_receipt(&cur, pack_short)
            {
                let all_ok = file_map.iter().all(|(rel, expected_hex)| {
                    let fp = canon_install.join(rel);
                    read_regular_file_under(&canon_install, &fp)
                        .map(|bytes| blake3::hash(&bytes).to_hex().as_str() == expected_hex.as_str())
                        .unwrap_or(false)
                });
                if all_ok {
                    push_install_dirs(&canon_install, &mut dirs);
                }
            }
        }
        if !cur.pop() {
            break;
        }
    }
    dirs
}

/// Verify a candidate executable right before running it when it resides inside a
/// repository-local `.proofoven/pantry/packs/<pack_short>` directory.
/// Non-local candidates (e.g. `PROOFOVEN_PANTRY_DIR`, `$HOME/.proofoven/pantry`, `PATH`)
/// return `true` untouched.
pub(crate) fn verify_local_pack_binary(candidate: &Path, pack_short: &str) -> bool {
    if !is_safe_relative_subpath(pack_short) || pack_short.contains('/') {
        return false;
    }
    let trust_env = trust_local_pantry_env();
    let Ok(mut cur) = std::env::current_dir() else {
        return true;
    };
    let mut matching_ancestor: Option<(PathBuf, PathBuf)> = None;
    loop {
        let local_base = cur.join(".proofoven/pantry/packs").join(pack_short);
        if local_base.exists() {
            let candidate_in_local = candidate.starts_with(&local_base)
                || fs::canonicalize(candidate)
                    .ok()
                    .zip(fs::canonicalize(&local_base).ok())
                    .is_some_and(|(cc, cb)| cc.starts_with(&cb));
            if candidate_in_local {
                matching_ancestor = Some((cur.clone(), local_base));
                break;
            }
        }
        if !cur.pop() {
            break;
        }
    }
    let Some((ancestor, _local_base)) = matching_ancestor else {
        return true;
    };
    let Ok(meta) = fs::symlink_metadata(candidate) else {
        return false;
    };
    if meta.file_type().is_symlink() || !meta.is_file() {
        return false;
    }
    if trust_env {
        return true;
    }
    let Some((canon_install, file_map)) = verify_ancestor_pack_receipt(&ancestor, pack_short) else {
        return false;
    };
    let Ok(canon_cand) = fs::canonicalize(candidate) else {
        return false;
    };
    let Ok(rel_path) = canon_cand.strip_prefix(&canon_install) else {
        return false;
    };
    let rel_key = rel_path
        .components()
        .map(|c| c.as_os_str().to_string_lossy().to_string())
        .collect::<Vec<_>>()
        .join("/");
    let Some(expected_hex) = file_map.get(&rel_key) else {
        return false;
    };
    read_regular_file_under(&canon_install, candidate)
        .map(|bytes| blake3::hash(&bytes).to_hex().as_str() == expected_hex.as_str())
        .unwrap_or(false)
}
