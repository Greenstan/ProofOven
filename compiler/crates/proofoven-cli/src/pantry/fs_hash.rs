use super::local_trust::read_regular_file_under;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};

fn should_skip_dir(name: &str) -> bool {
    matches!(
        name,
        "target" | ".git" | ".lake" | ".proofoven" | "node_modules" | "build"
    )
}

fn collect_oven_files_inner(
    dir: &Path,
    canon_root: &Path,
    visited_dirs: &mut BTreeSet<PathBuf>,
    out: &mut Vec<PathBuf>,
) -> Result<(), String> {
    if !dir.exists() {
        return Ok(());
    }
    let canon_dir = fs::canonicalize(dir)
        .map_err(|e| format!("failed to canonicalize directory `{}`: {e}", dir.display()))?;
    if !canon_dir.starts_with(canon_root) {
        return Err(format!(
            "refusing to traverse directory `{}` escaping root `{}`",
            dir.display(),
            canon_root.display()
        ));
    }
    if !visited_dirs.insert(canon_dir) {
        return Ok(());
    }
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("failed to read directory `{}`: {e}", dir.display()))?;
    let mut paths: Vec<PathBuf> = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| format!("directory entry error: {e}"))?;
        paths.push(entry.path());
    }
    paths.sort();
    for p in paths {
        let meta = fs::symlink_metadata(&p)
            .map_err(|e| format!("failed to stat `{}`: {e}", p.display()))?;
        if meta.file_type().is_symlink() {
            let Ok(target) = fs::canonicalize(&p) else {
                continue;
            };
            if !target.starts_with(canon_root) {
                return Err(format!(
                    "refusing to follow symlink `{}` escaping root `{}`",
                    p.display(),
                    canon_root.display()
                ));
            }
            if target.is_dir() {
                let skip = p
                    .file_name()
                    .and_then(|s| s.to_str())
                    .is_some_and(should_skip_dir);
                if !skip {
                    collect_oven_files_inner(&target, canon_root, visited_dirs, out)?;
                }
            } else if target.extension().and_then(|s| s.to_str()) == Some("oven") {
                out.push(p);
            }
        } else if meta.is_dir() {
            let skip = p
                .file_name()
                .and_then(|s| s.to_str())
                .is_some_and(should_skip_dir);
            if !skip {
                collect_oven_files_inner(&p, canon_root, visited_dirs, out)?;
            }
        } else if p.extension().and_then(|s| s.to_str()) == Some("oven") {
            out.push(p);
        }
    }
    Ok(())
}

pub(super) fn collect_oven_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if !dir.exists() {
        return Ok(());
    }
    let canon_root = fs::canonicalize(dir)
        .map_err(|e| format!("failed to canonicalize root `{}`: {e}", dir.display()))?;
    let mut visited = BTreeSet::new();
    collect_oven_files_inner(dir, &canon_root, &mut visited, out)
}

pub(super) fn normalize_rel_path(path: &Path, base: &Path) -> String {
    let rel = path.strip_prefix(base).unwrap_or(path);
    let mut parts = Vec::new();
    for c in rel.components() {
        match c {
            Component::CurDir => {}
            other => parts.push(other.as_os_str().to_string_lossy().to_string()),
        }
    }
    parts.join("/")
}

pub(super) fn hash_oven_directory(
    pkg_name: &str,
    dir: &Path,
) -> Result<(String, usize, BTreeMap<String, String>), String> {
    if !dir.exists() {
        return Err(format!("package path `{}` does not exist", dir.display()));
    }
    if !dir.is_dir() {
        return Err(format!(
            "package path `{}` is not a directory",
            dir.display()
        ));
    }
    let mut oven_files = Vec::new();
    collect_oven_files(dir, &mut oven_files)?;

    let mut per_file = BTreeMap::new();
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"proofoven-pkg-dir-v1:");
    hasher.update(pkg_name.as_bytes());
    hasher.update(b"\n");

    for file_path in &oven_files {
        let bytes = read_regular_file_under(dir, file_path)
            .map_err(|e| format!("failed to read `{}`: {e}", file_path.display()))?;
        let rel = normalize_rel_path(file_path, dir);
        let f_hex = blake3::hash(&bytes).to_hex().to_string();
        hasher.update(rel.as_bytes());
        hasher.update(b"\0");
        hasher.update(&bytes);
        hasher.update(b"\n");
        per_file.insert(rel, f_hex);
    }

    let digest = hasher.finalize().to_hex().to_string();
    Ok((digest, oven_files.len(), per_file))
}

pub(super) fn hash_registry_package(pkg_name: &str, version: &str, license: &str) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"proofoven-pkg-registry-v1:");
    hasher.update(pkg_name.as_bytes());
    hasher.update(b"@");
    hasher.update(version.as_bytes());
    hasher.update(b":");
    hasher.update(license.as_bytes());
    hasher.finalize().to_hex().to_string()
}

/// Pure-Rust FIPS 180-4 SHA-256 returning lowercase 64-char hex digest.
pub(super) fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(((data.len() + 9 + 63) / 64) * 64);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = String::with_capacity(64);
    for word in h {
        out.push_str(&format!("{word:08x}"));
    }
    out
}
