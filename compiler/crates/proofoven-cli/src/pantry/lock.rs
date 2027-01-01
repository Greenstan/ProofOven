use super::catalog::{find_catalog_package, find_pack_spec, PackSpec};
use super::fs_hash::{hash_oven_directory, hash_registry_package};
use super::semver::{is_revoked_version, resolve_sec_semver};
use crate::common::emit_io_error;
use crate::kitchen::{
    build_lockfile, discover_kitchen, LoadedKitchen, LockedPack, LockedPackage, Lockfile,
};
use crate::render::RenderConfig;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn probe_binary(bin: &str) -> Option<String> {
    let mut candidates = vec![PathBuf::from(bin)];
    if let Ok(home) = std::env::var("HOME") {
        let h = PathBuf::from(home);
        candidates.push(h.join(".elan/bin").join(bin));
        candidates.push(h.join(".local/bin").join(bin));
        candidates.push(h.join(".cargo/bin").join(bin));
    }
    for cand in candidates {
        if let Ok(out) = Command::new(&cand).arg("--version").output() {
            if out.status.success() {
                let stdout = String::from_utf8_lossy(&out.stdout);
                let stderr = String::from_utf8_lossy(&out.stderr);
                let line = stdout
                    .lines()
                    .chain(stderr.lines())
                    .find(|l| !l.trim().is_empty())
                    .map(|l| l.trim().to_string());
                return line.or_else(|| Some("present".to_string()));
            }
        }
    }
    None
}

pub(super) fn probe_pack(spec: &PackSpec) -> LockedPack {
    let mut detected = BTreeMap::new();
    for &bin in spec.binaries {
        if let Some(ver) = probe_binary(bin) {
            detected.insert(bin.to_string(), ver);
        }
    }
    let status = if detected.is_empty() {
        "missing-binary".to_string()
    } else {
        "available".to_string()
    };
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"proofoven-pack-v1:");
    hasher.update(spec.name.as_bytes());
    hasher.update(b":");
    hasher.update(spec.version.as_bytes());
    hasher.update(b":");
    hasher.update(spec.tier.as_bytes());
    hasher.update(b":");
    hasher.update(spec.binaries.join(",").as_bytes());
    let blake3 = hasher.finalize().to_hex().to_string();

    LockedPack {
        pack: spec.name.to_string(),
        version: spec.version.to_string(),
        tier: spec.tier.to_string(),
        status,
        binaries: spec.binaries.iter().map(|s| (*s).to_string()).collect(),
        detected,
        blake3,
        license: spec.license.to_string(),
    }
}

pub(super) fn require_kitchen<'a>(
    loaded_kitchen: Option<&'a LoadedKitchen>,
    cmd_name: &str,
    cfg: &RenderConfig,
) -> Result<&'a LoadedKitchen, i32> {
    match loaded_kitchen {
        Some(k) => Ok(k),
        None => {
            emit_io_error(
                cmd_name,
                "no `ProofOven.kitchen` found in current directory or ancestors (run `oven init` or pass `--manifest <path>`)",
                cfg,
            );
            Err(1)
        }
    }
}

pub(super) fn load_manifest_table(path: &Path) -> Result<toml::Table, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    raw.parse::<toml::Table>()
        .map_err(|e| format!("failed to parse `{}` as TOML: {e}", path.display()))
}

pub(super) fn save_manifest_table(path: &Path, table: &toml::Table) -> Result<(), String> {
    let serialized = toml::to_string_pretty(table)
        .map_err(|e| format!("failed to serialize `{}`: {e}", path.display()))?;
    fs::write(path, serialized)
        .map_err(|e| format!("failed to write `{}`: {e}", path.display()))
}

pub(super) fn load_existing_lockfile(dir: &Path) -> Result<Option<Lockfile>, String> {
    let lock_path = dir.join("proofoven.lock");
    if !lock_path.is_file() {
        return Ok(None);
    }
    let raw = fs::read_to_string(&lock_path)
        .map_err(|e| format!("failed to read `{}`: {e}", lock_path.display()))?;
    let lock: Lockfile = toml::from_str(&raw)
        .map_err(|e| format!("failed to parse `{}`: {e}", lock_path.display()))?;
    Ok(Some(lock))
}

fn recompute_workspace_blake3(lock: &mut Lockfile) {
    let mut hasher = blake3::Hasher::new();
    if let Some(ref mh) = lock.manifest_blake3 {
        hasher.update(b"manifest:");
        hasher.update(mh.as_bytes());
        hasher.update(b"\n");
    }
    for (k, v) in &lock.files {
        hasher.update(k.as_bytes());
        hasher.update(b":");
        hasher.update(v.as_bytes());
        hasher.update(b"\n");
    }
    for (name, pkg) in &lock.packages {
        hasher.update(b"pkg:");
        hasher.update(name.as_bytes());
        hasher.update(b"@");
        hasher.update(pkg.version.as_bytes());
        hasher.update(b":");
        hasher.update(pkg.blake3.as_bytes());
        hasher.update(b"\n");
    }
    for (name, pack) in &lock.packs {
        hasher.update(b"pack:");
        hasher.update(name.as_bytes());
        hasher.update(b"@");
        hasher.update(pack.version.as_bytes());
        hasher.update(b":");
        hasher.update(pack.blake3.as_bytes());
        hasher.update(b"\n");
    }
    lock.workspace_blake3 = hasher.finalize().to_hex().to_string();
}

pub(super) fn write_lockfile_direct(dir: &Path, lock: &mut Lockfile) -> Result<PathBuf, String> {
    recompute_workspace_blake3(lock);
    let lock_path = dir.join("proofoven.lock");
    let toml_out = toml::to_string_pretty(lock)
        .map_err(|e| format!("failed to serialize proofoven.lock: {e}"))?;
    fs::write(&lock_path, toml_out)
        .map_err(|e| format!("failed to write `{}`: {e}", lock_path.display()))?;
    Ok(lock_path)
}

#[derive(Debug, Clone)]
pub(super) struct ParsedDep {
    pub(super) req: String,
    pub(super) path: Option<String>,
}

pub(super) fn parse_dep_value(val: &toml::Value) -> ParsedDep {
    match val {
        toml::Value::String(s) => ParsedDep {
            req: s.clone(),
            path: None,
        },
        toml::Value::Table(t) => {
            let req = t
                .get("version")
                .and_then(|v| v.as_str())
                .unwrap_or("^0.1.0")
                .to_string();
            let path = t.get("path").and_then(|v| v.as_str()).map(str::to_string);
            ParsedDep { req, path }
        }
        _ => ParsedDep {
            req: "^0.1.0".to_string(),
            path: None,
        },
    }
}

pub(super) fn resolve_dep_path(manifest_dir: &Path, dep_path: &str) -> PathBuf {
    let p = Path::new(dep_path);
    if p.is_absolute() {
        p.to_path_buf()
    } else {
        manifest_dir.join(p)
    }
}

pub(super) fn lock_package_entry(
    name: &str,
    req: &str,
    dep_path: Option<&str>,
    manifest_dir: &Path,
) -> Result<LockedPackage, String> {
    let catalog = find_catalog_package(name);
    let version = resolve_sec_semver(req, catalog.map(|c| c.version))?;
    let license = catalog
        .map(|c| c.license.to_string())
        .or_else(|| Some("MIT".to_string()));
    let revoked = is_revoked_version(&version);

    if let Some(p_str) = dep_path {
        let abs_dir = resolve_dep_path(manifest_dir, p_str);
        let (digest, file_count, _) = hash_oven_directory(name, &abs_dir)?;
        Ok(LockedPackage {
            version,
            req: req.to_string(),
            source: "path".to_string(),
            path: Some(p_str.to_string()),
            blake3: digest,
            file_count,
            license,
            revoked,
        })
    } else {
        let digest = hash_registry_package(
            name,
            &version,
            license.as_deref().unwrap_or("MIT"),
        );
        Ok(LockedPackage {
            version,
            req: req.to_string(),
            source: if catalog.is_some() {
                "catalog".to_string()
            } else {
                "registry".to_string()
            },
            path: None,
            blake3: digest,
            file_count: 0,
            license,
            revoked,
        })
    }
}

pub(super) fn sync_lockfile_from_manifest(
    manifest_path: &Path,
    existing: Option<Lockfile>,
) -> Result<(PathBuf, Lockfile), String> {
    let reloaded = discover_kitchen(Some(manifest_path), None)?
        .ok_or_else(|| format!("manifest `{}` disappeared", manifest_path.display()))?;
    let mut lock = build_lockfile(Some(&reloaded))?;
    let existing_pkgs = existing.as_ref().map(|l| &l.packages);
    let existing_packs = existing.as_ref().map(|l| &l.packs);

    for (name, val) in &reloaded.manifest.dependencies {
        let parsed = parse_dep_value(val);
        if let Some(prev) = existing_pkgs.and_then(|m| m.get(name))
            && prev.req == parsed.req
            && prev.path == parsed.path
        {
            lock.packages.insert(name.clone(), prev.clone());
        } else {
            let entry = lock_package_entry(
                name,
                &parsed.req,
                parsed.path.as_deref(),
                &reloaded.dir,
            )?;
            lock.packages.insert(name.clone(), entry);
        }
    }

    for pack_name in reloaded.manifest.pantry.packs.keys() {
        if let Some(prev) = existing_packs.and_then(|m| m.get(pack_name)) {
            lock.packs.insert(pack_name.clone(), prev.clone());
        } else if let Some(spec) = find_pack_spec(pack_name) {
            lock.packs.insert(pack_name.clone(), probe_pack(spec));
        }
    }

    let lock_path = write_lockfile_direct(&reloaded.dir, &mut lock)?;
    Ok((lock_path, lock))
}
