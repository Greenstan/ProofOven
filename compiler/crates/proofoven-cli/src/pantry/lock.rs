use super::audit::is_license_allowed;
use super::catalog::{find_catalog_package, find_pack_spec, PackSpec};
use super::fs_hash::{hash_oven_directory, hash_registry_package};
use super::local_trust::{
    read_regular_file_under, verified_local_pack_dirs, verify_local_pack_binary,
};
use super::semver::{
    is_revoked_version, parse_semver, resolve_sec_semver, satisfies_sec_semver,
    validate_package_name,
};
use crate::common::emit_io_error;
use crate::kitchen::{
    build_lockfile, discover_kitchen, recompute_workspace_blake3, KitchenManifest, LoadedKitchen,
    LockedPack, LockedPackage, Lockfile,
};
use crate::render::RenderConfig;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        (meta.permissions().mode() & 0o111) != 0
    }
    #[cfg(not(unix))]
    {
        true
    }
}

fn push_pack_dirs(base: &Path, pack_short: Option<&str>, out: &mut Vec<PathBuf>) {
    let packs_root = base.join("packs");
    if let Some(short) = pack_short {
        let pd = packs_root.join(short);
        out.push(pd.join("bin"));
        out.push(pd);
    }
}

fn probe_binary(bin: &str, pack_short: Option<&str>) -> Option<String> {
    let mut dirs: Vec<PathBuf> = Vec::new();
    if let Ok(pantry_dir) = std::env::var("PROOFOVEN_PANTRY_DIR")
        && !pantry_dir.trim().is_empty()
    {
        push_pack_dirs(Path::new(pantry_dir.trim()), pack_short, &mut dirs);
    }
    if let Some(short) = pack_short {
        dirs.extend(verified_local_pack_dirs(short));
    }
    if let Ok(home) = std::env::var("HOME") {
        let h = PathBuf::from(home);
        push_pack_dirs(&h.join(".proofoven/pantry"), pack_short, &mut dirs);
        dirs.push(h.join(".elan/bin"));
        dirs.push(h.join(".local/bin"));
        dirs.push(h.join(".cargo/bin"));
    }
    if let Ok(path_var) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path_var) {
            dirs.push(dir);
        }
    }
    for dir in dirs {
        let cand = dir.join(bin);
        if !is_executable_file(&cand) {
            continue;
        }
        if let Some(short) = pack_short
            && !verify_local_pack_binary(&cand, short)
        {
            continue;
        }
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
    let pack_short = spec.name.strip_prefix("@pack/");
    let mut detected = BTreeMap::new();
    for &bin in spec.binaries {
        if let Some(ver) = probe_binary(bin, pack_short) {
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
        files_blake3: None,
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
    let root = path.parent().unwrap_or_else(|| Path::new("."));
    let bytes = read_regular_file_under(root, path)?;
    let raw = String::from_utf8(bytes)
        .map_err(|e| format!("invalid UTF-8 in `{}`: {e}", path.display()))?;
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
    if !lock_path.exists() {
        return Ok(None);
    }
    let bytes = read_regular_file_under(dir, &lock_path)?;
    let raw = String::from_utf8(bytes)
        .map_err(|e| format!("invalid UTF-8 in `{}`: {e}", lock_path.display()))?;
    let lock: Lockfile = toml::from_str(&raw)
        .map_err(|e| format!("failed to parse `{}`: {e}", lock_path.display()))?;
    Ok(Some(lock))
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

pub(super) fn read_path_dep_manifest(dep_dir: &Path) -> Result<Option<KitchenManifest>, String> {
    let mf = dep_dir.join("ProofOven.kitchen");
    if !mf.exists() {
        return Ok(None);
    }
    let bytes = read_regular_file_under(dep_dir, &mf)
        .map_err(|e| format!("failed to read path dependency manifest `{}`: {e}", mf.display()))?;
    let raw = String::from_utf8(bytes)
        .map_err(|e| format!("invalid UTF-8 in path dependency manifest `{}`: {e}", mf.display()))?;
    let parsed = KitchenManifest::parse_toml(&raw)?;
    Ok(Some(parsed))
}

pub(super) fn inspect_path_dep_metadata(
    dep_name: &str,
    dep_dir: &Path,
    catalog_license: Option<&str>,
    visited: &mut BTreeSet<PathBuf>,
) -> Result<Option<String>, String> {
    let canon = fs::canonicalize(dep_dir)
        .map_err(|e| format!("failed to canonicalize path dependency `{dep_name}`: {e}"))?;
    if !visited.insert(canon) {
        return Ok(catalog_license.map(str::to_string));
    }
    let manifest_opt = read_path_dep_manifest(dep_dir)?;
    let Some(manifest) = manifest_opt else {
        return Ok(catalog_license.map(str::to_string));
    };
    let effective_license = manifest
        .project
        .license
        .clone()
        .or_else(|| catalog_license.map(str::to_string));
    if let Some(ref lic) = effective_license
        && !is_license_allowed(lic)
    {
        return Err(format!(
            "path dependency `{dep_name}` declares disallowed license `{lic}`"
        ));
    }
    for (sub_name, sub_val) in &manifest.dependencies {
        validate_package_name(sub_name)?;
        let sub_parsed = parse_dep_value(sub_val);
        let sub_catalog = find_catalog_package(sub_name);
        let sub_ver = resolve_sec_semver(&sub_parsed.req, sub_catalog.map(|c| c.version))?;
        if is_revoked_version(&sub_ver) {
            return Err(format!(
                "transitive dependency `{sub_name}` v{sub_ver} (required by `{dep_name}`) is revoked/yanked"
            ));
        }
        if let Some(ref sub_path_str) = sub_parsed.path {
            let sub_dir = resolve_dep_path(dep_dir, sub_path_str);
            if !sub_dir.is_dir() {
                return Err(format!(
                    "transitive path dependency `{sub_name}` of `{dep_name}` does not exist at `{}`",
                    sub_dir.display()
                ));
            }
            inspect_path_dep_metadata(
                sub_name,
                &sub_dir,
                sub_catalog.map(|c| c.license),
                visited,
            )?;
        } else {
            let Some(cat) = sub_catalog else {
                return Err(format!(
                    "unknown transitive dependency `{sub_name}` (required by `{dep_name}`); not found in catalog"
                ));
            };
            let cat_sv = parse_semver(cat.version)?;
            if !satisfies_sec_semver(&sub_parsed.req, &cat_sv)? {
                return Err(format!(
                    "transitive dependency `{sub_name}` requirement `{}` is not satisfied by catalog version {}",
                    sub_parsed.req, cat.version
                ));
            }
        }
    }
    Ok(effective_license)
}

pub(super) fn lock_package_entry(
    name: &str,
    req: &str,
    dep_path: Option<&str>,
    manifest_dir: &Path,
) -> Result<LockedPackage, String> {
    validate_package_name(name)?;
    let catalog = find_catalog_package(name);
    let version = resolve_sec_semver(req, catalog.map(|c| c.version))?;
    if is_revoked_version(&version) {
        return Err(format!(
            "refusing to install/lock revoked or yanked version `{name}` v{version}"
        ));
    }

    if let Some(p_str) = dep_path {
        let abs_dir = resolve_dep_path(manifest_dir, p_str);
        let (digest, file_count, _) = hash_oven_directory(name, &abs_dir)?;
        let mut visited = BTreeSet::new();
        let license = inspect_path_dep_metadata(
            name,
            &abs_dir,
            catalog.map(|c| c.license),
            &mut visited,
        )?;
        Ok(LockedPackage {
            version,
            req: req.to_string(),
            source: "path".to_string(),
            path: Some(p_str.to_string()),
            blake3: digest,
            file_count,
            license,
            revoked: false,
        })
    } else {
        let Some(cat) = catalog else {
            return Err(format!(
                "unknown package `{name}` (not found in catalog; use `--path <dir>` for a local dependency)"
            ));
        };
        let cat_sv = parse_semver(cat.version)?;
        if !satisfies_sec_semver(req, &cat_sv)? {
            return Err(format!(
                "no available catalog version of `{name}` satisfies `{req}` (latest: {})",
                cat.version
            ));
        }
        let license = cat.license.to_string();
        let digest = hash_registry_package(name, &version, &license);
        Ok(LockedPackage {
            version,
            req: req.to_string(),
            source: "catalog".to_string(),
            path: None,
            blake3: digest,
            file_count: 0,
            license: Some(license),
            revoked: false,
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
