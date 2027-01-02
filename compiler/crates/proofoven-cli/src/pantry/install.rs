use super::catalog::find_catalog_package;
use super::install_pack::cmd_install_pack;
use super::lock::{
    load_existing_lockfile, load_manifest_table, lock_package_entry, require_kitchen,
    save_manifest_table, sync_lockfile_from_manifest,
};
use super::semver::validate_package_name;
use crate::common::{emit_io_error, short_digest};
use crate::kitchen::LoadedKitchen;
use crate::render::{render_card, RenderConfig};
use std::path::Path;

pub(super) fn cmd_install(
    target: &str,
    version: Option<&str>,
    path: Option<&Path>,
    mirror: Option<&str>,
    loaded_kitchen: Option<&LoadedKitchen>,
    cfg: &RenderConfig,
) -> i32 {
    let kitchen = match require_kitchen(loaded_kitchen, "pantry install", cfg) {
        Ok(k) => k,
        Err(code) => return code,
    };

    if target.starts_with("@pack/") {
        return cmd_install_pack(target, mirror, kitchen, cfg);
    }

    // Standard .oven package install
    if let Err(e) = validate_package_name(target) {
        emit_io_error(target, &e, cfg);
        return 1;
    }

    let default_ver = find_catalog_package(target)
        .map(|c| format!("^{}", c.version))
        .unwrap_or_else(|| "^0.1.0".to_string());
    let req = version.map(str::to_string).unwrap_or(default_ver);
    let path_str = path.map(|p| p.to_string_lossy().to_string());

    let locked = match lock_package_entry(target, &req, path_str.as_deref(), &kitchen.dir) {
        Ok(l) => l,
        Err(e) => {
            emit_io_error(target, &e, cfg);
            return 1;
        }
    };

    let mut table = match load_manifest_table(&kitchen.path) {
        Ok(t) => t,
        Err(e) => {
            emit_io_error(target, &e, cfg);
            return 1;
        }
    };
    let deps_tbl = table
        .entry("dependencies".to_string())
        .or_insert_with(|| toml::Value::Table(toml::Table::new()));
    if !deps_tbl.is_table() {
        *deps_tbl = toml::Value::Table(toml::Table::new());
    }
    let dep_val = if let Some(ref p) = path_str {
        let mut dt = toml::Table::new();
        dt.insert("version".to_string(), toml::Value::String(req.clone()));
        dt.insert("path".to_string(), toml::Value::String(p.clone()));
        toml::Value::Table(dt)
    } else {
        toml::Value::String(req.clone())
    };
    let Some(deps_map) = deps_tbl.as_table_mut() else {
        emit_io_error(target, "failed to access `[dependencies]` table in ProofOven.kitchen", cfg);
        return 1;
    };
    deps_map.insert(target.to_string(), dep_val);

    if let Err(e) = save_manifest_table(&kitchen.path, &table) {
        emit_io_error(target, &e, cfg);
        return 1;
    }

    let mut existing = match load_existing_lockfile(&kitchen.dir) {
        Ok(l) => l,
        Err(e) => {
            emit_io_error(target, &e, cfg);
            return 1;
        }
    };
    if let Some(ref mut l) = existing {
        l.packages.insert(target.to_string(), locked.clone());
    }
    let (lock_path, lock) = match sync_lockfile_from_manifest(&kitchen.path, existing) {
        Ok(x) => x,
        Err(e) => {
            emit_io_error(target, &e, cfg);
            return 1;
        }
    };

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "action": "install",
            "kind": "package",
            "target": target,
            "package": locked,
            "manifest": kitchen.path.display().to_string(),
            "lockfile": lock_path.display().to_string(),
            "workspace_blake3": lock.workspace_blake3,
        }));
    } else {
        let source_desc = match &locked.path {
            Some(p) => format!("path ({p}, {} `.oven` file(s))", locked.file_count),
            None => locked.source.clone(),
        };
        let sec = vec![
            format!("Package    {} v{} (req {})", cfg.bold(target), locked.version, locked.req),
            format!("Source     {source_desc}"),
            format!("BLAKE3     {}", cfg.cyan(short_digest(&locked.blake3))),
            format!("Manifest   {}", kitchen.path.display()),
            format!("Lockfile   {}", lock_path.display()),
        ];
        print!(
            "{}",
            render_card(
                "ProofOven Pantry Install",
                &cfg.emerald("✓ INSTALLED"),
                &[sec],
                cfg,
                Some((52, 211, 153))
            )
        );
    }
    0
}
