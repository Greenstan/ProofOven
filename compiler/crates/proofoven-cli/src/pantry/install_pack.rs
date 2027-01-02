use super::catalog::{find_pack_spec, supported_pack_names};
use super::lock::{
    load_existing_lockfile, load_manifest_table, probe_pack, save_manifest_table,
    sync_lockfile_from_manifest,
};
use super::mirror_install::{install_pack_from_mirror, MirrorInstallResult};
use crate::common::{emit_io_error, short_digest};
use crate::kitchen::{build_lockfile, LoadedKitchen};
use crate::render::{render_card, RenderConfig};

pub(super) fn cmd_install_pack(
    target: &str,
    mirror: Option<&str>,
    kitchen: &LoadedKitchen,
    cfg: &RenderConfig,
) -> i32 {
    let spec = match find_pack_spec(target) {
        Some(s) => s,
        None => {
            emit_io_error(
                target,
                &format!(
                    "unsupported Tier 2 pack `{target}` (supported packs: {})",
                    supported_pack_names()
                ),
                cfg,
            );
            return 1;
        }
    };
    let mut probed = probe_pack(spec);

    let effective_mirror = mirror
        .map(str::to_string)
        .or_else(|| {
            std::env::var("PROOFOVEN_PANTRY_MIRROR")
                .ok()
                .filter(|s| !s.trim().is_empty())
        });

    let mut mirror_result: Option<MirrorInstallResult> = None;
    if let Some(ref mirror_raw) = effective_mirror {
        match install_pack_from_mirror(kitchen, spec, target, mirror_raw, &mut probed, cfg) {
            Ok(mr) => mirror_result = Some(mr),
            Err(code) => return code,
        }
    }

    let mut table = match load_manifest_table(&kitchen.path) {
        Ok(t) => t,
        Err(e) => {
            emit_io_error(target, &e, cfg);
            return 1;
        }
    };

    // Record under [pantry.packs]
    let pantry_tbl = table
        .entry("pantry".to_string())
        .or_insert_with(|| toml::Value::Table(toml::Table::new()));
    if !pantry_tbl.is_table() {
        *pantry_tbl = toml::Value::Table(toml::Table::new());
    }
    let Some(pantry_map) = pantry_tbl.as_table_mut() else {
        emit_io_error(target, "failed to access `[pantry]` table in ProofOven.kitchen", cfg);
        return 1;
    };
    let packs_tbl = pantry_map
        .entry("packs".to_string())
        .or_insert_with(|| toml::Value::Table(toml::Table::new()));
    if !packs_tbl.is_table() {
        *packs_tbl = toml::Value::Table(toml::Table::new());
    }
    let mut pack_entry = toml::Table::new();
    pack_entry.insert(
        "version".to_string(),
        toml::Value::String(spec.version.to_string()),
    );
    pack_entry.insert(
        "tier".to_string(),
        toml::Value::String(spec.tier.to_string()),
    );
    pack_entry.insert(
        "status".to_string(),
        toml::Value::String(probed.status.clone()),
    );
    if let Some(ref mr) = mirror_result {
        pack_entry.insert(
            "sha256".to_string(),
            toml::Value::String(mr.sha256.clone()),
        );
    }
    let Some(packs_map) = packs_tbl.as_table_mut() else {
        emit_io_error(target, "failed to access `[pantry.packs]` table in ProofOven.kitchen", cfg);
        return 1;
    };
    packs_map.insert(target.to_string(), toml::Value::Table(pack_entry));

    // Keep [solvers].tier2_packs in sync if [solvers] exists
    if let Some(solvers) = table.get_mut("solvers").and_then(|v| v.as_table_mut()) {
        let arr = solvers
            .entry("tier2_packs".to_string())
            .or_insert_with(|| toml::Value::Array(Vec::new()));
        if let Some(list) = arr.as_array_mut() {
            let exists = list.iter().any(|v| v.as_str() == Some(target));
            if !exists {
                list.push(toml::Value::String(target.to_string()));
            }
        }
    }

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
        l.packs.insert(target.to_string(), probed.clone());
    } else {
        // Seed existing lockfile with the verified pack entry so sync preserves sha256/blake3.
        if let Ok(mut seeded) = build_lockfile(Some(kitchen)) {
            seeded.packs.insert(target.to_string(), probed.clone());
            existing = Some(seeded);
        }
    }
    let (lock_path, lock) = match sync_lockfile_from_manifest(&kitchen.path, existing) {
        Ok(x) => x,
        Err(e) => {
            emit_io_error(target, &e, cfg);
            return 1;
        }
    };

    if cfg.is_json() {
        let mut payload = serde_json::json!({
            "ok": true,
            "action": "install",
            "kind": "pack",
            "target": target,
            "pack": probed,
            "description": spec.description,
            "install_hint": spec.install_hint,
            "manifest": kitchen.path.display().to_string(),
            "lockfile": lock_path.display().to_string(),
            "workspace_blake3": lock.workspace_blake3,
        });
        if let Some(ref mr) = mirror_result
            && let Some(obj) = payload.as_object_mut()
        {
            obj.insert("sha256_verified".to_string(), serde_json::Value::Bool(true));
            obj.insert("sha256".to_string(), serde_json::Value::String(mr.sha256.clone()));
            obj.insert("blake3".to_string(), serde_json::Value::String(mr.blake3.clone()));
            obj.insert(
                "install_dir".to_string(),
                serde_json::Value::String(mr.install_dir.display().to_string()),
            );
            obj.insert(
                "payload_file".to_string(),
                serde_json::Value::String(mr.payload_filename.clone()),
            );
            obj.insert(
                "extracted_files".to_string(),
                serde_json::json!(mr.extracted_files),
            );
            obj.insert(
                "message".to_string(),
                serde_json::Value::String(format!(
                    "✓ Installed {target} (SHA-256 verified)"
                )),
            );
        }
        cfg.print_json(&payload);
    } else if let Some(ref mr) = mirror_result {
        let sec = vec![
            format!("✓ Installed {} (SHA-256 verified)", cfg.bold(spec.name)),
            format!("Pack       {} v{} ({})", cfg.bold(spec.name), spec.version, spec.tier),
            format!("Payload    {} ({} file(s))", mr.payload_filename, mr.extracted_files.len()),
            format!("InstallDir {}", mr.install_dir.display()),
            format!("SHA-256    {}", cfg.cyan(&mr.sha256)),
            format!("BLAKE3     {}", cfg.cyan(short_digest(&mr.blake3))),
            format!("Lockfile   {}", lock_path.display()),
        ];
        print!(
            "{}",
            render_card(
                "ProofOven Pantry Install",
                &cfg.emerald("✓ SHA-256 VERIFIED"),
                &[sec],
                cfg,
                Some((52, 211, 153))
            )
        );
    } else {
        let detected_str = if probed.detected.is_empty() {
            "none detected on PATH".to_string()
        } else {
            probed
                .detected
                .iter()
                .map(|(b, v)| format!("{b} ({v})"))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let badge = if probed.status == "available" {
            cfg.emerald("✓ PACK READY")
        } else {
            cfg.amber("⚠ PACK REGISTERED (BINARY MISSING)")
        };
        let accent = if probed.status == "available" {
            (52, 211, 153)
        } else {
            (245, 194, 66)
        };
        let mut sec = vec![
            format!("Pack       {} v{} ({})", cfg.bold(spec.name), spec.version, spec.tier),
            format!("Summary    {}", spec.description),
            format!("Status     {}", probed.status),
            format!("Binaries   {}", spec.binaries.join(", ")),
            format!("Detected   {detected_str}"),
            format!("BLAKE3     {}", cfg.cyan(short_digest(&probed.blake3))),
            format!("Lockfile   {}", lock_path.display()),
        ];
        if probed.detected.is_empty() {
            sec.push(format!("Hint       {}", spec.install_hint));
        }
        print!(
            "{}",
            render_card("ProofOven Pantry Install", &badge, &[sec], cfg, Some(accent))
        );
    }
    return 0;
}
