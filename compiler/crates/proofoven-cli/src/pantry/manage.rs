use super::catalog::{find_pack_spec, CatalogEntry, CATALOG};
use super::lock::{
    load_existing_lockfile, load_manifest_table, lock_package_entry, parse_dep_value,
    require_kitchen, save_manifest_table, sync_lockfile_from_manifest, write_lockfile_direct,
};
use super::mirror::refresh_pack_with_mirror_metadata;
use crate::common::{emit_io_error, short_digest};
use crate::kitchen::{build_lockfile, LoadedKitchen};
use crate::render::{make_table, render_card, RenderConfig};
use comfy_table::Cell;
use serde::Serialize;

pub(super) fn cmd_remove(target: &str, loaded_kitchen: Option<&LoadedKitchen>, cfg: &RenderConfig) -> i32 {
    let kitchen = match require_kitchen(loaded_kitchen, "pantry remove", cfg) {
        Ok(k) => k,
        Err(code) => return code,
    };

    let mut table = match load_manifest_table(&kitchen.path) {
        Ok(t) => t,
        Err(e) => {
            emit_io_error(target, &e, cfg);
            return 1;
        }
    };

    let mut removed = false;
    let kind;
    if target.starts_with("@pack/") {
        kind = "pack";
        if let Some(packs) = table
            .get_mut("pantry")
            .and_then(|v| v.as_table_mut())
            .and_then(|p| p.get_mut("packs"))
            .and_then(|v| v.as_table_mut())
            && packs.remove(target).is_some()
        {
            removed = true;
        }
        if let Some(list) = table
            .get_mut("solvers")
            .and_then(|v| v.as_table_mut())
            .and_then(|s| s.get_mut("tier2_packs"))
            .and_then(|v| v.as_array_mut())
        {
            let before = list.len();
            list.retain(|v| v.as_str() != Some(target));
            if list.len() != before {
                removed = true;
            }
        }
    } else {
        kind = "package";
        if let Some(deps) = table.get_mut("dependencies").and_then(|v| v.as_table_mut())
            && deps.remove(target).is_some()
        {
            removed = true;
        }
    }

    if !removed {
        emit_io_error(
            target,
            &format!("`{target}` is not installed in `{}`", kitchen.path.display()),
            cfg,
        );
        return 1;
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
        l.packages.remove(target);
        l.packs.remove(target);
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
            "action": "remove",
            "kind": kind,
            "target": target,
            "manifest": kitchen.path.display().to_string(),
            "lockfile": lock_path.display().to_string(),
            "workspace_blake3": lock.workspace_blake3,
        }));
    } else {
        let sec = vec![
            format!("Removed    {} ({kind})", cfg.bold(target)),
            format!("Manifest   {}", kitchen.path.display()),
            format!("Lockfile   {} (pruned)", lock_path.display()),
        ];
        print!(
            "{}",
            render_card(
                "ProofOven Pantry Remove",
                &cfg.emerald("✓ REMOVED"),
                &[sec],
                cfg,
                Some((52, 211, 153))
            )
        );
    }
    0
}

#[derive(Debug, Serialize)]
struct UpdateItem {
    name: String,
    kind: String,
    old_blake3: Option<String>,
    new_blake3: String,
    version: String,
    changed: bool,
}

pub(super) fn cmd_update(
    target: Option<&str>,
    loaded_kitchen: Option<&LoadedKitchen>,
    cfg: &RenderConfig,
) -> i32 {
    let kitchen = match require_kitchen(loaded_kitchen, "pantry update", cfg) {
        Ok(k) => k,
        Err(code) => return code,
    };

    let existing = match load_existing_lockfile(&kitchen.dir) {
        Ok(l) => l,
        Err(e) => {
            emit_io_error("pantry update", &e, cfg);
            return 1;
        }
    };

    if let Some(t) = target {
        let has_dep = kitchen.manifest.dependencies.contains_key(t);
        let has_pack = kitchen.manifest.pantry.packs.contains_key(t);
        if !has_dep && !has_pack {
            emit_io_error(
                t,
                &format!("`{t}` is not installed in `{}`", kitchen.path.display()),
                cfg,
            );
            return 1;
        }
    }

    let mut lock = match build_lockfile(Some(kitchen)) {
        Ok(l) => l,
        Err(e) => {
            emit_io_error("pantry update", &e, cfg);
            return 1;
        }
    };

    let mut updated_items: Vec<UpdateItem> = Vec::new();

    for (name, val) in &kitchen.manifest.dependencies {
        let prev = existing.as_ref().and_then(|l| l.packages.get(name));
        let should_refresh = target.is_none() || target == Some(name.as_str());
        if !should_refresh
            && let Some(p) = prev
        {
            lock.packages.insert(name.clone(), p.clone());
            continue;
        }
        let parsed = parse_dep_value(val);
        let refreshed = match lock_package_entry(
            name,
            &parsed.req,
            parsed.path.as_deref(),
            &kitchen.dir,
        ) {
            Ok(entry) => entry,
            Err(e) => {
                emit_io_error(name, &e, cfg);
                return 1;
            }
        };
        let old_b3 = prev.map(|p| p.blake3.clone());
        let changed = old_b3.as_deref() != Some(refreshed.blake3.as_str())
            || prev.map(|p| p.version.as_str()) != Some(refreshed.version.as_str());
        updated_items.push(UpdateItem {
            name: name.clone(),
            kind: "package".to_string(),
            old_blake3: old_b3,
            new_blake3: refreshed.blake3.clone(),
            version: refreshed.version.clone(),
            changed,
        });
        lock.packages.insert(name.clone(), refreshed);
    }

    for pack_name in kitchen.manifest.pantry.packs.keys() {
        let prev = existing.as_ref().and_then(|l| l.packs.get(pack_name));
        let should_refresh = target.is_none() || target == Some(pack_name.as_str());
        if !should_refresh
            && let Some(p) = prev
        {
            lock.packs.insert(pack_name.clone(), p.clone());
            continue;
        }
        if let Some(spec) = find_pack_spec(pack_name) {
            let probed = refresh_pack_with_mirror_metadata(spec, prev, &kitchen.dir);
            let old_b3 = prev.map(|p| p.blake3.clone());
            let changed = old_b3.as_deref() != Some(probed.blake3.as_str())
                || prev.map(|p| p.status.as_str()) != Some(probed.status.as_str())
                || prev.map(|p| p.version.as_str()) != Some(probed.version.as_str());
            updated_items.push(UpdateItem {
                name: pack_name.clone(),
                kind: "pack".to_string(),
                old_blake3: old_b3,
                new_blake3: probed.blake3.clone(),
                version: probed.version.clone(),
                changed,
            });
            lock.packs.insert(pack_name.clone(), probed);
        }
    }

    let lock_path = match write_lockfile_direct(&kitchen.dir, &mut lock) {
        Ok(p) => p,
        Err(e) => {
            emit_io_error("pantry update", &e, cfg);
            return 1;
        }
    };

    let changed_count = updated_items.iter().filter(|i| i.changed).count();
    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "action": "update",
            "target": target,
            "updated": updated_items,
            "changed_count": changed_count,
            "lockfile": lock_path.display().to_string(),
            "workspace_blake3": lock.workspace_blake3,
        }));
    } else {
        let mut sec = vec![
            format!("Lockfile   {}", lock_path.display()),
            format!(
                "Workspace  {}",
                cfg.cyan(short_digest(&lock.workspace_blake3))
            ),
            format!(
                "Refreshed  {} item(s) ({changed_count} changed within SecSemVer bounds)",
                updated_items.len()
            ),
        ];
        if !updated_items.is_empty() {
            let mut tbl = make_table(&["Target", "Kind", "Version", "BLAKE3", "State"], cfg);
            for item in &updated_items {
                tbl.add_row(vec![
                    Cell::new(&item.name),
                    Cell::new(&item.kind),
                    Cell::new(&item.version),
                    Cell::new(short_digest(&item.new_blake3)),
                    Cell::new(if item.changed { "updated" } else { "up-to-date" }),
                ]);
            }
            sec.extend(tbl.to_string().lines().map(str::to_string));
        }
        print!(
            "{}",
            render_card(
                "ProofOven Pantry Update",
                &cfg.emerald("✓ UPDATED"),
                &[sec],
                cfg,
                Some((52, 211, 153))
            )
        );
    }
    0
}

pub(super) fn cmd_search(query: &str, cfg: &RenderConfig) -> i32 {
    let q = query.trim().to_ascii_lowercase();
    let matches: Vec<&CatalogEntry> = CATALOG
        .iter()
        .filter(|e| {
            q.is_empty()
                || e.name.to_ascii_lowercase().contains(&q)
                || e.kind.to_ascii_lowercase().contains(&q)
                || e.description.to_ascii_lowercase().contains(&q)
                || e.tags.iter().any(|t| t.to_ascii_lowercase().contains(&q))
        })
        .collect();

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "query": query,
            "count": matches.len(),
            "results": matches,
        }));
        return 0;
    }

    let mut sec = vec![format!(
        "Query      `{query}` ({} match(es))",
        matches.len()
    )];
    if !matches.is_empty() {
        let mut tbl = make_table(&["Name", "Kind", "Version", "Description"], cfg);
        for m in &matches {
            tbl.add_row(vec![
                Cell::new(m.name),
                Cell::new(m.kind),
                Cell::new(m.version),
                Cell::new(m.description),
            ]);
        }
        sec.extend(tbl.to_string().lines().map(str::to_string));
    } else {
        sec.push("  No matching packages, stdlib modules, assumptions, detectors, or packs.".to_string());
    }
    print!(
        "{}",
        render_card(
            "ProofOven Pantry Search",
            &cfg.cyan(&format!("{} FOUND", matches.len())),
            &[sec],
            cfg,
            Some((125, 211, 252))
        )
    );
    0
}
