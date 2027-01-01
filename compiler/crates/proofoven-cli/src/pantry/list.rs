use super::catalog::{SUPPORTED_PACKS, TIER1_ENGINES};
use super::lock::{load_existing_lockfile, parse_dep_value, probe_pack};
use crate::common::short_digest;
use crate::kitchen::LoadedKitchen;
use crate::render::{make_table, render_card, RenderConfig};
use comfy_table::{Cell, Color};
use serde::Serialize;
use std::collections::BTreeMap;

#[derive(Debug, Serialize)]
struct ListedDep {
    name: String,
    req: String,
    version: String,
    source: String,
    path: Option<String>,
    blake3: String,
    locked: bool,
}

#[derive(Debug, Serialize)]
struct ListedPack {
    name: String,
    version: String,
    tier: String,
    installed: bool,
    status: String,
    binaries: Vec<String>,
    detected: BTreeMap<String, String>,
    blake3: String,
}

pub(super) fn cmd_list(loaded_kitchen: Option<&LoadedKitchen>, cfg: &RenderConfig) -> i32 {
    let lock = loaded_kitchen
        .and_then(|k| load_existing_lockfile(&k.dir).ok().flatten());

    let mut deps: Vec<ListedDep> = Vec::new();
    if let Some(k) = loaded_kitchen {
        for (name, val) in &k.manifest.dependencies {
            let parsed = parse_dep_value(val);
            if let Some(locked) = lock.as_ref().and_then(|l| l.packages.get(name)) {
                deps.push(ListedDep {
                    name: name.clone(),
                    req: parsed.req,
                    version: locked.version.clone(),
                    source: locked.source.clone(),
                    path: locked.path.clone(),
                    blake3: locked.blake3.clone(),
                    locked: true,
                });
            } else {
                deps.push(ListedDep {
                    name: name.clone(),
                    req: parsed.req.clone(),
                    version: parsed.req,
                    source: if parsed.path.is_some() {
                        "path".to_string()
                    } else {
                        "unlocked".to_string()
                    },
                    path: parsed.path,
                    blake3: "unlocked".to_string(),
                    locked: false,
                });
            }
        }
    }

    let mut packs: Vec<ListedPack> = Vec::new();
    for spec in SUPPORTED_PACKS {
        let installed = loaded_kitchen.is_some_and(|k| {
            k.manifest.pantry.packs.contains_key(spec.name)
                || k.manifest
                    .solvers
                    .tier2_packs
                    .iter()
                    .any(|p| p == spec.name)
        });
        let probed = lock
            .as_ref()
            .and_then(|l| l.packs.get(spec.name))
            .cloned()
            .unwrap_or_else(|| probe_pack(spec));
        packs.push(ListedPack {
            name: spec.name.to_string(),
            version: probed.version,
            tier: probed.tier,
            installed,
            status: probed.status,
            binaries: probed.binaries,
            detected: probed.detected,
            blake3: probed.blake3,
        });
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "manifest": loaded_kitchen.map(|k| k.path.display().to_string()),
            "dependencies": deps,
            "tier1_engines": TIER1_ENGINES,
            "tier2_packs": packs,
        }));
        return 0;
    }

    let mut sections: Vec<Vec<String>> = Vec::new();
    let header_sec = vec![format!(
        "Manifest   {}",
        loaded_kitchen
            .map(|k| k.path.display().to_string())
            .unwrap_or_else(|| "(no ProofOven.kitchen in CWD)".to_string())
    )];
    sections.push(header_sec);

    // Dependencies table
    if deps.is_empty() {
        sections.push(vec![
            cfg.gold("Installed `.oven` Dependencies (0)"),
            "  (none — install with `oven pantry i <pkg> [--path <dir>]`)".to_string(),
        ]);
    } else {
        let mut dep_table = make_table(&["Package", "Version", "Source", "BLAKE3"], cfg);
        for d in &deps {
            let src = match &d.path {
                Some(p) => format!("path:{p}"),
                None => d.source.clone(),
            };
            dep_table.add_row(vec![
                Cell::new(&d.name),
                Cell::new(&d.version),
                Cell::new(src),
                Cell::new(short_digest(&d.blake3)),
            ]);
        }
        let mut lines = vec![cfg.gold(&format!(
            "Installed `.oven` Dependencies ({})",
            deps.len()
        ))];
        lines.extend(dep_table.to_string().lines().map(str::to_string));
        sections.push(lines);
    }

    // Tier 1 bundled engines table
    let mut t1_table = make_table(&["Tier 1 Engine", "Version", "Status", "License"], cfg);
    for e in TIER1_ENGINES {
        let st = if cfg.use_color {
            Cell::new("✓ bundled").fg(Color::Rgb {
                r: 52,
                g: 211,
                b: 153,
            })
        } else {
            Cell::new("✓ bundled")
        };
        t1_table.add_row(vec![
            Cell::new(e.name),
            Cell::new(e.version),
            st,
            Cell::new(e.license),
        ]);
    }
    let mut t1_lines = vec![cfg.gold(&format!(
        "Bundled Tier 1 Engines ({})",
        TIER1_ENGINES.len()
    ))];
    t1_lines.extend(t1_table.to_string().lines().map(str::to_string));
    sections.push(t1_lines);

    // Tier 2 packs table
    let mut t2_table = make_table(
        &["Tier 2 Pack", "Installed", "Binary Status", "BLAKE3"],
        cfg,
    );
    for p in &packs {
        let inst = if p.installed { "yes" } else { "no" };
        let status_cell = if cfg.use_color && p.status == "available" {
            Cell::new(&p.status).fg(Color::Rgb {
                r: 52,
                g: 211,
                b: 153,
            })
        } else if cfg.use_color {
            Cell::new(&p.status).fg(Color::Rgb {
                r: 245,
                g: 194,
                b: 66,
            })
        } else {
            Cell::new(&p.status)
        };
        t2_table.add_row(vec![
            Cell::new(&p.name),
            Cell::new(inst),
            status_cell,
            Cell::new(short_digest(&p.blake3)),
        ]);
    }
    let mut t2_lines = vec![cfg.gold(&format!("Tier 2 `@pack/*` Packs ({})", packs.len()))];
    t2_lines.extend(t2_table.to_string().lines().map(str::to_string));
    sections.push(t2_lines);

    print!(
        "{}",
        render_card(
            "ProofOven Pantry",
            &cfg.emerald("PANTRY"),
            &sections,
            cfg,
            Some((125, 211, 252))
        )
    );
    0
}
