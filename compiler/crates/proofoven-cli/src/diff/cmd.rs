use super::analysis::{collect_decls, compute_security_deltas};
use super::types::{BigOShift, DeclEntry, ProtoDiff};
use crate::common::{level_name, parse_and_lower_file, short_digest};
use crate::render::{make_table, render_card, RenderConfig};
use comfy_table::{Cell, Color};
use proofoven_ir::analyze_bigo;
use proofoven_prover::SecurityMetric;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub fn cmd_diff(v1_path: &Path, v2_path: &Path, cfg: &RenderConfig) -> i32 {
    let loaded1 = match parse_and_lower_file(v1_path, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };
    let loaded2 = match parse_and_lower_file(v2_path, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };

    let mut decls1 = BTreeSet::new();
    let mut protos1 = BTreeMap::new();
    collect_decls(&loaded1.ast.items, &mut decls1, &mut protos1);

    let mut decls2 = BTreeSet::new();
    let mut protos2 = BTreeMap::new();
    collect_decls(&loaded2.ast.items, &mut decls2, &mut protos2);

    let added: Vec<DeclEntry> = decls2.difference(&decls1).cloned().collect();
    let removed: Vec<DeclEntry> = decls1.difference(&decls2).cloned().collect();
    let retained: Vec<DeclEntry> = decls1.intersection(&decls2).cloned().collect();

    let level_v1 = level_name(loaded1.ir.level);
    let level_v2 = level_name(loaded2.ir.level);
    let level_changed = loaded1.ir.level != loaded2.ir.level;

    // Protocol semantic diffs
    let mut proto_names = BTreeSet::new();
    proto_names.extend(protos1.keys().cloned());
    proto_names.extend(protos2.keys().cloned());
    let mut protocol_diffs = Vec::new();
    for name in proto_names {
        match (protos1.get(&name), protos2.get(&name)) {
            (Some(p1), Some(p2)) => {
                let assuming_added: Vec<String> =
                    p2.assuming.difference(&p1.assuming).cloned().collect();
                let assuming_removed: Vec<String> =
                    p1.assuming.difference(&p2.assuming).cloned().collect();
                let requires_added: Vec<String> =
                    p2.requires.difference(&p1.requires).cloned().collect();
                let requires_removed: Vec<String> =
                    p1.requires.difference(&p2.requires).cloned().collect();
                let oracles_added: Vec<String> =
                    p2.oracles.difference(&p1.oracles).cloned().collect();
                let oracles_removed: Vec<String> =
                    p1.oracles.difference(&p2.oracles).cloned().collect();
                let threat_changed = p1.threat != p2.threat;
                if threat_changed
                    || !assuming_added.is_empty()
                    || !assuming_removed.is_empty()
                    || !requires_added.is_empty()
                    || !requires_removed.is_empty()
                    || !oracles_added.is_empty()
                    || !oracles_removed.is_empty()
                {
                    protocol_diffs.push(ProtoDiff {
                        name,
                        status: "changed".to_string(),
                        threat_v1: p1.threat.clone(),
                        threat_v2: p2.threat.clone(),
                        assuming_added,
                        assuming_removed,
                        requires_added,
                        requires_removed,
                        oracles_added,
                        oracles_removed,
                    });
                }
            }
            (None, Some(p2)) => {
                protocol_diffs.push(ProtoDiff {
                    name,
                    status: "added".to_string(),
                    threat_v1: None,
                    threat_v2: p2.threat.clone(),
                    assuming_added: p2.assuming.iter().cloned().collect(),
                    assuming_removed: Vec::new(),
                    requires_added: p2.requires.iter().cloned().collect(),
                    requires_removed: Vec::new(),
                    oracles_added: p2.oracles.iter().cloned().collect(),
                    oracles_removed: Vec::new(),
                });
            }
            (Some(p1), None) => {
                protocol_diffs.push(ProtoDiff {
                    name,
                    status: "removed".to_string(),
                    threat_v1: p1.threat.clone(),
                    threat_v2: None,
                    assuming_added: Vec::new(),
                    assuming_removed: p1.assuming.iter().cloned().collect(),
                    requires_added: Vec::new(),
                    requires_removed: p1.requires.iter().cloned().collect(),
                    oracles_added: Vec::new(),
                    oracles_removed: p1.oracles.iter().cloned().collect(),
                });
            }
            (None, None) => {}
        }
    }

    // Big-O shifts
    let bigo1: BTreeMap<String, _> = analyze_bigo(&loaded1.ir)
        .into_iter()
        .map(|b| (b.target.clone(), b))
        .collect();
    let bigo2: BTreeMap<String, _> = analyze_bigo(&loaded2.ir)
        .into_iter()
        .map(|b| (b.target.clone(), b))
        .collect();
    let mut bigo_targets = BTreeSet::new();
    bigo_targets.extend(bigo1.keys().cloned());
    bigo_targets.extend(bigo2.keys().cloned());

    let mut bigo_shifts = Vec::new();
    for target in bigo_targets {
        match (bigo1.get(&target), bigo2.get(&target)) {
            (Some(b1), Some(b2)) => {
                for (field, x, y) in [
                    ("time", &b1.time, &b2.time),
                    ("rounds", &b1.rounds, &b2.rounds),
                    ("queries", &b1.queries, &b2.queries),
                    ("space", &b1.space, &b2.space),
                ] {
                    if x != y {
                        bigo_shifts.push(BigOShift {
                            target: target.clone(),
                            field: field.to_string(),
                            v1: x.clone(),
                            v2: y.clone(),
                        });
                    }
                }
            }
            (None, Some(b2)) => {
                bigo_shifts.push(BigOShift {
                    target: target.clone(),
                    field: "time".to_string(),
                    v1: "(none)".to_string(),
                    v2: b2.time.clone(),
                });
            }
            (Some(b1), None) => {
                bigo_shifts.push(BigOShift {
                    target: target.clone(),
                    field: "time".to_string(),
                    v1: b1.time.clone(),
                    v2: "(removed)".to_string(),
                });
            }
            (None, None) => {}
        }
    }

    // Concrete bit-security deltas (br-fixed & mw-workfactor)
    let mut security_deltas =
        compute_security_deltas(&loaded1.ir, &loaded2.ir, SecurityMetric::BrFixed, "br-fixed");
    security_deltas.extend(compute_security_deltas(
        &loaded1.ir,
        &loaded2.ir,
        SecurityMetric::MwWorkfactor,
        "mw-workfactor",
    ));

    let has_changes = level_changed
        || !added.is_empty()
        || !removed.is_empty()
        || !protocol_diffs.is_empty()
        || !bigo_shifts.is_empty()
        || security_deltas
            .iter()
            .any(|d| d.delta_bits.is_some_and(|x| x.abs() > 1e-6));

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "v1": loaded1.path,
            "v2": loaded2.path,
            "v1_digest": loaded1.ir.blake3_digest,
            "v2_digest": loaded2.ir.blake3_digest,
            "has_changes": has_changes,
            "level": {
                "v1": level_v1,
                "v2": level_v2,
                "changed": level_changed,
            },
            "declarations": {
                "added": added,
                "removed": removed,
                "retained": retained,
            },
            "protocol_diffs": protocol_diffs,
            "bigo_shifts": bigo_shifts,
            "security_deltas": security_deltas,
        }));
        return 0;
    }

    let mut sections = vec![vec![
        format!(
            "{}  {}  (level: {}, digest: {})",
            cfg.dim("Baseline"),
            cfg.bold(&loaded1.path),
            level_v1,
            cfg.cyan(short_digest(&loaded1.ir.blake3_digest))
        ),
        format!(
            "{}   {}  (level: {}, digest: {})",
            cfg.dim("Updated"),
            cfg.bold(&loaded2.path),
            level_v2,
            cfg.cyan(short_digest(&loaded2.ir.blake3_digest))
        ),
        format!(
            "{}     {}",
            cfg.dim("Level"),
            if level_changed {
                cfg.amber(&format!("{level_v1} -> {level_v2}"))
            } else {
                format!("{level_v1} (unchanged)")
            }
        ),
    ]];

    // Declarations section
    let mut decl_sec = vec![cfg.bold(&format!(
        "Declarations (+{} added, -{} removed, {} retained)",
        added.len(),
        removed.len(),
        retained.len()
    ))];
    for d in &added {
        decl_sec.push(format!("  {} {} {}", cfg.emerald("+"), d.kind, cfg.bold(&d.name)));
    }
    for d in &removed {
        decl_sec.push(format!("  {} {} {}", cfg.crimson("-"), d.kind, cfg.bold(&d.name)));
    }
    if added.is_empty() && removed.is_empty() {
        decl_sec.push("  (no top-level declarations added or removed)".to_string());
    }
    sections.push(decl_sec);

    // Protocol semantic diffs
    if !protocol_diffs.is_empty() {
        let mut psec = vec![cfg.bold("Protocol Semantic Changes")];
        for pd in &protocol_diffs {
            psec.push(format!("  [{}] protocol `{}`", pd.status, cfg.cyan(&pd.name)));
            if pd.threat_v1 != pd.threat_v2 {
                psec.push(format!(
                    "    threat   : {} -> {}",
                    pd.threat_v1.as_deref().unwrap_or("(none)"),
                    pd.threat_v2.as_deref().unwrap_or("(none)")
                ));
            }
            if !pd.assuming_added.is_empty() || !pd.assuming_removed.is_empty() {
                psec.push(format!(
                    "    assuming : +[{}] -[{}]",
                    pd.assuming_added.join(", "),
                    pd.assuming_removed.join(", ")
                ));
            }
            if !pd.requires_added.is_empty() || !pd.requires_removed.is_empty() {
                psec.push(format!(
                    "    requires : +[{}] -[{}]",
                    pd.requires_added.join(", "),
                    pd.requires_removed.join(", ")
                ));
            }
            if !pd.oracles_added.is_empty() || !pd.oracles_removed.is_empty() {
                psec.push(format!(
                    "    oracles  : +[{}] -[{}]",
                    pd.oracles_added.join(", "),
                    pd.oracles_removed.join(", ")
                ));
            }
        }
        sections.push(psec);
    }

    // Big-O shifts
    if !bigo_shifts.is_empty() {
        let mut bsec = vec![cfg.bold("Big-O Complexity Shifts")];
        let mut tbl = make_table(&["Target", "Metric", "v1", "v2"], cfg);
        for s in &bigo_shifts {
            tbl.add_row(vec![
                Cell::new(&s.target),
                Cell::new(&s.field),
                Cell::new(&s.v1),
                Cell::new(&s.v2),
            ]);
        }
        bsec.extend(tbl.to_string().lines().map(|l| l.to_string()));
        sections.push(bsec);
    }

    // Security deltas
    if !security_deltas.is_empty() {
        let mut ssec = vec![cfg.bold("Concrete Bit-Security Deltas (br-fixed & mw-workfactor)")];
        let mut tbl = make_table(&["Metric", "Target", "v1 Bits", "v2 Bits", "Delta"], cfg);
        for d in &security_deltas {
            let v1_s = d
                .v1_bits
                .map(|v| format!("{v:.1} b"))
                .unwrap_or_else(|| "∞ / n/a".to_string());
            let v2_s = d
                .v2_bits
                .map(|v| format!("{v:.1} b"))
                .unwrap_or_else(|| "∞ / n/a".to_string());
            let delta_s = d
                .delta_bits
                .map(|v| format!("{v:+.1} b"))
                .unwrap_or_else(|| "n/a".to_string());
            let delta_cell = if cfg.use_color {
                match d.delta_bits {
                    Some(v) if v > 1e-6 => Cell::new(delta_s).fg(Color::Rgb {
                        r: 52,
                        g: 211,
                        b: 153,
                    }),
                    Some(v) if v < -1e-6 => Cell::new(delta_s).fg(Color::Rgb {
                        r: 239,
                        g: 68,
                        b: 68,
                    }),
                    _ => Cell::new(delta_s),
                }
            } else {
                Cell::new(delta_s)
            };
            tbl.add_row(vec![
                Cell::new(&d.metric),
                Cell::new(&d.target),
                Cell::new(v1_s),
                Cell::new(v2_s),
                delta_cell,
            ]);
        }
        ssec.extend(tbl.to_string().lines().map(|l| l.to_string()));
        sections.push(ssec);
    }

    let badge = if has_changes {
        cfg.amber("DIFF DETECTED")
    } else {
        cfg.emerald("IDENTICAL")
    };
    print!(
        "{}",
        render_card(
            "ProofOven Semantic Diff",
            &badge,
            &sections,
            cfg,
            Some(if has_changes {
                (245, 180, 65)
            } else {
                (52, 211, 153)
            })
        )
    );
    0
}
