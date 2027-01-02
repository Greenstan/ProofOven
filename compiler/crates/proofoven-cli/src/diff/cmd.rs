use super::analysis::{collect_decls, compute_body_diffs, compute_security_deltas};
use super::types::{BigOShift, DeclEntry, ProtoDiff};
use crate::common::{dedup_diagnostics, level_name, parse_and_lower_file, short_digest};
use crate::render::{make_table, render_card, RenderConfig};
use crate::sarif::build_sarif;
use comfy_table::{Cell, Color};
use proofoven_ir::{
    analyze_bigo, check_adequacy, scan_legacy_primitives, DiagnosticEnvelope, OvenVerdict,
    PrimitiveStatus, Severity,
};
use proofoven_prover::{prove_ir, ProverConfig, SecurityMetric};
use proofoven_syntax::Span;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

fn verdict_severity_rank(v: OvenVerdict) -> u8 {
    match v {
        OvenVerdict::Baked => 0,
        OvenVerdict::Proofed => 1,
        OvenVerdict::NoClaims => 2,
        OvenVerdict::ParBaked => 3,
        OvenVerdict::BurntWeak => 4,
        OvenVerdict::Underbaked => 5,
        OvenVerdict::Burnt => 6,
        OvenVerdict::Raw => 7,
    }
}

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
    let mut bodies1 = BTreeMap::new();
    let mut protos1 = BTreeMap::new();
    let mut admits1 = BTreeMap::new();
    collect_decls(
        &loaded1.ast.items,
        &mut decls1,
        &mut bodies1,
        &mut protos1,
        &mut admits1,
    );

    let mut decls2 = BTreeSet::new();
    let mut bodies2 = BTreeMap::new();
    let mut protos2 = BTreeMap::new();
    let mut admits2 = BTreeMap::new();
    collect_decls(
        &loaded2.ast.items,
        &mut decls2,
        &mut bodies2,
        &mut protos2,
        &mut admits2,
    );

    let added: Vec<DeclEntry> = decls2.difference(&decls1).cloned().collect();
    let removed: Vec<DeclEntry> = decls1.difference(&decls2).cloned().collect();
    let retained: Vec<DeclEntry> = decls1.intersection(&decls2).cloned().collect();
    let modified_decls = compute_body_diffs(&retained, &bodies1, &bodies2);

    let level_v1 = level_name(loaded1.ir.level);
    let level_v2 = level_name(loaded2.ir.level);
    let level_changed = loaded1.ir.level != loaded2.ir.level;

    // Newly introduced `admit` hops in proofs
    let mut admits_added = Vec::new();
    for (thm, cnt2) in &admits2 {
        let cnt1 = admits1.get(thm).copied().unwrap_or(0);
        if *cnt2 > cnt1 {
            admits_added.push(format!("{thm}: {cnt1} -> {cnt2} admit(s)"));
        }
    }

    // Newly introduced broken legacy primitives / imports (e.g. std.legacy.MD5)
    let legacy1: BTreeSet<String> = scan_legacy_primitives(&loaded1.ast)
        .into_iter()
        .filter(|f| matches!(f.primitive.status, PrimitiveStatus::Broken))
        .map(|f| f.primitive.name.to_string())
        .collect();
    let legacy2: BTreeSet<String> = scan_legacy_primitives(&loaded2.ast)
        .into_iter()
        .filter(|f| matches!(f.primitive.status, PrimitiveStatus::Broken))
        .map(|f| f.primitive.name.to_string())
        .collect();
    let legacy_added: Vec<String> = legacy2.difference(&legacy1).cloned().collect();

    // Diagnostics & prover verdicts
    let diags1 = dedup_diagnostics(
        loaded1
            .diagnostics
            .iter()
            .cloned()
            .chain(check_adequacy(&loaded1.ir))
            .collect(),
    );
    let diags2 = dedup_diagnostics(
        loaded2
            .diagnostics
            .iter()
            .cloned()
            .chain(check_adequacy(&loaded2.ir))
            .collect(),
    );
    let diag_key = |d: &DiagnosticEnvelope| {
        let sev = match d.severity {
            Severity::Error => 2u8,
            Severity::Warning => 1u8,
            Severity::Note => 0u8,
        };
        (d.code.clone(), sev, d.message.clone())
    };
    let diag_keys1: BTreeSet<_> = diags1.iter().map(diag_key).collect();
    let diag_keys2: BTreeSet<_> = diags2.iter().map(diag_key).collect();
    let diagnostics_added: Vec<DiagnosticEnvelope> = diags2
        .iter()
        .filter(|d| !diag_keys1.contains(&diag_key(d)))
        .cloned()
        .collect();
    let diagnostics_removed: Vec<DiagnosticEnvelope> = diags1
        .iter()
        .filter(|d| !diag_keys2.contains(&diag_key(d)))
        .cloned()
        .collect();

    let prover_cfg = ProverConfig {
        strict_l3: loaded1.ir.level == proofoven_syntax::Level::L3
            || loaded2.ir.level == proofoven_syntax::Level::L3,
        ..ProverConfig::default()
    };
    let verdict1 = prove_ir(&loaded1.ir, &prover_cfg).verdict;
    let verdict2 = prove_ir(&loaded2.ir, &prover_cfg).verdict;
    let verdict_changed = verdict1 != verdict2;
    let verdict_regressed = verdict_severity_rank(verdict2) > verdict_severity_rank(verdict1);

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

    // Concrete bit-security deltas (classical & quantum across br-fixed & mw-workfactor)
    let mut security_deltas = compute_security_deltas(
        &loaded1.ir,
        &loaded2.ir,
        SecurityMetric::BrFixed,
        false,
        "br-fixed",
    );
    security_deltas.extend(compute_security_deltas(
        &loaded1.ir,
        &loaded2.ir,
        SecurityMetric::MwWorkfactor,
        false,
        "mw-workfactor",
    ));
    security_deltas.extend(compute_security_deltas(
        &loaded1.ir,
        &loaded2.ir,
        SecurityMetric::BrFixed,
        true,
        "br-fixed (quantum)",
    ));
    security_deltas.extend(compute_security_deltas(
        &loaded1.ir,
        &loaded2.ir,
        SecurityMetric::MwWorkfactor,
        true,
        "mw-workfactor (quantum)",
    ));

    let security_changed = security_deltas.iter().any(|d| d.changed);
    let security_regression = security_deltas.iter().any(|d| d.regressed)
        || !admits_added.is_empty()
        || !legacy_added.is_empty()
        || verdict_regressed
        || diagnostics_added
            .iter()
            .any(|d| d.severity == Severity::Error);
    let digest_changed = loaded1.ir.blake3_digest != loaded2.ir.blake3_digest;

    let has_changes = level_changed
        || !added.is_empty()
        || !removed.is_empty()
        || !modified_decls.is_empty()
        || !protocol_diffs.is_empty()
        || !bigo_shifts.is_empty()
        || !admits_added.is_empty()
        || !legacy_added.is_empty()
        || !diagnostics_added.is_empty()
        || !diagnostics_removed.is_empty()
        || verdict_changed
        || security_changed
        || digest_changed;

    if cfg.is_sarif() {
        let mut sarif_diags: Vec<DiagnosticEnvelope> = diagnostics_added.clone();
        for adm in &admits_added {
            sarif_diags.push(DiagnosticEnvelope::error(
                "E_DIFF_ADMIT_ADDED",
                OvenVerdict::ParBaked,
                Span::default(),
                format!("proof regression: {adm}"),
            ));
        }
        for leg in &legacy_added {
            sarif_diags.push(DiagnosticEnvelope::error(
                "E_DIFF_LEGACY_PRIMITIVE",
                OvenVerdict::Burnt,
                Span::default(),
                format!("broken legacy primitive introduced in updated spec: {leg}"),
            ));
        }
        for d in &security_deltas {
            if d.regressed {
                sarif_diags.push(DiagnosticEnvelope::error(
                    "E_DIFF_SECURITY_REGRESSION",
                    OvenVerdict::BurntWeak,
                    Span::default(),
                    format!(
                        "{} `{}` regressed from {} to {}",
                        d.metric,
                        d.target,
                        d.v1_bits
                            .map(|v| format!("{v:.1} b"))
                            .unwrap_or_else(|| "∞ / n/a".to_string()),
                        d.v2_bits
                            .map(|v| format!("{v:.1} b"))
                            .unwrap_or_else(|| "∞ / n/a".to_string()),
                    ),
                ));
            }
        }
        if verdict_regressed {
            sarif_diags.push(DiagnosticEnvelope::error(
                "E_DIFF_VERDICT_REGRESSION",
                verdict2,
                Span::default(),
                format!("verdict regressed: {} -> {}", verdict1.label(), verdict2.label()),
            ));
        }
        cfg.print_json(&build_sarif("diff", &loaded2.path, &loaded2.source, &sarif_diags));
        return 0;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "v1": loaded1.path,
            "v2": loaded2.path,
            "v1_digest": loaded1.ir.blake3_digest,
            "v2_digest": loaded2.ir.blake3_digest,
            "has_changes": has_changes,
            "security_regression": security_regression,
            "verdicts": {
                "v1": verdict1,
                "v2": verdict2,
                "changed": verdict_changed,
                "regressed": verdict_regressed,
            },
            "level": {
                "v1": level_v1,
                "v2": level_v2,
                "changed": level_changed,
            },
            "declarations": {
                "added": added,
                "removed": removed,
                "retained": retained,
                "modified": modified_decls,
            },
            "admits_added": admits_added,
            "legacy_primitives_added": legacy_added,
            "diagnostics_added": diagnostics_added,
            "diagnostics_removed": diagnostics_removed,
            "protocol_diffs": protocol_diffs,
            "bigo_shifts": bigo_shifts,
            "security_deltas": security_deltas,
        }));
        return 0;
    }

    let mut sections = vec![vec![
        format!(
            "{}  {}  (level: {}, verdict: {}, digest: {})",
            cfg.dim("Baseline"),
            cfg.bold(&loaded1.path),
            level_v1,
            verdict1.label(),
            cfg.cyan(short_digest(&loaded1.ir.blake3_digest))
        ),
        format!(
            "{}   {}  (level: {}, verdict: {}, digest: {})",
            cfg.dim("Updated"),
            cfg.bold(&loaded2.path),
            level_v2,
            verdict2.label(),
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
        "Declarations (+{} added, -{} removed, ~{} modified, {} retained)",
        added.len(),
        removed.len(),
        modified_decls.len(),
        retained.len()
    ))];
    for d in &added {
        decl_sec.push(format!("  {} {} {}", cfg.emerald("+"), d.kind, cfg.bold(&d.name)));
    }
    for d in &removed {
        decl_sec.push(format!("  {} {} {}", cfg.crimson("-"), d.kind, cfg.bold(&d.name)));
    }
    for m in &modified_decls {
        decl_sec.push(format!(
            "  {} {} {} ({})",
            cfg.amber("~"),
            m.kind,
            cfg.bold(&m.name),
            m.summary
        ));
    }
    if added.is_empty() && removed.is_empty() && modified_decls.is_empty() {
        decl_sec.push("  (no top-level declarations added, removed, or modified)".to_string());
    }
    sections.push(decl_sec);

    if !admits_added.is_empty() || !legacy_added.is_empty() || !diagnostics_added.is_empty() {
        let mut rsec = vec![cfg.crimson("Security / Diagnostic Changes")];
        for adm in &admits_added {
            rsec.push(format!("  {} admit added: {adm}", cfg.crimson("!")));
        }
        for leg in &legacy_added {
            rsec.push(format!(
                "  {} broken legacy primitive added: {leg}",
                cfg.crimson("!")
            ));
        }
        for d in &diagnostics_added {
            rsec.push(format!("  + [{}] {}", d.code, d.message));
        }
        sections.push(rsec);
    }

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
        let mut ssec = vec![cfg.bold("Concrete Bit-Security Deltas (classical & quantum)")];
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
                .unwrap_or_else(|| {
                    if d.regressed {
                        "REGRESSED".to_string()
                    } else if d.changed {
                        "CHANGED".to_string()
                    } else {
                        "n/a".to_string()
                    }
                });
            let delta_cell = if cfg.use_color {
                if d.regressed {
                    Cell::new(delta_s).fg(Color::Rgb {
                        r: 239,
                        g: 68,
                        b: 68,
                    })
                } else if matches!(d.delta_bits, Some(v) if v > 1e-6) {
                    Cell::new(delta_s).fg(Color::Rgb {
                        r: 52,
                        g: 211,
                        b: 153,
                    })
                } else {
                    Cell::new(delta_s)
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

    let badge = if security_regression {
        cfg.crimson("SECURITY REGRESSION")
    } else if has_changes {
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
            Some(if security_regression {
                (239, 68, 68)
            } else if has_changes {
                (245, 180, 65)
            } else {
                (52, 211, 153)
            })
        )
    );
    0
}
