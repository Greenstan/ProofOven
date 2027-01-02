use super::compact_decl::{compact_import_item, compact_top_decl, count_admits_in_proof};
use super::compact_expr::compact_expr;
use super::types::{BodyDiff, DeclEntry, ProtoMeta, SecurityDelta};
use proofoven_prover::{estimate_ir, ProverConfig, SecurityMetric};
use proofoven_syntax::ast::{Spanned, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

fn record_decl(
    decls: &mut BTreeSet<DeclEntry>,
    bodies: &mut BTreeMap<DeclEntry, String>,
    kind: &str,
    name: String,
    canonical: String,
) {
    let entry = DeclEntry {
        kind: kind.to_string(),
        name,
    };
    decls.insert(entry.clone());
    bodies
        .entry(entry)
        .and_modify(|existing| {
            existing.push_str("\n---\n");
            existing.push_str(&canonical);
        })
        .or_insert(canonical);
}

pub(super) fn collect_decls(
    items: &[Spanned<TopDecl>],
    decls: &mut BTreeSet<DeclEntry>,
    bodies: &mut BTreeMap<DeclEntry, String>,
    protos: &mut BTreeMap<String, ProtoMeta>,
    admits: &mut BTreeMap<String, usize>,
) {
    for item in items {
        let canonical = compact_top_decl(&item.node);
        match &item.node {
            TopDecl::Import(imps) => {
                for imp in imps {
                    let s = compact_import_item(imp);
                    record_decl(decls, bodies, "import", s.clone(), s);
                }
            }
            TopDecl::Fn { name, .. } => record_decl(decls, bodies, "fn", name.clone(), canonical),
            TopDecl::Protocol {
                name,
                threat,
                assuming,
                requires,
                oracles,
                ..
            } => {
                record_decl(decls, bodies, "protocol", name.clone(), canonical);
                let meta = ProtoMeta {
                    threat: threat.clone(),
                    assuming: assuming.iter().map(|e| compact_expr(&e.node)).collect(),
                    requires: requires.iter().map(|e| compact_expr(&e.node)).collect(),
                    oracles: oracles.iter().map(|(oname, _)| oname.clone()).collect(),
                };
                protos.insert(name.clone(), meta);
            }
            TopDecl::Functionality { name, .. } => {
                record_decl(decls, bodies, "functionality", name.clone(), canonical)
            }
            TopDecl::Theorem { name, proof, .. } => {
                record_decl(decls, bodies, "theorem", name.clone(), canonical);
                let n = count_admits_in_proof(proof);
                if n > 0 {
                    *admits.entry(name.clone()).or_insert(0) += n;
                }
            }
            TopDecl::Lemma { name, proof, .. } => {
                record_decl(decls, bodies, "lemma", name.clone(), canonical);
                let n = count_admits_in_proof(proof);
                if n > 0 {
                    *admits.entry(name.clone()).or_insert(0) += n;
                }
            }
            TopDecl::Game { name, .. } => {
                record_decl(decls, bodies, "game", name.clone(), canonical)
            }
            TopDecl::Const { name, .. } => {
                record_decl(decls, bodies, "const", name.clone(), canonical)
            }
            TopDecl::SBox { name, .. } => {
                record_decl(decls, bodies, "sbox", name.clone(), canonical)
            }
            TopDecl::TypeAlias { name, .. } => {
                record_decl(decls, bodies, "type", name.clone(), canonical)
            }
            TopDecl::Struct { name, .. } => {
                record_decl(decls, bodies, "struct", name.clone(), canonical)
            }
            TopDecl::Enum { name, .. } => {
                record_decl(decls, bodies, "enum", name.clone(), canonical)
            }
            TopDecl::SchemeAlias { name, .. } => {
                record_decl(decls, bodies, "scheme_alias", name.clone(), canonical)
            }
            TopDecl::Stub { name, .. } => {
                record_decl(decls, bodies, "stub", name.clone(), canonical)
            }
            TopDecl::Oracle { name, .. } => {
                record_decl(decls, bodies, "oracle", name.clone(), canonical)
            }
            TopDecl::Assumption { name, .. } => {
                record_decl(decls, bodies, "assumption", name.clone(), canonical)
            }
            TopDecl::Reduction { name, .. } => {
                record_decl(decls, bodies, "reduction", name.clone(), canonical)
            }
            TopDecl::ZkTx { name, .. } => {
                record_decl(decls, bodies, "zk_tx", name.clone(), canonical)
            }
            TopDecl::Simulator { name, .. } => {
                record_decl(decls, bodies, "simulator", name.clone(), canonical)
            }
            TopDecl::Scenario { name, .. } => {
                record_decl(decls, bodies, "scenario", name.clone(), canonical)
            }
            TopDecl::Detector { name, .. } => {
                record_decl(decls, bodies, "detector", name.clone(), canonical)
            }
            TopDecl::AttackModel { name, .. } => {
                record_decl(decls, bodies, "attack_model", name.clone(), canonical)
            }
            TopDecl::Refine { target, .. } => {
                record_decl(decls, bodies, "refine", target.clone(), canonical)
            }
            TopDecl::SecParam { name, .. } => {
                record_decl(decls, bodies, "secparam", name.clone(), canonical)
            }
            TopDecl::Sketch { name, .. } => {
                record_decl(decls, bodies, "sketch", name.clone(), canonical)
            }
            TopDecl::Module { name, body, .. } => {
                record_decl(decls, bodies, "module", name.clone(), canonical);
                collect_decls(body, decls, bodies, protos, admits);
            }
            TopDecl::Scheme { name, body, .. } => {
                record_decl(decls, bodies, "scheme", name.clone(), canonical);
                collect_decls(body, decls, bodies, protos, admits);
            }
            TopDecl::Algebra { name, body, .. } => {
                record_decl(decls, bodies, "algebra", name.clone(), canonical);
                collect_decls(body, decls, bodies, protos, admits);
            }
            TopDecl::Impl { path, body, .. } => {
                record_decl(decls, bodies, "impl", path.join("."), canonical);
                collect_decls(body, decls, bodies, protos, admits);
            }
            TopDecl::Level(_)
            | TopDecl::Test { .. }
            | TopDecl::Property { .. }
            | TopDecl::Bench { .. }
            | TopDecl::Stmt(_) => {}
        }
    }
}

pub(super) fn compute_body_diffs(
    retained: &[DeclEntry],
    bodies1: &BTreeMap<DeclEntry, String>,
    bodies2: &BTreeMap<DeclEntry, String>,
) -> Vec<BodyDiff> {
    let mut diffs = Vec::new();
    for entry in retained {
        let b1 = bodies1.get(entry).map(String::as_str).unwrap_or("");
        let b2 = bodies2.get(entry).map(String::as_str).unwrap_or("");
        if b1 != b2 {
            let summary = if entry.kind == "theorem" || entry.kind == "lemma" {
                let mut parts = Vec::new();
                if b1.contains("assuming=[") && b2.contains("assuming=[") {
                    let s1 = b1.split("assuming=[").nth(1).and_then(|s| s.split(']').next());
                    let s2 = b2.split("assuming=[").nth(1).and_then(|s| s.split(']').next());
                    if s1 != s2 {
                        parts.push("assumptions");
                    }
                }
                if b1.split("claim=").nth(1).and_then(|s| s.split(" bound=").next())
                    != b2.split("claim=").nth(1).and_then(|s| s.split(" bound=").next())
                {
                    parts.push("claim");
                }
                if b1.split("bound=").nth(1).and_then(|s| s.split(']').next())
                    != b2.split("bound=").nth(1).and_then(|s| s.split(']').next())
                {
                    parts.push("bound");
                }
                if b1.split("proof={").nth(1) != b2.split("proof={").nth(1) {
                    parts.push("proof");
                }
                if parts.is_empty() {
                    "body modified".to_string()
                } else {
                    format!("changed: {}", parts.join(", "))
                }
            } else {
                "body modified".to_string()
            };
            diffs.push(BodyDiff {
                kind: entry.kind.clone(),
                name: entry.name.clone(),
                summary,
            });
        }
    }
    diffs
}

fn finite_opt(v: f64) -> Option<f64> {
    if v.is_finite() { Some(v) } else { None }
}

pub(super) fn compute_security_deltas(
    ir1: &proofoven_ir::TypedIr,
    ir2: &proofoven_ir::TypedIr,
    metric: SecurityMetric,
    quantum: bool,
    metric_name: &str,
) -> Vec<SecurityDelta> {
    let cfg = ProverConfig {
        target_bits: 128.0,
        target_bits_explicit: false,
        metric,
        quantum,
        strict_l3: false,
        cli_strict: false,
    };
    let est1: BTreeMap<String, _> = estimate_ir(ir1, &cfg)
        .into_iter()
        .map(|e| (e.target_name.clone(), e))
        .collect();
    let est2: BTreeMap<String, _> = estimate_ir(ir2, &cfg)
        .into_iter()
        .map(|e| (e.target_name.clone(), e))
        .collect();

    let mut targets = BTreeSet::new();
    targets.extend(est1.keys().cloned());
    targets.extend(est2.keys().cloned());

    let mut deltas = Vec::new();
    for target in targets {
        let e1 = est1.get(&target);
        let e2 = est2.get(&target);
        let b1 = e1.and_then(|e| finite_opt(e.overall_provable_bits));
        let b2 = e2.and_then(|e| finite_opt(e.overall_provable_bits));
        let v1_bottleneck = e1.map(|e| e.bottleneck.clone());
        let v2_bottleneck = e2.map(|e| e.bottleneck.clone());
        let delta = match (b1, b2) {
            (Some(x), Some(y)) => Some(y - x),
            _ => None,
        };
        let bits_changed = match (e1, e2, b1, b2) {
            (Some(_), Some(_), None, Some(_)) | (Some(_), Some(_), Some(_), None) => true,
            (Some(_), None, _, _) | (None, Some(_), _, _) => true,
            (_, _, Some(x), Some(y)) => (y - x).abs() > 1e-6,
            _ => false,
        };
        let bottleneck_changed = v1_bottleneck != v2_bottleneck;
        let changed = bits_changed || bottleneck_changed;
        let regressed = match (e1, e2, b1, b2) {
            // Dropped from information-theoretic infinite security to finite security
            (Some(_), Some(_), None, Some(_)) => true,
            // Finite security decreased
            (_, _, Some(x), Some(y)) if y < x - 1e-6 => true,
            // Target removed entirely
            (Some(_), None, _, _) => true,
            _ => false,
        };
        deltas.push(SecurityDelta {
            metric: metric_name.to_string(),
            target,
            v1_bits: b1,
            v2_bits: b2,
            delta_bits: delta,
            v1_bottleneck,
            v2_bottleneck,
            changed,
            regressed,
        });
    }
    deltas
}
