use super::compact_expr::compact_expr;
use super::types::{DeclEntry, ProtoMeta, SecurityDelta};
use proofoven_prover::{estimate_ir, ProverConfig, SecurityMetric};
use proofoven_syntax::ast::{Spanned, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn collect_decls(
    items: &[Spanned<TopDecl>],
    decls: &mut BTreeSet<DeclEntry>,
    protos: &mut BTreeMap<String, ProtoMeta>,
) {
    for item in items {
        match &item.node {
            TopDecl::Fn { name, .. } => {
                decls.insert(DeclEntry {
                    kind: "fn".to_string(),
                    name: name.clone(),
                });
            }
            TopDecl::Protocol {
                name,
                threat,
                assuming,
                requires,
                oracles,
                ..
            } => {
                decls.insert(DeclEntry {
                    kind: "protocol".to_string(),
                    name: name.clone(),
                });
                let meta = ProtoMeta {
                    threat: threat.clone(),
                    assuming: assuming.iter().map(|e| compact_expr(&e.node)).collect(),
                    requires: requires.iter().map(|e| compact_expr(&e.node)).collect(),
                    oracles: oracles.iter().map(|(oname, _)| oname.clone()).collect(),
                };
                protos.insert(name.clone(), meta);
            }
            TopDecl::Functionality { name, .. } => {
                decls.insert(DeclEntry {
                    kind: "functionality".to_string(),
                    name: name.clone(),
                });
            }
            TopDecl::Theorem { name, .. } => {
                decls.insert(DeclEntry {
                    kind: "theorem".to_string(),
                    name: name.clone(),
                });
            }
            TopDecl::Lemma { name, .. } => {
                decls.insert(DeclEntry {
                    kind: "lemma".to_string(),
                    name: name.clone(),
                });
            }
            TopDecl::Game { name, .. } => {
                decls.insert(DeclEntry {
                    kind: "game".to_string(),
                    name: name.clone(),
                });
            }
            TopDecl::Const { name, .. } => {
                decls.insert(DeclEntry {
                    kind: "const".to_string(),
                    name: name.clone(),
                });
            }
            TopDecl::SBox { name, .. } => {
                decls.insert(DeclEntry {
                    kind: "sbox".to_string(),
                    name: name.clone(),
                });
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Impl { body, .. } => {
                collect_decls(body, decls, protos);
            }
            _ => {}
        }
    }
}

fn finite_opt(v: f64) -> Option<f64> {
    if v.is_finite() { Some(v) } else { None }
}

pub(super) fn compute_security_deltas(
    ir1: &proofoven_ir::TypedIr,
    ir2: &proofoven_ir::TypedIr,
    metric: SecurityMetric,
    metric_name: &str,
) -> Vec<SecurityDelta> {
    let cfg = ProverConfig {
        target_bits: 128.0,
        target_bits_explicit: false,
        metric,
        quantum: false,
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
        let delta = match (b1, b2) {
            (Some(x), Some(y)) => Some(y - x),
            _ => None,
        };
        deltas.push(SecurityDelta {
            metric: metric_name.to_string(),
            target,
            v1_bits: b1,
            v2_bits: b2,
            delta_bits: delta,
            v1_bottleneck: e1.map(|e| e.bottleneck.clone()),
            v2_bottleneck: e2.map(|e| e.bottleneck.clone()),
        });
    }
    deltas
}
