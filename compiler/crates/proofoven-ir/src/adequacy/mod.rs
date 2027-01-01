mod gate1;
mod gate2;
mod gate3;
mod gate4;
mod gate5_6;
mod gate7;
mod gate7_parties;
mod gate7_state;
mod realizes;

use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{Expr, Span, TopDecl};

use crate::diag::DiagnosticEnvelope;
use crate::lower::{callee_base_name, collect_all_top_decls};
use crate::types::{ProtoItem, TypedIr};

use gate1::gate1_stateful_collapse;
use gate2::{canonical_proto_body_digest, gate2_protocol_identity};
use gate3::gate3_primitives_and_oracles;
use gate4::{collect_assumption_atoms, gate4_isolation_and_assumptions};
use gate5_6::{gate5_vacuous_protocols, gate6_mobile_corruption};
use gate7::gate7_party_declarations;
use realizes::check_realizes_targets;

/// Run Model Adequacy Gates 1–5 on `TypedIr`.
pub fn check_adequacy(ir: &TypedIr) -> Vec<DiagnosticEnvelope> {
    let mut diags = Vec::new();
    let all_decls = collect_all_top_decls(&ir.ast.items);

    let proto_map: BTreeMap<&str, &ProtoItem> = ir
        .proto_items
        .iter()
        .map(|p| (p.name.as_str(), p))
        .collect();

    // Collect protocol body digests for Gate 2.
    let mut proto_digests: BTreeMap<String, Vec<(Span, String, Option<String>)>> = BTreeMap::new();
    for decl in &all_decls {
        if let TopDecl::Protocol { name, realizes, body, .. } = &decl.node {
            let digest = canonical_proto_body_digest(body);
            let real_name = realizes.as_ref().and_then(|e| expr_head_name(&e.node).map(str::to_string));
            proto_digests
                .entry(name.clone())
                .or_default()
                .push((decl.span, digest, real_name));
        }
    }

    // Collect lemma/theorem/reduction assumption lists so `using <name>` marks assumptions consumed.
    let mut lemma_assumps: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for decl in &all_decls {
        match &decl.node {
            TopDecl::Lemma { name, headers, .. } | TopDecl::Theorem { name, headers, .. } => {
                let mut list = Vec::new();
                for a in &headers.assuming {
                    collect_assumption_atoms(&a.node, &mut list);
                }
                lemma_assumps.insert(name.clone(), list);
            }
            TopDecl::Reduction { name, assumption, .. } => {
                let mut list = Vec::new();
                if let Some(a) = assumption {
                    collect_assumption_atoms(&a.node, &mut list);
                }
                lemma_assumps.insert(name.clone(), list);
            }
            _ => {}
        }
    }

    // Collect imported symbol names (so external references aren't falsely flagged in Gate 2).
    let mut imported_names: BTreeSet<String> = BTreeSet::new();
    for decl in &all_decls {
        if let TopDecl::Import(items) = &decl.node {
            for it in items {
                if let Some(alias) = &it.alias {
                    imported_names.insert(alias.clone());
                } else if !it.group.is_empty() {
                    for g in &it.group {
                        imported_names.insert(g.clone());
                    }
                } else if let Some(last) = it.path.last() {
                    imported_names.insert(last.clone());
                }
            }
        }
    }

    // Gate 1: Stateful collapse check
    gate1_stateful_collapse(&all_decls, &proto_map, &mut diags);

    // Gate 2: Protocol identity mismatch check
    gate2_protocol_identity(&all_decls, &proto_digests, &imported_names, &mut diags);

    // Gate 3: Weak primitive, quantum/classical RO mismatch, domain-separation collision
    gate3_primitives_and_oracles(&all_decls, &proto_map, &mut diags);

    // Gate 4: Simulator isolation & assumption cone hygiene
    gate4_isolation_and_assumptions(&all_decls, &proto_map, &lemma_assumps, &mut diags);

    // Gate 5: Vacuous protocol check
    gate5_vacuous_protocols(&all_decls, &mut diags);

    // Gate 6: Mobile corruption & proactive on_heal refresh adequacy
    gate6_mobile_corruption(ir, &mut diags);

    // Gate 7: Explicit party declarations, inheritance & t-of-n threshold validation
    gate7_party_declarations(ir, &all_decls, &mut diags);

    // PRO-05: Protocol & theorem `realizes` targets must refer to a declared `functionality`
    check_realizes_targets(&all_decls, &imported_names, &mut diags);

    diags
}

pub(super) fn expr_head_name(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Ident(s) => Some(s.as_str()),
        Expr::Call { callee, .. } => callee_base_name(&callee.node),
        Expr::Field { field, .. } => Some(field.as_str()),
        _ => None,
    }
}
