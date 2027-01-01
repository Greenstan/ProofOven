//! Legacy and broken primitive protocol witness injection.

use crate::diags::combine_verdict;
use crate::legacy_expr::{
    expr_contains_strong_aead_call, expr_has_critical_hash_call_bake,
    expr_references_broken_primitive_bake, expr_uses_prim_or_vars_bake, is_broken_hash_primitive,
    text_mentions_primitive,
};
use crate::legacy_flow::{find_protocol_body, ProtoFlowFacts};
use crate::legacy_reach::reachable_helpers_for_protocol;
use proofoven_cryptanalysis::{AccessModel, AnalysisReport, AttackGoal, AttackWitness};
use proofoven_ir::{
    scan_legacy_primitives, BurnCause, DiagnosticEnvelope, OvenVerdict, PrimitiveStatus, TypedIr,
};
use proofoven_syntax::SourceFile;
use std::collections::{BTreeMap, BTreeSet};

/// Property-dependent security-criticality check for broken hash primitives
/// (`MD5`, `SHA1`, `MD4`, `CRC32`).
fn is_broken_hash_security_critical(
    ast: &SourceFile,
    ir: &TypedIr,
    target_proto: &str,
    prim_name: &str,
) -> bool {
    let assumed_on_proto = ir.proto_items.iter().any(|p| {
        p.name == target_proto
            && (p.assuming.iter().any(|a| text_mentions_primitive(a, prim_name))
                || p.threat
                    .as_deref()
                    .is_some_and(|t| text_mentions_primitive(t, prim_name)))
    });
    if assumed_on_proto {
        return true;
    }

    let assumed_on_theorem = ir.theorem_items.iter().any(|t| {
        t.assuming.iter().any(|a| text_mentions_primitive(a, prim_name))
            || t.threat
                .as_deref()
                .is_some_and(|th| text_mentions_primitive(th, prim_name))
    });
    if assumed_on_theorem {
        return true;
    }

    let Some(proto_body) = find_protocol_body(&ast.items, target_proto) else {
        return true;
    };

    let mut facts = ProtoFlowFacts::default();
    facts.collect_proto(proto_body);
    let sent_vars = facts.sent_var_closure();

    let mut connected_aead = facts
        .sent_exprs
        .iter()
        .any(|e| expr_contains_strong_aead_call(&e.node, ir));
    if !connected_aead {
        for v in &sent_vars {
            if let Some(defs) = facts.var_defs.get(v)
                && defs.iter().any(|d| expr_contains_strong_aead_call(d, ir))
            {
                connected_aead = true;
                break;
            }
        }
    }
    if !connected_aead {
        return true;
    }

    let mut hash_vars: BTreeSet<String> = BTreeSet::new();
    let mut changed = true;
    while changed {
        changed = false;
        for (var, defs) in &facts.var_defs {
            if hash_vars.contains(var) {
                continue;
            }
            if defs.iter().any(|d| {
                expr_references_broken_primitive_bake(d, prim_name)
                    || expr_uses_prim_or_vars_bake(d, prim_name, &hash_vars)
            }) {
                hash_vars.insert(var.clone());
                changed = true;
            }
        }
    }

    for guard in &facts.guard_exprs {
        if expr_uses_prim_or_vars_bake(guard, prim_name, &hash_vars) {
            return true;
        }
    }
    for expr in &facts.all_exprs {
        if expr_has_critical_hash_call_bake(expr, prim_name, &hash_vars, ir) {
            return true;
        }
    }
    false
}

/// Audit broken/legacy primitives (`MD5`, `SHA1`, `DES`, `RC4`, `AES_ECB`,
/// `TextbookRSA`, `TripleDES`, `AES_CBC_NoMAC`, etc.) honestly (`reexecuted_verified: false`,
/// `AccessModel::StaticAudit`).
pub fn inject_legacy_primitive_protocol_witnesses(
    ast: &SourceFile,
    ir: &TypedIr,
    analysis: &mut AnalysisReport,
    strict: bool,
) {
    let findings = scan_legacy_primitives(ast);
    if findings.is_empty() {
        return;
    }
    let default_target = ir
        .proto_items
        .first()
        .map(|p| p.name.clone())
        .or_else(|| ir.schemes.first().map(|s| s.name.clone()))
        .unwrap_or_else(|| "<module>".to_string());
    let mut seen: BTreeSet<(&'static str, String)> = BTreeSet::new();
    let mut helper_protocols: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for p in &ir.proto_items {
        for helper in reachable_helpers_for_protocol(ast, &p.name) {
            helper_protocols
                .entry(helper)
                .or_default()
                .push(p.name.clone());
        }
    }

    for f in findings {
        if f.allowed_by_attr && !strict {
            continue;
        }
        let helper_target = f
            .in_function
            .as_deref()
            .and_then(|fn_name| {
                helper_protocols.get(fn_name).or_else(|| {
                    fn_name
                        .rsplit('.')
                        .next()
                        .and_then(|leaf| helper_protocols.get(leaf))
                })
            })
            .and_then(|protos| protos.first().cloned());
        let has_protocols = !ir.proto_items.is_empty();
        let applies = !has_protocols
            || f.in_protocol.is_some()
            || f.is_import
            || helper_target.is_some()
            || f.in_function.is_some();
        if !applies {
            continue;
        }
        let target = f
            .in_protocol
            .clone()
            .or(helper_target)
            .or_else(|| f.in_function.clone())
            .unwrap_or_else(|| default_target.clone());
        if !seen.insert((f.primitive.name, target.clone())) {
            continue;
        }

        if f.primitive.status == PrimitiveStatus::Broken
            && is_broken_hash_primitive(f.primitive)
            && !is_broken_hash_security_critical(ast, ir, &target, f.primitive.name)
            && !strict
        {
            let warn_msg = format!(
                "Protocol `{target}` references broken hash `{}` ({}) only in a non-critical context (wrapped by an authenticated cipher and not assumed/verified). Recommended replacement: {}. Pass `--strict` to escalate to `E_BROKEN_PRIMITIVE`.",
                f.primitive.name, f.context, f.primitive.replacement
            );
            let warn = DiagnosticEnvelope::warning("W_BROKEN_PRIMITIVE", f.span, warn_msg)
                .with_repair(format!(
                    "Replace `{}` with {}.",
                    f.primitive.name, f.primitive.replacement
                ));
            analysis.diagnostics.push(warn);
            continue;
        }

        let (verdict_impact, diag_code, attack_class, cause) = match f.primitive.status {
            PrimitiveStatus::Broken => (
                OvenVerdict::Burnt,
                "E_BROKEN_PRIMITIVE",
                "BrokenPrimitive",
                BurnCause::AttackWitness,
            ),
            PrimitiveStatus::Legacy => (
                OvenVerdict::BurntWeak,
                "E_LEGACY_PRIMITIVE_WEAK",
                "WeakLegacyPrimitive",
                BurnCause::WeakBitSecurity,
            ),
            PrimitiveStatus::Recommended => continue,
        };

        let attack_id = format!(
            "LEG-{}",
            f.primitive
                .name
                .to_ascii_uppercase()
                .replace(['.', '_'], "-")
        );
        let target_kind = if ir.proto_items.iter().any(|p| p.name == target) {
            "Protocol"
        } else {
            "Target"
        };
        let summary = format!(
            "{target_kind} `{target}` uses {} primitive `{}` ({}): {}. Recommended replacement: {}.",
            if verdict_impact == OvenVerdict::Burnt {
                "broken"
            } else {
                "weak legacy"
            },
            f.primitive.name,
            f.context,
            f.primitive.broken_assumption,
            f.primitive.replacement
        );
        let repairs = vec![
            format!(
                "Replace `{}` with {}.",
                f.primitive.name, f.primitive.replacement
            ),
            format!(
                "Known attacks on `{}`: {}",
                f.primitive.name, f.primitive.known_attacks
            ),
        ];
        let mut diag = DiagnosticEnvelope::error(diag_code, verdict_impact, f.span, summary.clone())
            .with_cause(cause);
        for tip in &repairs {
            diag = diag.with_repair(tip.clone());
        }
        let witness = AttackWitness {
            attack_id,
            attack_class: attack_class.to_string(),
            target_name: target,
            summary,
            reexecuted_verified: false,
            trace_steps: vec![
                format!("Static catalog audit detected `{}` via {}", f.primitive.name, f.context),
                format!("Broken assumption: {}", f.primitive.broken_assumption),
                format!(
                    "Classical: {} | Quantum: {}",
                    f.primitive.classical_bits, f.primitive.quantum_bits
                ),
            ],
            recovered_secret: None,
            observed_advantage: Some(1.0),
            claimed_bound: None,
            goal: Some(AttackGoal::PolicyViolation),
            access_model: Some(AccessModel::StaticAudit),
            queries: None,
            data_bytes: None,
            repair_recipe: repairs,
            diagnostic: diag.clone(),
        };
        analysis.witnesses.push(witness);
        analysis.diagnostics.push(diag);
        analysis.verdict = combine_verdict(analysis.verdict, verdict_impact);
    }
}
