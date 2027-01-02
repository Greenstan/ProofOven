//! Legacy and broken primitive protocol witness injection.

use crate::diags::combine_verdict;
use crate::legacy_expr::{
    expr_contains_strong_aead_call, expr_exposes_broken_hash_bake,
    expr_has_critical_hash_call_bake, expr_uses_prim_or_vars_bake, is_broken_hash_primitive,
    text_mentions_primitive,
};
use crate::legacy_flow::{find_protocol_body, resolve_canonical_protocol_name, ProtoFlowFacts};
use crate::legacy_reach::{collect_fn_bodies, reachable_helpers_for_protocol};
use proofoven_cryptanalysis::{AccessModel, AnalysisReport, AttackGoal, AttackWitness};
use proofoven_ir::{
    scan_legacy_primitives, BurnCause, DiagnosticEnvelope, OvenVerdict, PrimitiveStatus, TypedIr,
};
use proofoven_syntax::SourceFile;
use std::collections::{BTreeMap, BTreeSet};

/// Compute `(hash_returning_helpers, critical_sink_helpers)` for `prim_name`
/// so shared helper functions propagate broken-hash taint and internal guards
/// accurately per calling protocol.
fn broken_hash_helpers(
    ast: &SourceFile,
    ir: &TypedIr,
    prim_name: &str,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut fn_bodies = BTreeMap::new();
    collect_fn_bodies(&ast.items, &mut fn_bodies);
    if fn_bodies.is_empty() {
        return (BTreeSet::new(), BTreeSet::new());
    }
    let mut fn_facts: BTreeMap<String, ProtoFlowFacts> = BTreeMap::new();
    for (fn_name, body) in &fn_bodies {
        let mut facts = ProtoFlowFacts::default();
        for s in *body {
            facts.collect_stmt(&s.node);
        }
        fn_facts.insert(fn_name.clone(), facts);
    }

    let mut prim_fns: BTreeSet<String> = BTreeSet::new();
    let mut critical_fns: BTreeSet<String> = BTreeSet::new();
    let mut changed = true;
    while changed {
        changed = false;
        for (fn_name, facts) in &fn_facts {
            let mut hash_vars: BTreeSet<String> = BTreeSet::new();
            let mut vars_changed = true;
            while vars_changed {
                vars_changed = false;
                for (var, defs) in &facts.var_defs {
                    if hash_vars.contains(var) {
                        continue;
                    }
                    if defs.iter().any(|d| {
                        expr_exposes_broken_hash_bake(d, prim_name, &hash_vars, &prim_fns, ir)
                    }) {
                        hash_vars.insert(var.clone());
                        vars_changed = true;
                    }
                }
            }
            if !prim_fns.contains(fn_name)
                && facts.sent_exprs.iter().any(|e| {
                    expr_exposes_broken_hash_bake(&e.node, prim_name, &hash_vars, &prim_fns, ir)
                })
            {
                prim_fns.insert(fn_name.clone());
                changed = true;
            }
            if !critical_fns.contains(fn_name)
                && (facts.guard_exprs.iter().any(|g| {
                    expr_uses_prim_or_vars_bake(g, prim_name, &hash_vars, &prim_fns)
                }) || facts.all_exprs.iter().any(|e| {
                    expr_has_critical_hash_call_bake(e, prim_name, &hash_vars, &prim_fns, ir)
                }))
            {
                critical_fns.insert(fn_name.clone());
                changed = true;
            }
        }
    }
    (prim_fns, critical_fns)
}

/// Property-dependent security-criticality check for broken hash primitives
/// (`MD5`, `SHA1`, `MD4`, `CRC32`).
fn is_broken_hash_security_critical(
    ast: &SourceFile,
    ir: &TypedIr,
    target_proto: &str,
    prim_name: &str,
    prim_fns: &BTreeSet<String>,
    critical_fns: &BTreeSet<String>,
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

    if !critical_fns.is_empty()
        && reachable_helpers_for_protocol(ast, target_proto)
            .iter()
            .any(|h| critical_fns.contains(h))
    {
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
                expr_exposes_broken_hash_bake(d, prim_name, &hash_vars, prim_fns, ir)
            }) {
                hash_vars.insert(var.clone());
                changed = true;
            }
        }
    }

    for guard in &facts.guard_exprs {
        if expr_uses_prim_or_vars_bake(guard, prim_name, &hash_vars, prim_fns) {
            return true;
        }
    }
    for expr in &facts.all_exprs {
        if expr_has_critical_hash_call_bake(expr, prim_name, &hash_vars, prim_fns, ir) {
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
    let mut helper_protocols: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for p in &ir.proto_items {
        for helper in reachable_helpers_for_protocol(ast, &p.name) {
            helper_protocols
                .entry(helper)
                .or_default()
                .insert(p.name.clone());
        }
    }
    let mut helper_cache: BTreeMap<&'static str, (BTreeSet<String>, BTreeSet<String>)> =
        BTreeMap::new();

    for f in findings {
        if f.allowed_by_attr && !strict {
            continue;
        }
        let helper_targets: Vec<String> = f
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
            .map(|protos| protos.iter().cloned().collect())
            .unwrap_or_default();
        let has_protocols = !ir.proto_items.is_empty();
        let applies = !has_protocols
            || f.in_protocol.is_some()
            || f.is_import
            || !helper_targets.is_empty()
            || f.in_function.is_some();
        if !applies {
            continue;
        }
        let targets: Vec<String> = if let Some(proto_name) = f.in_protocol.as_deref() {
            vec![resolve_canonical_protocol_name(ast, ir, proto_name, f.span)]
        } else if !helper_targets.is_empty() {
            helper_targets
        } else if let Some(fn_name) = f.in_function.clone() {
            vec![fn_name]
        } else {
            vec![default_target.clone()]
        };

        for target in targets {
            if !seen.insert((f.primitive.name, target.clone())) {
                continue;
            }

            if f.primitive.status == PrimitiveStatus::Broken
                && is_broken_hash_primitive(f.primitive)
                && !strict
            {
                let (prim_fns, critical_fns) = helper_cache
                    .entry(f.primitive.name)
                    .or_insert_with(|| broken_hash_helpers(ast, ir, f.primitive.name));
                if !is_broken_hash_security_critical(
                    ast,
                    ir,
                    &target,
                    f.primitive.name,
                    prim_fns,
                    critical_fns,
                ) {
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
            let mut diag =
                DiagnosticEnvelope::error(diag_code, verdict_impact, f.span, summary.clone())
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
                    format!(
                        "Static catalog audit detected `{}` via {}",
                        f.primitive.name, f.context
                    ),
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
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diags::lower_and_check_with_level;
    use proofoven_cryptanalysis::EpistemicHorizonReceipt;
    use proofoven_syntax::parse;

    fn empty_report() -> AnalysisReport {
        AnalysisReport {
            verdict: OvenVerdict::Baked,
            witnesses: Vec::new(),
            diagnostics: Vec::new(),
            horizon: EpistemicHorizonReceipt {
                verdict_label: "OK".to_string(),
                searched_attacks: Vec::new(),
                horizon_bounds: String::new(),
                unmodeled_classes: Vec::new(),
            },
        }
    }

    #[test]
    fn shared_helper_evaluates_all_calling_protocols_regardless_of_order() {
        let mod_a = r#"
module A:
  protocol P():
    parties: [Alice, Bob]
    round 1:
      Alice:
        nonce <-$ Bits(96)
        aad = wrap_h(nonce)
        (ct, tag) = AES_GCM.encrypt(k_session, nonce, aad, payload)
      Alice -> Bob: (nonce, ct, tag)
"#;
        let mod_b = r#"
module B:
  protocol P():
    parties: [Alice, Bob]
    round 1:
      Alice:
        h = wrap_h(msg)
        verify h == expected
        (ct, tag) = AES_GCM.encrypt(k_session, nonce, "", payload)
      Alice -> Bob: (nonce, ct, tag)
"#;
        let shared = r#"
level L2
import std.crypto.AES_GCM
import std.legacy.MD5

fn wrap_h(x: Bytes) -> Bytes:
  return MD5(x)
"#;
        for (label, src) in [
            ("A_then_B", format!("{shared}\n{mod_a}\n{mod_b}")),
            ("B_then_A", format!("{shared}\n{mod_b}\n{mod_a}")),
        ] {
            let ast = parse(&src).expect("parse");
            let compiled = lower_and_check_with_level(ast.clone(), None);
            let mut report = empty_report();
            inject_legacy_primitive_protocol_witnesses(&ast, &compiled.ir, &mut report, false);

            let has_warn_a = report
                .diagnostics
                .iter()
                .any(|d| d.code == "W_BROKEN_PRIMITIVE" && d.message.contains("A.P"));
            let has_err_b = report
                .diagnostics
                .iter()
                .any(|d| d.code == "E_BROKEN_PRIMITIVE" && d.message.contains("B.P"));
            let has_err_a = report
                .diagnostics
                .iter()
                .any(|d| d.code == "E_BROKEN_PRIMITIVE" && d.message.contains("A.P"));
            assert!(
                has_warn_a,
                "[{label}] expected W_BROKEN_PRIMITIVE on A.P, got {:?}",
                report.diagnostics
            );
            assert!(
                has_err_b,
                "[{label}] expected E_BROKEN_PRIMITIVE on B.P, got {:?}",
                report.diagnostics
            );
            assert!(
                !has_err_a,
                "[{label}] unexpected E_BROKEN_PRIMITIVE on A.P, got {:?}",
                report.diagnostics
            );
            assert_eq!(report.verdict, OvenVerdict::Burnt, "[{label}]");
        }
    }

    #[test]
    fn e05b_noncritical_md5_aad_emits_only_warning() {
        let src = include_str!(
            "../../../../benchmarks/v2/correctness_suite/cases/perturbations/e05b_md5_noncritical_aad.oven"
        );
        let ast = parse(src).expect("parse e05b");
        let compiled = lower_and_check_with_level(ast.clone(), None);
        let mut report = empty_report();
        inject_legacy_primitive_protocol_witnesses(&ast, &compiled.ir, &mut report, false);

        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == "W_BROKEN_PRIMITIVE"),
            "expected W_BROKEN_PRIMITIVE, got {:?}",
            report.diagnostics
        );
        assert!(
            !report
                .diagnostics
                .iter()
                .any(|d| d.code == "E_BROKEN_PRIMITIVE"),
            "unexpected E_BROKEN_PRIMITIVE, got {:?}",
            report.diagnostics
        );
    }
}
