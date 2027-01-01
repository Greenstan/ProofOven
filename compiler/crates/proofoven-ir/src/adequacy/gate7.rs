use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{Level, ProtoStmt, Span, Spanned, TopDecl};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{
    collect_used_parties, lower_cohort_decls, lower_protocol_irs, parse_corruption_threshold,
};
use crate::threat::ThreatThreshold;
use crate::types::TypedIr;

use super::expr_head_name;
use super::gate7_parties::{collect_checked_party_uses, validate_threat_clause};
use super::gate7_state::{
    collect_proto_declared_state, collect_proto_leak_fields, protocol_has_persistent_locals,
    reactive_state_slots,
};

pub(super) fn gate7_party_declarations(
    ir: &TypedIr,
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // 0. Structured threat model validation on every Theorem and Lemma (PRO-01, PRF-09, F6).
    //    (Protocol threats are validated below alongside threshold/capacity checks.)
    for decl in decls {
        match &decl.node {
            TopDecl::Theorem { name, headers, .. } => {
                if let Some(threat_str) = &headers.threat {
                    validate_threat_clause("theorem", name, threat_str, decl.span, diags);
                }
            }
            TopDecl::Lemma { name, headers, .. } => {
                if let Some(threat_str) = &headers.threat {
                    validate_threat_clause("lemma", name, threat_str, decl.span, diags);
                }
            }
            _ => {}
        }
    }

    // 1. Collect declared parties from every Functionality, reject empty `parties:`
    //    unless the functionality declares a dynamic `cohort`, and validate all party
    //    labels referenced in functionality handlers / `deliver` / arrows (PRO-04).
    let mut func_parties: BTreeMap<&str, (&[String], Span)> = BTreeMap::new();
    let mut func_models: BTreeMap<&str, (Vec<String>, Vec<String>, Span, &[Spanned<ProtoStmt>])> = BTreeMap::new();
    for decl in decls {
        if let TopDecl::Functionality {
            name,
            parties,
            state,
            leakage,
            body,
            cohorts,
            ..
        } = &decl.node
        {
            func_models.insert(
                name.as_str(),
                (
                    state.iter().map(|(n, _)| n.clone()).collect(),
                    leakage.iter().map(|(n, _)| n.clone()).collect(),
                    decl.span,
                    body.as_slice(),
                ),
            );
            let func_cohorts = lower_cohort_decls(cohorts);
            if parties.is_empty() && func_cohorts.is_empty() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_ADEQ_MISSING_PARTIES",
                        OvenVerdict::Underbaked,
                        decl.span,
                        format!(
                            "functionality '{name}' does not declare a `parties:` list"
                        ),
                    )
                    .with_cause(BurnCause::AdequacyCollapse)
                    .with_repair(format!(
                        "Add `parties: A, B` inside functionality '{name}' to declare its participants explicitly."
                    )),
                );
            }
            if !parties.is_empty() {
                let mut func_allowed: BTreeSet<String> = BTreeSet::new();
                let mut func_allowed_ordered: Vec<String> = Vec::new();
                for p in parties {
                    if func_allowed.insert(p.clone()) {
                        func_allowed_ordered.push(p.clone());
                    }
                }
                for c in &func_cohorts {
                    if func_allowed.insert(c.name.clone()) {
                        func_allowed_ordered.push(c.name.clone());
                    }
                }
                let valid_list = func_allowed_ordered.join(", ");
                for (used_party, use_span) in collect_checked_party_uses(body, &func_allowed) {
                    if !func_allowed.contains(&used_party) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_ADEQ_UNKNOWN_PARTY",
                                OvenVerdict::Underbaked,
                                use_span,
                                format!(
                                    "functionality '{name}' references undeclared party '{used_party}' (valid parties declared by functionality '{name}': [{valid_list}])"
                                ),
                            )
                            .with_cause(BurnCause::AdequacyCollapse)
                            .with_repair(format!(
                                "Replace '{used_party}' with one of the declared parties ({valid_list}), or add '{used_party}' to `parties:`."
                            )),
                        );
                    }
                }
            }
            func_parties.insert(name.as_str(), (parties.as_slice(), decl.span));
        }
    }

    let proto_irs = lower_protocol_irs(&ir.ast);

    // 2. Validate every Protocol against declared / inherited parties, structured threat
    //    grammar, Mobile(threshold: k) bounds, and `t-of-n` threat counts.
    let mut proto_ir_idx = 0usize;
    for decl in decls {
        let TopDecl::Protocol {
            name,
            parties,
            realizes,
            threat,
            body,
            ..
        } = &decl.node
        else {
            continue;
        };

        let proto_ir = proto_irs.get(proto_ir_idx);
        proto_ir_idx += 1;

        let cohorts = proto_ir.map(|p| p.cohorts.as_slice()).unwrap_or(&[]);
        let has_cohorts = !cohorts.is_empty();
        let cohort_names: BTreeSet<String> = cohorts.iter().map(|c| c.name.clone()).collect();

        let realizes_name = realizes.as_ref().and_then(|e| expr_head_name(&e.node));
        let func_entry = realizes_name.and_then(|f| func_parties.get(f).copied());

        // 2a. Explicit vs. inherited party set resolution.
        let mut allowed: BTreeSet<String> = BTreeSet::new();
        let mut allowed_ordered: Vec<String> = Vec::new();
        let mut allowed_source = String::new();

        if !parties.is_empty() {
            if let Some((fp, fspan)) = func_entry {
                if !fp.is_empty() {
                    let proto_set: BTreeSet<&str> = parties.iter().map(String::as_str).collect();
                    let func_set: BTreeSet<&str> = fp.iter().map(String::as_str).collect();
                    if proto_set != func_set {
                        let fname = realizes_name.unwrap_or("?");
                        let mut d = DiagnosticEnvelope::error(
                            "E_ADEQ_PARTY_MISMATCH",
                            OvenVerdict::Underbaked,
                            decl.span,
                            format!(
                                "protocol '{name}' declares parties [{}] which differ from realized functionality '{fname}' parties [{}]",
                                parties.join(", "),
                                fp.join(", ")
                            ),
                        )
                        .with_cause(BurnCause::AdequacyCollapse)
                        .with_repair(format!(
                            "Align `parties: {}` with functionality '{fname}', or omit `parties:` on '{name}' to inherit them automatically.",
                            fp.join(", ")
                        ));
                        d.secondary_spans
                            .push((fspan, format!("functionality '{fname}' declares parties here")));
                        diags.push(d);
                    }
                }
            }
            for p in parties {
                if allowed.insert(p.clone()) {
                    allowed_ordered.push(p.clone());
                }
            }
            for c in &cohort_names {
                if allowed.insert(c.clone()) {
                    allowed_ordered.push(c.clone());
                }
            }
            allowed_source = format!("declared by protocol '{name}'");
        } else if let Some((fp, _)) = func_entry {
            if !fp.is_empty() {
                for p in fp {
                    if allowed.insert(p.clone()) {
                        allowed_ordered.push(p.clone());
                    }
                }
                for c in &cohort_names {
                    if allowed.insert(c.clone()) {
                        allowed_ordered.push(c.clone());
                    }
                }
                let fname = realizes_name.unwrap_or("?");
                allowed_source = format!("inherited from functionality '{fname}'");
            }
        } else if realizes.is_none() && !has_cohorts && matches!(ir.level, Level::L2 | Level::L3) {
            let inferred: Vec<String> = collect_used_parties(body)
                .into_iter()
                .map(|(p, _)| p)
                .collect();
            let suggestion = if inferred.is_empty() {
                format!("Add `parties: A, B` to protocol '{name}' (or `realizes <Functionality>` to inherit parties).")
            } else {
                format!(
                    "Add `parties: {}` to protocol '{name}' (or `realizes <Functionality>` to inherit parties).",
                    inferred.join(", ")
                )
            };
            diags.push(
                DiagnosticEnvelope::warning(
                    "W_ADEQ_MISSING_PARTIES",
                    decl.span,
                    format!(
                        "standalone {} protocol '{name}' omits an explicit `parties:` declaration",
                        match ir.level {
                            Level::L2 => "L2",
                            Level::L3 => "L3",
                            _ => "",
                        }
                    ),
                )
                .with_repair(suggestion),
            );
        }

        // PRO-23: Compare the functionality's reactive state/leakage model
        // against the realizing protocol. Only genuinely reactive functionality
        // state is checked: a slot written in one handler activation and read
        // (influencing deliver/leak/output/guard) in a different handler
        // activation. Write-only or single-activation bookkeeping is never
        // flagged (ideal-world state does not require matching protocol state).
        if let Some(fname) = realizes_name {
            if let Some((f_state, f_leak, _span, body_fn)) = func_models.get(fname) {
                let reactive_slots = reactive_state_slots(f_state, body_fn);
                let mut proto_declared_state = Vec::new();
                collect_proto_declared_state(body, &mut proto_declared_state);
                let protocol_stateful = !proto_declared_state.is_empty()
                    || protocol_has_persistent_locals(body);
                if !reactive_slots.is_empty() && !protocol_stateful {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ADEQ_STATE_MISMATCH",
                            OvenVerdict::Underbaked,
                            decl.span,
                            format!(
                                "protocol '{name}' realizes reactive functionality '{fname}' whose state slot(s) [{}] are written and later read across handler activations, but the protocol declares no persistent state",
                                reactive_slots.join(", ")
                            ),
                        )
                        .with_cause(BurnCause::AdequacyCollapse)
                        .with_repair(format!(
                            "Add a persistent `state:` declaration to protocol '{name}' (or protocol/session-level bindings that survive activations) for the reactive slots [{}].",
                            reactive_slots.join(", ")
                        )),
                    );
                }
                // Check any protocol-level leak fields (where present) against
                // the functionality's declared leakage policy.
                let p_leaks = collect_proto_leak_fields(body);
                if !p_leaks.is_empty() && !f_leak.is_empty() {
                    for lf in p_leaks {
                        if !f_leak.iter().any(|f| f == &lf) {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_ADEQ_STATE_MISMATCH",
                                    OvenVerdict::Underbaked,
                                    decl.span,
                                    format!(
                                        "protocol '{name}' leaks field '{lf}' not declared in realized functionality '{fname}' leakage policy [{}]",
                                        f_leak.join(", ")
                                    ),
                                )
                                .with_cause(BurnCause::AdequacyCollapse)
                                .with_repair(format!(
                                    "Add `{lf}` to functionality '{fname}' `leakage:` or remove the protocol leak."
                                )),
                            );
                        }
                    }
                }
            }
        }

        // 2b. Validate every party label used in protocol body (including `on corrupt` / `on heal`)
        //     against `allowed`.
        if !allowed.is_empty() {
            let used = collect_checked_party_uses(body, &allowed);
            let valid_list = allowed_ordered.join(", ");
            for (used_party, use_span) in used {
                if !allowed.contains(&used_party) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ADEQ_UNKNOWN_PARTY",
                            OvenVerdict::Underbaked,
                            use_span,
                            format!(
                                "protocol '{name}' references undeclared party '{used_party}' (valid parties {allowed_source}: [{valid_list}])"
                            ),
                        )
                        .with_cause(BurnCause::AdequacyCollapse)
                        .with_repair(format!(
                            "Replace '{used_party}' with one of the valid parties ({valid_list}), or add '{used_party}' to `parties:`."
                        )),
                    );
                }
            }
        }

        // Compute total static + concrete cohort capacity for threshold bounds checks.
        let capacity: Option<usize> = if !allowed.is_empty() || !cohorts.is_empty() {
            let static_count = allowed
                .iter()
                .filter(|p| !cohort_names.contains(*p))
                .count();
            let mut cap = Some(static_count);
            for c in cohorts {
                match (cap, c.size_const) {
                    (Some(acc), Some(sz)) => {
                        cap = acc.checked_add(sz as usize);
                    }
                    _ => {
                        cap = None;
                    }
                }
            }
            cap
        } else {
            None
        };

        // 2c. Validate structured threat grammar, `Mobile(threshold: k)`, and concrete `t-of-n`.
        if let Some(threat_str) = threat {
            let parsed = validate_threat_clause("protocol", name, threat_str, decl.span, diags);

            // Mobile(threshold: k) bounds check (PRO-01)
            if let Some(ref p) = parsed {
                if let Some(k) = p.mobile_threshold {
                    if k == 0 {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_ADEQ_THREAT_PARTY_COUNT",
                                OvenVerdict::Underbaked,
                                decl.span,
                                format!(
                                    "protocol '{name}' declares Mobile corruption threshold 0 in threat '{threat_str}' (requires threshold >= 1)"
                                ),
                            )
                            .with_cause(BurnCause::AdequacyCollapse)
                            .with_repair(format!(
                                "Set `Mobile(threshold: k)` in protocol '{name}' with k >= 1."
                            )),
                        );
                    } else if let Some(cap) = capacity {
                        if cap > 0 && k > cap {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_ADEQ_THREAT_PARTY_COUNT",
                                    OvenVerdict::Underbaked,
                                    decl.span,
                                    format!(
                                        "protocol '{name}' declares Mobile corruption threshold {k} in threat '{threat_str}' which exceeds its total party/cohort capacity {cap}"
                                    ),
                                )
                                .with_cause(BurnCause::AdequacyCollapse)
                                .with_repair(format!(
                                    "Lower the Mobile threshold to at most {cap} (e.g. `Mobile(threshold: {})`) or increase declared party/cohort capacity.",
                                    cap
                                )),
                            );
                        }
                    }
                }
            }

            let concrete_t_of_n = parsed
                .as_ref()
                .and_then(|p| match &p.threshold {
                    Some(ThreatThreshold::Concrete { corrupt, total }) => Some((*corrupt, *total)),
                    _ => None,
                })
                .or_else(|| parse_corruption_threshold(threat_str));

            if let Some((t, n)) = concrete_t_of_n {
                if n == 0 || t > n {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ADEQ_THREAT_PARTY_COUNT",
                            OvenVerdict::Underbaked,
                            decl.span,
                            format!(
                                "protocol '{name}' has invalid corruption threshold `{t}-of-{n}` in threat '{threat_str}' (requires n >= 1 and t <= n)"
                            ),
                        )
                        .with_cause(BurnCause::AdequacyCollapse)
                        .with_repair(format!(
                            "Fix the corruption threshold in protocol '{name}' so that 0 <= t <= n and n >= 1."
                        )),
                    );
                } else if !allowed.is_empty() {
                    if let Some(cap) = capacity {
                        if n > cap {
                            let valid_list = allowed_ordered.join(", ");
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_ADEQ_THREAT_PARTY_COUNT",
                                    OvenVerdict::Underbaked,
                                    decl.span,
                                    format!(
                                        "protocol '{name}' declares threat `{t}-of-{n}` which exceeds its {cap} declared/inherited parties [{valid_list}]"
                                    ),
                                )
                                .with_cause(BurnCause::AdequacyCollapse)
                                .with_repair(format!(
                                    "Update the threat threshold to `{}-of-{cap}` or declare all {n} parties in `parties:`.",
                                    t.min(cap)
                                )),
                            );
                        }
                    }
                }
            }
        }
    }
}
