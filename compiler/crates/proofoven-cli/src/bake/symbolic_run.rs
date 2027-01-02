use proofoven_cryptanalysis::symbolic_msr::{MsrBudget, analyze_ir_symbolic};
use proofoven_engines::{
    CombinedVerificationResult,
    EngineAvailability,
    EngineRegistry,
    EngineSelection,
    EngineVerdictKind,
    SymbolicFragment,
    VerifyOptions,
    lower_named_protocol,
    verify_symbolic_protocol,
};
use proofoven_ir::TypedIr;
use std::time::Duration;
use super::symbolic::{
    SymbolicEnginePassOutput,
    collect_protocol_entries_with_network,
    extract_single_protocol_ast,
    protocol_covered_by_theorem,
};

pub(super) fn run_symbolic_engines_for_file(
    ast: &proofoven_syntax::SourceFile,
    ir: &TypedIr,
    selection: EngineSelection,
    explicit: bool,
    shadow: bool,
    engine_label: &str,
    claim_gated_auto: bool,
) -> Option<SymbolicEnginePassOutput> {
    let mut proto_entries = Vec::new();
    let mut path_prefix = Vec::new();
    collect_protocol_entries_with_network(&ast.items, &mut path_prefix, &mut proto_entries);

    // Kimi:RT-6-12: When the user explicitly requests Tamarin/ProVerif/Both,
    // probe availability upfront even when `proto_entries` is empty so missing
    // binaries fail closed with exit 3 (`E_ENGINE_UNAVAILABLE`) instead of
    // silently returning native `BRK-23` or `NoClaims` `ok:true`.
    if explicit
        && matches!(
            selection,
            EngineSelection::Tamarin | EngineSelection::ProVerif | EngineSelection::Both
        )
    {
        let reg = EngineRegistry::new();
        let required_ids: &[&str] = match selection {
            EngineSelection::Tamarin => &["tamarin"],
            EngineSelection::ProVerif => &["proverif"],
            EngineSelection::Both => &["tamarin", "proverif"],
            _ => &[],
        };
        let mut missing_notes = Vec::new();
        for id in required_ids {
            match reg.probe_tool(id) {
                EngineAvailability::Available { .. } | EngineAvailability::BuiltIn => {}
                EngineAvailability::Unavailable {
                    binary,
                    install_hint,
                } => {
                    missing_notes.push(format!(
                        "UNKNOWN(ENGINE-UNAVAILABLE({binary})): required engine `{id}` is unavailable: {install_hint}"
                    ));
                }
                EngineAvailability::VersionMismatch {
                    path,
                    detected_version,
                    required_version,
                    install_hint,
                } => {
                    missing_notes.push(format!(
                        "UNKNOWN(ENGINE-UNAVAILABLE({id})): found incompatible version `{detected_version}` at {} (required {required_version}): {install_hint}",
                        path.display()
                    ));
                }
            }
        }
        if !missing_notes.is_empty() {
            let first_entry = proto_entries.first();
            let target_name = first_entry
                .map(|e| e.name.clone())
                .unwrap_or_else(|| "<file>".to_string());
            let target_qname = first_entry
                .map(|e| e.qualified_name.clone())
                .unwrap_or_else(|| "<file>".to_string());
            let target_has_hdr = first_entry.is_some_and(|e| {
                e.has_security_header
                    || ir.proto_items.iter().any(|p| {
                        p.name == e.qualified_name
                            && (p.threat.is_some()
                                || p.realizes.is_some()
                                || !p.assuming.is_empty()
                                || !p.requires.is_empty())
                    })
            });
            return Some(SymbolicEnginePassOutput {
                engine_requested: engine_label.to_string(),
                shadow_enabled: shadow,
                results: vec![CombinedVerificationResult {
                    protocol_name: target_name,
                    verdict: EngineVerdictKind::EngineUnavailable,
                    fragment: SymbolicFragment::Unsupported(
                        "requested symbolic engine unavailable".to_string(),
                    ),
                    model_digest: String::new(),
                    tamarin_report: None,
                    proverif_report: None,
                    replay_verifications: Vec::new(),
                    notes: missing_notes,
                    bug_bundle_dir: None,
                    experimental_badge: false,
                }],
                result_qualified_names: vec![target_qname],
                result_has_security_header: vec![target_has_hdr],
                native_reports: Vec::new(),
                shadow_reports: Vec::new(),
                shadow_notes: Vec::new(),
                disagreement_or_replay_failed: false,
                unavailable: true,
                model_illformed: false,
            });
        }
    }

    if proto_entries.is_empty() && !explicit && !shadow {
        return None;
    }

    if selection == EngineSelection::Native {
        let native_reports = analyze_ir_symbolic(ir, &MsrBudget::default());
        return Some(SymbolicEnginePassOutput {
            engine_requested: engine_label.to_string(),
            shadow_enabled: false,
            results: Vec::new(),
            result_qualified_names: Vec::new(),
            result_has_security_header: Vec::new(),
            native_reports,
            shadow_reports: Vec::new(),
            shadow_notes: vec![
                "EXPERIMENTAL: native bounded MSR engine (not Tamarin/ProVerif); budget cutoffs fail closed as BudgetExhausted.".to_string(),
            ],
            disagreement_or_replay_failed: false,
            unavailable: false,
            model_illformed: false,
        });
    }

    let mut results = Vec::new();
    let mut result_qualified_names = Vec::new();
    let mut result_has_security_header = Vec::new();
    let mut disagreement_or_replay_failed = false;
    let mut unavailable = false;
    let mut model_illformed = false;

    for entry in &proto_entries {
        let pname = &entry.name;
        if !explicit && protocol_covered_by_theorem(ast, &entry.qualified_name) {
            continue;
        }
        let has_security_header = entry.has_security_header
            || ir
                .proto_items
                .iter()
                .find(|p| p.name == entry.qualified_name)
                .is_some_and(|p| {
                    p.threat.is_some()
                        || p.realizes.is_some()
                        || !p.assuming.is_empty()
                        || !p.requires.is_empty()
                });
        if claim_gated_auto && !explicit && !has_security_header {
            continue;
        }
        let owned_single_ast = if proto_entries.len() == 1 && entry.is_top_level {
            None
        } else {
            Some(extract_single_protocol_ast(ast, entry))
        };
        let target_ast = owned_single_ast.as_ref().unwrap_or(ast);
        let lowered = lower_named_protocol(target_ast, ir, pname);
        match lowered {
            Ok(model) => {
                if !explicit && matches!(model.fragment, SymbolicFragment::Unsupported(_)) {
                    continue;
                }
                if !explicit && model.obligations.is_empty() {
                    continue;
                }
                let mut opts = VerifyOptions::default();
                opts.selection = selection;
                opts.timeout = Duration::from_secs(30);
                let res = verify_symbolic_protocol(target_ast, ir, &opts);
                match res.verdict {
                    EngineVerdictKind::EngineDisagreement | EngineVerdictKind::ReplayFailed => {
                        disagreement_or_replay_failed = true;
                    }
                    EngineVerdictKind::EngineUnavailable => unavailable = true,
                    EngineVerdictKind::ModelIllformed => model_illformed = true,
                    _ => {}
                }
                results.push(res);
                result_qualified_names.push(entry.qualified_name.clone());
                result_has_security_header.push(has_security_header);
            }
            Err(err) => {
                if explicit {
                    model_illformed = true;
                    results.push(CombinedVerificationResult {
                        protocol_name: pname.clone(),
                        verdict: EngineVerdictKind::ModelIllformed,
                        fragment: SymbolicFragment::Unsupported(err.to_string()),
                        model_digest: String::new(),
                        tamarin_report: None,
                        proverif_report: None,
                        replay_verifications: Vec::new(),
                        notes: vec![format!("lowering failed: {err}")],
                        bug_bundle_dir: None,
                        experimental_badge: false,
                    });
                    result_qualified_names.push(entry.qualified_name.clone());
                    result_has_security_header.push(has_security_header);
                } else if has_security_header || !claim_gated_auto {
                    results.push(CombinedVerificationResult {
                        protocol_name: pname.clone(),
                        verdict: EngineVerdictKind::Unknown,
                        fragment: SymbolicFragment::Unsupported(err.to_string()),
                        model_digest: String::new(),
                        tamarin_report: None,
                        proverif_report: None,
                        replay_verifications: Vec::new(),
                        notes: vec![format!("symbolic lowering failed: {err}")],
                        bug_bundle_dir: None,
                        experimental_badge: false,
                    });
                    result_qualified_names.push(entry.qualified_name.clone());
                    result_has_security_header.push(has_security_header);
                }
            }
        }
    }

    if results.is_empty() && !explicit && !shadow {
        return None;
    }

    let mut shadow_reports = Vec::new();
    let mut shadow_notes = Vec::new();
    if shadow {
        shadow_reports = analyze_ir_symbolic(ir, &MsrBudget::default());
        for sr in &shadow_reports {
            let ref_verdict = results
                .iter()
                .enumerate()
                .find(|(i, r)| {
                    r.protocol_name == sr.protocol_name
                        || result_qualified_names
                            .get(*i)
                            .is_some_and(|q| q == &sr.protocol_name)
                })
                .map(|(_, r)| &r.verdict);
            shadow_notes.push(format!(
                "SHADOW [EXPERIMENTAL] native-symbolic-msr on `{}`: {:?} (ref={:?})",
                sr.protocol_name, sr.overall_verdict, ref_verdict
            ));
        }
    }

    Some(SymbolicEnginePassOutput {
        engine_requested: engine_label.to_string(),
        shadow_enabled: shadow,
        results,
        result_qualified_names,
        result_has_security_header,
        native_reports: Vec::new(),
        shadow_reports,
        shadow_notes,
        disagreement_or_replay_failed,
        unavailable,
        model_illformed,
    })
}
