use crate::ir_model::SymbolicProtocolModel;
use crate::status::{OverallEngineStatus, ParsedEngineReport};

pub(super) fn is_proverif_unsupported_exclusion(model: &SymbolicProtocolModel, err: &str) -> bool {
    let msg_lower = err.to_ascii_lowercase();
    model.has_xor
        || model.has_pairing
        || msg_lower.contains("xor")
        || msg_lower.contains("keystreamunique")
        || msg_lower.contains("pairing")
}

fn obligation_status_severity(status: &crate::status::ObligationStatus) -> u8 {
    match status {
        crate::status::ObligationStatus::SanityPass { .. }
        | crate::status::ObligationStatus::Proved { .. } => 0,
        crate::status::ObligationStatus::UnknownNoProof { .. }
        | crate::status::ObligationStatus::UnknownInconclusive { .. } => 1,
        crate::status::ObligationStatus::Admitted { .. } => 2,
        crate::status::ObligationStatus::SanityFail { .. } => 3,
        crate::status::ObligationStatus::ModelIllformed { .. } => 4,
        crate::status::ObligationStatus::CandidateBurnt { .. } => 5,
    }
}

fn overall_status_severity(status: &OverallEngineStatus) -> u8 {
    match status {
        OverallEngineStatus::Proved => 0,
        OverallEngineStatus::Unsupported(_) => 1,
        OverallEngineStatus::UnknownNoProof(_) => 2,
        OverallEngineStatus::UnknownInconclusive(_) => 3,
        OverallEngineStatus::Admitted(_) => 4,
        OverallEngineStatus::ModelIllformed(_) => 5,
        OverallEngineStatus::CandidateBurnt(_) => 6,
    }
}

pub(super) fn apply_diff_overall(base: &mut ParsedEngineReport, diff_overall: OverallEngineStatus) -> bool {
    if overall_status_severity(&diff_overall) > overall_status_severity(&base.overall) {
        base.overall = diff_overall;
        true
    } else {
        false
    }
}

pub(super) fn extend_unique(target: &mut Vec<String>, extra: Vec<String>) {
    for item in extra {
        if !target.contains(&item) {
            target.push(item);
        }
    }
}

pub(super) fn merge_additive_diff_report(
    base: &mut ParsedEngineReport,
    diff: ParsedEngineReport,
    diff_source: String,
    active_source: &mut String,
) {
    for (k, v) in diff.obligations {
        match base.obligations.get(&k) {
            Some(existing)
                if obligation_status_severity(&v) <= obligation_status_severity(existing) => {}
            _ => {
                base.obligations.insert(k, v);
            }
        }
    }
    extend_unique(&mut base.warnings, diff.warnings);
    extend_unique(&mut base.errors, diff.errors);
    extend_unique(&mut base.advisories, diff.advisories);
    extend_unique(&mut base.missing_obligations, diff.missing_obligations);
    extend_unique(&mut base.duplicate_obligations, diff.duplicate_obligations);
    extend_unique(&mut base.unrecognized_lines, diff.unrecognized_lines);
    let diff_is_burnt = matches!(diff.overall, OverallEngineStatus::CandidateBurnt(_));
    if apply_diff_overall(base, diff.overall) && diff_is_burnt {
        *active_source = diff_source;
    }
}

pub(super) fn report_admitted_items(rep: &ParsedEngineReport) -> Vec<String> {
    let mut items = Vec::new();
    if let OverallEngineStatus::Admitted(list) = &rep.overall {
        items.extend(list.iter().cloned());
    }
    for (name, status) in &rep.obligations {
        if let crate::status::ObligationStatus::Admitted { items: ob_items } = status {
            for it in ob_items {
                items.push(format!("{name}: {it}"));
            }
        }
    }
    items
}

pub(super) fn report_sanity_failures(rep: &ParsedEngineReport) -> Vec<String> {
    let mut failures = Vec::new();
    for (name, status) in &rep.obligations {
        if let crate::status::ObligationStatus::SanityFail { detail } = status {
            failures.push(format!("{name}: {detail}"));
        }
    }
    if let OverallEngineStatus::UnknownInconclusive(reason) = &rep.overall {
        let lower = reason.to_ascii_lowercase();
        if lower.contains("sanity-failed")
            || lower.contains("sanity fail")
            || lower.contains("vacuous")
        {
            failures.push(reason.clone());
        }
    }
    failures
}
