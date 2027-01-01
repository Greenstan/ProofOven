use crate::common::{LoadedFile, emit_io_error};
use crate::render::RenderConfig;
use proofoven_cryptanalysis::symmetric_trails::{SBoxReport, analyze_sbox};
use proofoven_cryptanalysis::targeted::{
    AttackBudget,
    AuditPolicy,
    ConcreteAuditReport,
    ConcreteTarget,
    audit_targets,
};
use proofoven_cryptanalysis::trace_equiv::{EquivBudget, EquivVerdict, verify_oven_trace_equiv};
use proofoven_pipeline::{Ac4CircuitReport, run_ac4_zk_audit};
use std::path::Path;
use super::attack_format::TraceEquivItemReport;
use super::probes::{
    extract_concrete_targets_for_file,
    extract_user_sboxes_from_ast,
    file_has_bv_targets,
    is_nt_concrete_target,
};
use super::sym_engines::{SymEnginesReport, run_sym_engines, run_user_sym_engines};

pub(super) struct AttackTargetsOutcome {
    pub(super) equiv_results: Option<Vec<TraceEquivItemReport>>,
    pub(super) ac4_reports: Vec<Ac4CircuitReport>,
    pub(super) horizon_notes: Vec<String>,
    pub(super) user_sboxes: Vec<(String, Vec<u8>)>,
    pub(super) user_sbox_reports: Vec<SBoxReport>,
    pub(super) file_concrete_audit: Option<ConcreteAuditReport>,
    pub(super) sym_engines_report: Option<SymEnginesReport>,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_attack_targets(
    file: Option<&Path>,
    loaded: &Option<LoadedFile>,
    pillar_norm: &str,
    sym_mode_norm: &Option<String>,
    seed: Option<&str>,
    run_equiv: bool,
    run_ac4: bool,
    run_bv: bool,
    run_sym: bool,
    run_nt: bool,
    cfg: &RenderConfig,
) -> Result<AttackTargetsOutcome, i32> {
    let equiv_results: Option<Vec<TraceEquivItemReport>> = if run_equiv {
        let Some(l) = loaded else {
            emit_io_error(
                "attack",
                "`--pillar equiv` requires a `.oven` protocol file",
                cfg,
            );
            return Err(1);
        };
        match verify_oven_trace_equiv(&l.ir, &EquivBudget::default()) {
            Ok(pairs) => Some(
                pairs
                    .into_iter()
                    .map(|(protocol, verdict)| {
                        let status = match &verdict {
                            EquivVerdict::Equivalent { .. } => "equivalent",
                            EquivVerdict::Distinguished(_) => "distinguished",
                            EquivVerdict::Inconclusive { .. } => "inconclusive",
                        }
                        .to_string();
                        TraceEquivItemReport {
                            protocol,
                            status,
                            verdict,
                        }
                    })
                    .collect(),
            ),
            Err(e) => {
                emit_io_error(&l.path, &e, cfg);
                return Err(1);
            }
        }
    } else {
        None
    };

    let ac4_reports: Vec<Ac4CircuitReport> = if run_ac4
        || (run_bv && loaded.as_ref().is_some_and(|l| file_has_bv_targets(&l.ast)))
    {
        loaded
            .as_ref()
            .map(|l| run_ac4_zk_audit(&l.ast))
            .unwrap_or_default()
    } else {
        Vec::new()
    };

    // TOOL-03: Extract real targets from `<file.oven>` instead of auditing hardcoded toy probes.
    let mut horizon_notes: Vec<String> = Vec::new();
    let user_sboxes: Vec<(String, Vec<u8>)> = loaded
        .as_ref()
        .map(|l| extract_user_sboxes_from_ast(&l.ast))
        .unwrap_or_default();
    let user_sbox_reports: Vec<SBoxReport> = if loaded.is_some() && run_sym {
        user_sboxes
            .iter()
            .map(|(name, table)| analyze_sbox(name, table))
            .collect()
    } else {
        Vec::new()
    };

    let extracted_file_targets: Vec<ConcreteTarget> = if let (Some(path), Some(l)) = (file, loaded)
        && (run_nt || run_sym)
    {
        extract_concrete_targets_for_file(path, &l.ast, seed)
    } else {
        Vec::new()
    };

    let mut file_audit_targets: Vec<ConcreteTarget> = Vec::new();
    if let Some(l) = loaded {
        if run_nt {
            let nt_only: Vec<ConcreteTarget> = extracted_file_targets
                .iter()
                .filter(|t| is_nt_concrete_target(t))
                .cloned()
                .collect();
            if nt_only.is_empty() && matches!(pillar_norm, "nt" | "number-theory") {
                horizon_notes.push(format!("no concrete nt targets found in {}", l.path));
            }
            file_audit_targets.extend(nt_only);
        }
        if run_sym {
            let sbox_only: Vec<ConcreteTarget> = extracted_file_targets
                .iter()
                .filter(|t| matches!(t, ConcreteTarget::CustomSBox(_)))
                .cloned()
                .collect();
            file_audit_targets.extend(sbox_only);
        }
    }

    let file_concrete_audit: Option<ConcreteAuditReport> = if !file_audit_targets.is_empty() {
        let mut budget = AttackBudget::default();
        let policy = AuditPolicy::default();
        Some(audit_targets(&file_audit_targets, &policy, &mut budget))
    } else {
        None
    };

    let sym_engines_report: Option<SymEnginesReport> = if let Some(sm) = sym_mode_norm {
        if let Some(l) = loaded {
            match run_user_sym_engines(sm, &user_sboxes) {
                Ok(Some(rep)) => Some(rep),
                Ok(None) => {
                    horizon_notes.push(format!(
                        "no matching symmetric cipher/sbox targets for --sym-mode {sm} found in {}",
                        l.path
                    ));
                    None
                }
                Err(e) => {
                    emit_io_error(sm, &e, cfg);
                    return Err(1);
                }
            }
        } else {
            match run_sym_engines(sm) {
                Ok(rep) => Some(rep),
                Err(e) => {
                    emit_io_error(sm, &e, cfg);
                    return Err(1);
                }
            }
        }
    } else {
        None
    };
    Ok(AttackTargetsOutcome {
        equiv_results,
        ac4_reports,
        horizon_notes,
        user_sboxes,
        user_sbox_reports,
        file_concrete_audit,
        sym_engines_report,
    })
}
