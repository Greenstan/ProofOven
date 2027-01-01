use crate::render::RenderConfig;
use proofoven_cryptanalysis::symbolic_msr::MsrVerdict;
use proofoven_engines::{EngineVerdictKind, OverallEngineStatus, ParsedEngineReport};
use super::symbolic::SymbolicEnginePassOutput;

pub(super) fn format_symbolic_engine_lines(
    pass: &SymbolicEnginePassOutput,
    cfg: &RenderConfig,
) -> Vec<String> {
    let fmt_rep = |r: &ParsedEngineReport| {
        format!(
            "{} ({})",
            r.engine,
            r.version.as_deref().unwrap_or("unknown")
        )
    };
    let mut lines = vec![cfg.bold("Symbolic Protocol Engines")];
    for res in &pass.results {
        let eng_parts: Vec<String> = if res.verdict == EngineVerdictKind::Proved {
            let mut provers = Vec::new();
            if let Some(t) = &res.tamarin_report
                && matches!(t.overall, OverallEngineStatus::Proved)
            {
                provers.push(fmt_rep(t));
            }
            if let Some(p) = &res.proverif_report
                && matches!(p.overall, OverallEngineStatus::Proved)
            {
                provers.push(fmt_rep(p));
            }
            provers
        } else {
            let mut ran = Vec::new();
            if let Some(t) = &res.tamarin_report {
                ran.push(fmt_rep(t));
            }
            if let Some(p) = &res.proverif_report {
                ran.push(fmt_rep(p));
            }
            ran
        };
        let eng_str = if eng_parts.is_empty() {
            if res.experimental_badge {
                "native [EXPERIMENTAL]".to_string()
            } else {
                "none".to_string()
            }
        } else {
            eng_parts.join(" + ")
        };
        let badge = match res.verdict {
            EngineVerdictKind::Proved => cfg.emerald("PROVED"),
            EngineVerdictKind::Burnt => cfg.crimson("BURNT (replayed)"),
            EngineVerdictKind::Unknown => cfg.amber("UNKNOWN"),
            EngineVerdictKind::ModelIllformed => cfg.crimson("MODEL-ILLFORMED"),
            EngineVerdictKind::EngineUnavailable => cfg.amber("ENGINE-UNAVAILABLE"),
            EngineVerdictKind::EngineDisagreement => cfg.crimson("ENGINE-DISAGREEMENT"),
            EngineVerdictKind::ReplayFailed => cfg.crimson("REPLAY-FAILED"),
        };
        let digest = if res.model_digest.len() >= 12 {
            &res.model_digest[..12]
        } else {
            &res.model_digest
        };
        lines.push(format!(
            "  [{badge}] `{}` via {eng_str}  digest={digest}",
            res.protocol_name
        ));
        if let Some(ref dir) = res.bug_bundle_dir {
            lines.push(format!("    bug bundle: {}", dir.display()));
        }
        let proverif_version_missing = res
            .proverif_report
            .as_ref()
            .is_some_and(|p| p.version.is_none());
        for n in &res.notes {
            let sanitized = if proverif_version_missing && n.contains("PROVED by proverif (2.05,") {
                n.replace("PROVED by proverif (2.05,", "PROVED by proverif (unknown,")
            } else {
                n.clone()
            };
            lines.push(format!("    note: {sanitized}"));
        }
    }
    for nr in &pass.native_reports {
        match &nr.overall_verdict {
            MsrVerdict::AttackFound {
                steps,
                property_violated,
                attacker_knowledge_witness,
            } => {
                let wit = attacker_knowledge_witness
                    .as_ref()
                    .map(|t| format!(", witness={t}"))
                    .unwrap_or_default();
                lines.push(format!(
                    "  [{}] `{}` ({}, trust={}): ATTACK on `{}` ({} step(s){wit})",
                    cfg.crimson("EXPERIMENTAL-NATIVE-MSR"),
                    nr.protocol_name,
                    nr.engine_id,
                    nr.trust_level,
                    property_violated,
                    steps.len()
                ));
            }
            MsrVerdict::BudgetExhausted {
                states_explored,
                reason,
            } => {
                lines.push(format!(
                    "  [{}] `{}` ({}, trust={}): INCONCLUSIVE / BudgetExhausted after {} state(s): {reason}",
                    cfg.amber("EXPERIMENTAL-NATIVE-MSR"),
                    nr.protocol_name,
                    nr.engine_id,
                    nr.trust_level,
                    states_explored
                ));
            }
            MsrVerdict::Verified {
                states_explored,
                max_depth_reached,
            } => {
                lines.push(format!(
                    "  [{}] `{}` ({}, trust={}): verified within bounded MSR model ({} state(s), max_depth={max_depth_reached}; NOT Tamarin/ProVerif)",
                    cfg.amber("EXPERIMENTAL"),
                    nr.protocol_name,
                    nr.engine_id,
                    nr.trust_level,
                    states_explored
                ));
            }
        }
    }
    for sn in &pass.shadow_notes {
        lines.push(format!("  {sn}"));
    }
    lines
}
