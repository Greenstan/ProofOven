use crate::render::{RenderConfig, render_card};
use crate::sarif::build_sarif_nonempty_on_failure;
use proofoven_cryptanalysis::AttackOptions;
use proofoven_cryptanalysis::targeted::{
    AttackBudget,
    AuditPolicy,
    CheckStatus,
    ConcreteAuditReport,
    KeyCandidate,
    SelectionPolicy,
    audit_targets,
    select_key,
};
use proofoven_ir::OvenVerdict;
use proofoven_pipeline::dedup_diagnostics;
use std::time::Instant;
use super::concrete_req::ConcreteRequest;
use super::options::format_horizon_lines;

pub(super) fn concrete_exit_code(report: &ConcreteAuditReport) -> i32 {
    let has_verified_break = report.witnesses.iter().any(|w| w.reexecuted_verified);
    if has_verified_break {
        5
    } else if report.verdict == OvenVerdict::Burnt {
        5
    } else if report.verdict == OvenVerdict::BurntWeak {
        4
    } else {
        0
    }
}

pub(super) fn render_concrete_report_lines(report: &ConcreteAuditReport, cfg: &RenderConfig) -> Vec<String> {
    let mut lines = Vec::new();
    for target in &report.targets {
        lines.push(format!(
            "{}  {}  {}",
            cfg.bold("Target"),
            cfg.cyan(&target.target_name),
            cfg.dim(&format!("({})", target.target_kind))
        ));
        for check in &target.checks {
            match &check.status {
                CheckStatus::Broken { attack_id } => lines.push(format!(
                    "  {} {} {}",
                    cfg.crimson("✗"),
                    cfg.crimson(&format!("[{attack_id}]")),
                    check.detail
                )),
                CheckStatus::Passed => lines.push(format!(
                    "  {} {}",
                    cfg.emerald("✓"),
                    check.detail
                )),
                CheckStatus::Warning { code } => lines.push(format!(
                    "  {} {} {}",
                    cfg.orange("⚠"),
                    cfg.orange(&format!("[{code}]")),
                    check.detail
                )),
                CheckStatus::Skipped { reason } => {
                    lines.push(format!("  {} {} — {}", cfg.dim("…"), check.name, reason))
                }
            }
        }
    }
    if !report.witnesses.is_empty() {
        lines.push(cfg.bold(&format!(
            "Verified Attack Witnesses ({})",
            report.witnesses.len()
        )));
        for (i, w) in report.witnesses.iter().enumerate() {
            lines.push(format!(
                "  #{} [{} | {}] target=`{}` (reexecuted_verified={})",
                i + 1,
                w.attack_id,
                w.attack_class,
                w.target_name,
                w.reexecuted_verified
            ));
            lines.push(format!("     {}", w.summary));
            if let Some(sec) = &w.recovered_secret {
                lines.push(format!("     recovered: {sec}"));
            }
            for step in &w.trace_steps {
                lines.push(format!("     -> {step}"));
            }
            for tip in &w.repair_recipe {
                lines.push(format!("     repair: {tip}"));
            }
        }
    }
    if let Some(sel) = &report.selection {
        lines.push(cfg.bold("Deterministic Key Selection"));
        lines.push(format!(
            "  selected: {}",
            sel.selected.as_deref().unwrap_or("NONE")
        ));
        lines.push(format!("  rationale: {}", sel.rationale));
        if !sel.eligible.is_empty() {
            lines.push(format!("  eligible: {}", sel.eligible.join(", ")));
        }
        for rej in &sel.rejected {
            lines.push(format!("  rejected `{}`: {}", rej.id, rej.reasons.join("; ")));
        }
        for rec in &sel.recommendations {
            lines.push(format!("  recommendation: {rec}"));
        }
    }
    lines.extend(format_horizon_lines(&report.horizon, cfg));
    lines
}

pub(super) fn emit_concrete_attack(
    req: ConcreteRequest,
    select_key_requested: bool,
    pillar_norm: &str,
    plugins: &[String],
    certify_lrat: bool,
    attack_opts: AttackOptions,
    cfg: &RenderConfig,
) -> i32 {
    let start = Instant::now();
    let mut budget = AttackBudget::default();
    let policy = AuditPolicy::default();
    let selection_mode = select_key_requested || req.candidates.is_some();
    let report = if selection_mode {
        let candidates: Vec<KeyCandidate> = match &req.candidates {
            Some(c) if !c.is_empty() => c.clone(),
            _ => req
                .targets
                .iter()
                .enumerate()
                .map(|(i, t)| KeyCandidate {
                    id: t.target_name(&format!("candidate-{i}")),
                    target: t.clone(),
                })
                .collect(),
        };
        let selection_policy = SelectionPolicy {
            audit: policy,
            require_parity: false,
        };
        select_key(&candidates, &selection_policy, &mut budget).0
    } else {
        audit_targets(&req.targets, &policy, &mut budget)
    };
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let exit_code = concrete_exit_code(&report);
    let has_verified_break = report.witnesses.iter().any(|w| w.reexecuted_verified);

    if cfg.is_sarif() {
        let mut sarif_diags = report.diagnostics.clone();
        if sarif_diags.is_empty() {
            for w in &report.witnesses {
                sarif_diags.push(w.diagnostic.clone());
            }
        }
        let sarif_diags = dedup_diagnostics(sarif_diags);
        cfg.print_json(&build_sarif_nonempty_on_failure(
            "attack",
            &req.source_label,
            "",
            &sarif_diags,
            exit_code,
            "E_CA_ATTACK_VERIFIED",
            "Targeted concrete cryptanalysis found a verified break or policy failure.",
        ));
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": exit_code == 0,
            "file": req.source_label,
            "target_source": req.source_label,
            "target_source_kind": req.source_kind,
            "trace_meta": req.trace_meta,
            "pillar": pillar_norm,
            "plugin": plugins.first(),
            "plugins": plugins,
            "certify_lrat": certify_lrat,
            "elapsed_ms": elapsed_ms,
            "exit_code": exit_code,
            "seed": format!("0x{:016x}", attack_opts.seed),
            "seed_source": if attack_opts.deterministic { "deterministic" } else { "os" },
            "report": serde_json::Value::Null,
            "plugin_audit": serde_json::Value::Null,
            "bv_audit": serde_json::Value::Null,
            "symmetric": serde_json::Value::Null,
            "number_theory": serde_json::Value::Null,
            "concrete_audit": report,
        }));
        return exit_code;
    }

    let seed_label = if attack_opts.deterministic {
        format!("deterministic 0x{:016x} (--seed)", attack_opts.seed)
    } else {
        format!("os-entropy 256-bit (0x{:016x})", attack_opts.seed)
    };
    let mut sections = Vec::new();
    sections.push(vec![
        format!(
            "Target  {}  ({}{})",
            cfg.bold(&req.source_label),
            req.source_kind,
            if selection_mode { ", key selection" } else { ", concrete audit" }
        ),
        format!(
            "Result  {}",
            match report.verdict {
                OvenVerdict::Burnt => cfg.crimson(&report.horizon.verdict_label),
                OvenVerdict::BurntWeak => cfg.orange("WEAK KEY / POLICY WARNING"),
                _ => cfg.emerald(&report.horizon.verdict_label),
            }
        ),
        format!("Seed    {seed_label}"),
    ]);
    sections.push(render_concrete_report_lines(&report, cfg));

    let (badge, border_rgb) = if has_verified_break {
        (
            format!("ATTACK FOUND & VERIFIED [{elapsed_ms:.0}ms]"),
            cfg.verdict_border_rgb(OvenVerdict::Burnt),
        )
    } else if report.verdict == OvenVerdict::BurntWeak {
        (
            format!("WEAK KEY / POLICY WARNING [{elapsed_ms:.0}ms]"),
            cfg.verdict_border_rgb(OvenVerdict::BurntWeak),
        )
    } else {
        (
            format!("NO ATTACK FOUND WITHIN MODEL [{elapsed_ms:.0}ms]"),
            (52, 211, 153),
        )
    };
    print!(
        "{}",
        render_card(
            "ProofOven Targeted Cryptanalysis",
            &badge,
            &sections,
            cfg,
            Some(border_rgb)
        )
    );
    exit_code
}
