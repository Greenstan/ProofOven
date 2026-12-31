use crate::common::{emit_io_error, find_lean_root};
use crate::render::{render_card, RenderConfig};
use proofoven_lean_bridge::audit_axioms_and_bijection;
use std::path::Path;
use std::time::Instant;

pub fn cmd_audit_axioms(lean_root_opt: Option<&Path>, cfg: &RenderConfig) -> i32 {
    let start = Instant::now();
    let lean_root = match find_lean_root(lean_root_opt) {
        Some(p) => p,
        None => {
            emit_io_error(
                "audit-axioms",
                "could not locate `lean/` directory with lakefile.toml; pass --lean-root <dir>",
                cfg,
            );
            return 5;
        }
    };

    let report = match audit_axioms_and_bijection(&lean_root) {
        Ok(r) => r,
        Err(e) => {
            emit_io_error(&lean_root.display().to_string(), &e, cfg);
            return 5;
        }
    };
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let total_rules = proofoven_rewrite::rule_manifest().len();
    let matched_rules = total_rules.saturating_sub(report.missing_lean_proofs.len());
    let exit_code = if report.passed { 0 } else { 5 };

    if cfg.is_sarif() {
        let mut diags = Vec::new();
        if !report.bijection_ok {
            for name in &report.missing_lean_proofs {
                diags.push(proofoven_ir::DiagnosticEnvelope::error(
                    "E_AUDIT_MISSING_LEAN_PROOF",
                    proofoven_ir::OvenVerdict::Burnt,
                    proofoven_syntax::Span::default(),
                    format!("Missing Lean 4 proof for rewrite rule `{name}`"),
                ));
            }
            for name in &report.extra_lean_proofs {
                diags.push(proofoven_ir::DiagnosticEnvelope::error(
                    "E_AUDIT_EXTRA_LEAN_PROOF",
                    proofoven_ir::OvenVerdict::Burnt,
                    proofoven_syntax::Span::default(),
                    format!("Extra Lean 4 proof with no matching Rust rule: `{name}`"),
                ));
            }
        }
        for ax in &report.forbidden_axioms {
            diags.push(proofoven_ir::DiagnosticEnvelope::error(
                "E_LEAN_AXIOM_AUDIT_FAIL",
                proofoven_ir::OvenVerdict::Burnt,
                proofoven_syntax::Span::default(),
                format!("Forbidden Lean 4 axiom detected: `{ax}`"),
            ));
        }
        if !report.passed && diags.is_empty() {
            diags.push(proofoven_ir::DiagnosticEnvelope::error(
                "E_LEAN_AXIOM_AUDIT_FAIL",
                proofoven_ir::OvenVerdict::Burnt,
                proofoven_syntax::Span::default(),
                "Axiom and bijection audit failed.".to_string(),
            ));
        }
        cfg.print_json(&crate::sarif::build_sarif(
            "audit-axioms",
            &lean_root.display().to_string(),
            "",
            &diags,
        ));
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": report.passed,
            "lean_root": lean_root.display().to_string(),
            "elapsed_ms": elapsed_ms,
            "total_rewrite_rules": total_rules,
            "matched_rewrite_rules": matched_rules,
            "report": report,
        }));
        return exit_code;
    }

    let mut sec_bijection = vec![
        cfg.bold("1-to-1 Rust ↔ Lean Rewrite Rule Bijection"),
        format!(
            "  Status  : {}  ({matched_rules}/{total_rules} matched, missing = {}, extra = {})",
            if report.bijection_ok {
                cfg.emerald("MATCHED")
            } else {
                cfg.crimson("MISMATCH")
            },
            report.missing_lean_proofs.len(),
            report.extra_lean_proofs.len()
        ),
    ];
    if !report.missing_lean_proofs.is_empty() {
        sec_bijection.push(format!(
            "  Missing : {}",
            report.missing_lean_proofs.join(", ")
        ));
    }
    if !report.extra_lean_proofs.is_empty() {
        sec_bijection.push(format!("  Extra   : {}", report.extra_lean_proofs.join(", ")));
    }

    let mut sec_axioms = vec![
        cfg.bold("Live Lean 4 `#print axioms` Verification"),
        format!(
            "  Status  : {}  ({} forbidden axiom(s), {} theorem(s) checked)",
            if report.forbidden_axioms.is_empty() {
                cfg.emerald("CLEAN")
            } else {
                cfg.crimson("DIRTY")
            },
            report.forbidden_axioms.len(),
            report.checked_theorems.len()
        ),
        "  Allowed : propext, Classical.choice, Quot.sound".to_string(),
    ];
    if !report.forbidden_axioms.is_empty() {
        sec_axioms.push(format!(
            "  Forbidden: {}",
            report.forbidden_axioms.join(", ")
        ));
    }

    let header = vec![
        format!("Lean Root  {}", cfg.bold(&lean_root.display().to_string())),
        format!("Elapsed    {elapsed_ms:.1}ms"),
    ];
    let badge = if report.passed {
        cfg.emerald("✓ AUDIT CLEAN")
    } else {
        cfg.crimson("✗ AUDIT FAILED")
    };
    let accent = if report.passed { (52, 211, 153) } else { (239, 68, 68) };

    print!(
        "{}",
        render_card(
            "ProofOven Axiom & Bijection Audit",
            &badge,
            &[header, sec_bijection, sec_axioms],
            cfg,
            Some(accent),
        )
    );
    exit_code
}
