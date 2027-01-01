use super::badge::StrictAuditSummary;
use crate::common::is_valid_lean_root;
use crate::mutate::run_soundness_mutant_suite;
use proofoven_lean_bridge::audit_axioms_and_bijection;
use std::path::Path;

pub(super) fn run_strict_audit(lean_root_opt: Option<&Path>, no_lean: bool) -> StrictAuditSummary {
    let mut notes = Vec::new();
    let (rows, lean_root) = run_soundness_mutant_suite(lean_root_opt, !no_lean);

    let total_checked = rows.len();
    let killed = rows.iter().filter(|r| r.killed).count();
    let kill_rate = if total_checked > 0 {
        (killed as f64 / total_checked as f64) * 100.0
    } else {
        0.0
    };
    for r in rows.iter().filter(|r| !r.killed) {
        notes.push(format!(
            "Mutant {} survived (observed: {}, detail: {})",
            r.id, r.observed_code, r.detail
        ));
    }

    if no_lean {
        notes.push(
            "Lean 4 audit skipped (--no-lean); mutants verified via pure-Rust + proofoven-certcheck"
                .to_string(),
        );
        let passed = total_checked > 0 && killed == total_checked;
        return StrictAuditSummary {
            mutation_suite: "soundness".to_string(),
            mutants_total: total_checked,
            mutants_killed: killed,
            mutation_kill_rate: kill_rate,
            lean_root: None,
            lean_skipped: true,
            lean_bijection_ok: None,
            lean_axiom_hygiene_clean: None,
            forbidden_axioms: Vec::new(),
            passed,
            notes,
        };
    }

    // Strict mode WITHOUT --no-lean: NEVER silently skip Lean 4!
    let (lean_bijection_ok, lean_axiom_hygiene_clean, forbidden_axioms, lean_ok) = match &lean_root
    {
        Some(lr) if is_valid_lean_root(lr) => match audit_axioms_and_bijection(lr) {
            Ok(rep) => {
                if !rep.passed {
                    notes.push("Lean 4 axiom/bijection audit reported issues".to_string());
                }
                let axioms_clean = rep.forbidden_axioms.is_empty();
                let ok = rep.passed && rep.bijection_ok && axioms_clean;
                (Some(rep.bijection_ok), Some(axioms_clean), rep.forbidden_axioms, ok)
            }
            Err(e) => {
                notes.push(format!("Lean 4 axiom/bijection audit failed: {e}"));
                (None, None, Vec::new(), false)
            }
        },
        Some(lr) => {
            notes.push(format!(
                "Lean 4 workspace invalid (missing lakefile.toml/lakefile.lean): {}",
                lr.display()
            ));
            (None, None, Vec::new(), false)
        }
        None => {
            notes.push(
                "Lean 4 workspace (`lean/`) not found; --strict requires Lean 4 unless --no-lean is explicitly passed"
                    .to_string(),
            );
            (None, None, Vec::new(), false)
        }
    };

    let passed = total_checked > 0 && killed == total_checked && lean_ok;

    StrictAuditSummary {
        mutation_suite: "soundness".to_string(),
        mutants_total: total_checked,
        mutants_killed: killed,
        mutation_kill_rate: kill_rate,
        lean_root: lean_root.map(|p| p.display().to_string()),
        lean_skipped: false,
        lean_bijection_ok,
        lean_axiom_hygiene_clean,
        forbidden_axioms,
        passed,
        notes,
    }
}
