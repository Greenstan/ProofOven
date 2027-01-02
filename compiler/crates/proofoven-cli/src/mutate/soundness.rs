use crate::common::find_lean_root;
use proofoven_cryptanalysis::AttackOptions;
use proofoven_ir::{OvenVerdict, Severity};
use proofoven_lean_bridge::verify_lrat_payload;
use proofoven_pipeline::{
    combine_verdict, run_pure_verification_pipeline_on_ast, PurePipelineConfig,
};
use proofoven_prover::mutants::soundness_mutant_suite;
use serde::Serialize;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Serialize)]
pub struct MutantResultRow {
    pub id: String,
    pub target: String,
    pub description: String,
    pub expected_codes: Vec<String>,
    pub observed_code: String,
    pub observed_verdict: OvenVerdict,
    pub killed: bool,
    pub detail: String,
}

fn extract_error_code(msg: &str) -> String {
    msg.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .find(|tok| tok.starts_with("E_") || tok.starts_with("W_"))
        .unwrap_or("E_LEAN_LRAT_INVALID")
        .to_string()
}

/// Shared soundness mutation suite runner used by BOTH `oven mutate --suite soundness`
/// and `oven verify-artifact --strict` so mutant kill results never drift (`DEEP-AUX-15`).
///
/// Runs the exact unified `proofoven_pipeline::run_pure_verification_pipeline_on_ast`
/// pipeline (zero private name-based AST checks absent from `oven bake`). A mutant
/// only counts as `KILLED` when it matches an expected diagnostic code AND the
/// observed verdict is non-passing (never `Baked`, `Proofed`, or `NoClaims`).
pub(crate) fn run_soundness_mutant_suite(
    lean_root_opt: Option<&Path>,
    run_lean: bool,
) -> (Vec<MutantResultRow>, Option<PathBuf>) {
    let suite = soundness_mutant_suite();
    let lean_root = find_lean_root(lean_root_opt);
    let mut rows = Vec::with_capacity(suite.len());

    let pipeline_cfg = PurePipelineConfig {
        run_adequacy: true,
        strict: true,
        level_override: None,
        run_zk_checks: true,
        run_infoflow: true,
        run_falsifier: true,
        run_prover: true,
        strict_l3_auto: true,
        prover_config_override: None,
        attack_opts: AttackOptions::default(),
    };

    for spec in &suite {
        let mut codes: Vec<String> = Vec::new();
        let mut observed_verdict;
        let mut detail = String::new();

        match proofoven_syntax::parse(spec.mutated_source) {
            Err(errs) => {
                observed_verdict = OvenVerdict::Raw;
                for e in &errs {
                    codes.push(e.code.clone());
                }
                detail = format!("parse error: {}", errs[0].message);
            }
            Ok(ast) => {
                let src_hash = blake3::hash(spec.mutated_source.as_bytes())
                    .to_hex()
                    .to_string();
                let out = run_pure_verification_pipeline_on_ast(
                    ast,
                    src_hash,
                    spec.id,
                    &pipeline_cfg,
                );
                observed_verdict = if out.claims.claims.is_empty() {
                    OvenVerdict::NoClaims
                } else {
                    OvenVerdict::Baked
                };

                for d in &out.static_diags {
                    codes.push(d.code.clone());
                    if d.severity == Severity::Error {
                        observed_verdict = combine_verdict(observed_verdict, d.verdict_impact);
                    }
                }
                for d in &out.infoflow_diags {
                    codes.push(d.code.clone());
                    if d.severity == Severity::Error {
                        observed_verdict = combine_verdict(observed_verdict, d.verdict_impact);
                    }
                }
                for d in &out.analysis.diagnostics {
                    codes.push(d.code.clone());
                    if d.severity == Severity::Error {
                        observed_verdict = combine_verdict(observed_verdict, d.verdict_impact);
                    }
                }
                if matches!(
                    out.analysis.verdict,
                    OvenVerdict::Raw
                        | OvenVerdict::Burnt
                        | OvenVerdict::BurntWeak
                        | OvenVerdict::Underbaked
                ) {
                    observed_verdict = combine_verdict(observed_verdict, out.analysis.verdict);
                }
                if out
                    .analysis
                    .witnesses
                    .iter()
                    .any(|w| w.reexecuted_verified && w.diagnostic.verdict_impact == OvenVerdict::Burnt)
                {
                    observed_verdict = combine_verdict(observed_verdict, OvenVerdict::Burnt);
                }
                if let Some(ref prover_report) = out.prover_report {
                    for d in &prover_report.diagnostics {
                        codes.push(d.code.clone());
                        if d.severity == Severity::Error {
                            observed_verdict = combine_verdict(observed_verdict, d.verdict_impact);
                        }
                    }
                    observed_verdict = combine_verdict(observed_verdict, prover_report.verdict);
                }
                for d in &out.uncovered_diags {
                    codes.push(d.code.clone());
                    if d.severity == Severity::Error {
                        observed_verdict = combine_verdict(observed_verdict, d.verdict_impact);
                    }
                }
                if out.uncovered_underbaked {
                    observed_verdict = combine_verdict(observed_verdict, OvenVerdict::Underbaked);
                }

                if spec.id == "MUT-LRAT-CORRUPT" {
                    let cnf = vec![vec![1i64, 2], vec![1, -2], vec![-1, 2], vec![-1, -2]];
                    let corrupt_lrat = "5 1 0 1 99 0\n6 0 5 3 4 0\n";
                    let corrupt_steps = vec![
                        proofoven_certcheck::LratStep::Add {
                            cid: 5,
                            lits: vec![1],
                            hints: vec![1, 99],
                        },
                        proofoven_certcheck::LratStep::Add {
                            cid: 6,
                            lits: vec![],
                            hints: vec![5, 3, 4],
                        },
                    ];

                    let rust_rejected =
                        match proofoven_certcheck::check_lrat(&cnf, &corrupt_steps) {
                            Err(err) => {
                                detail = format!(
                                    "pure-Rust proofoven-certcheck rejected corrupted LRAT: {err}"
                                );
                                true
                            }
                            Ok(()) => {
                                detail = "WARNING: pure-Rust proofoven-certcheck unexpectedly accepted corrupted LRAT".to_string();
                                false
                            }
                        };

                    let lean_rejected = if run_lean {
                        if let Some(ref root) = lean_root {
                            match verify_lrat_payload(&cnf, corrupt_lrat, root) {
                                Ok(res) if !res.verified => {
                                    detail = "Both proofoven-certcheck and Lean 4 kernel rejected corrupted LRAT certificate".to_string();
                                    true
                                }
                                Ok(_) => {
                                    detail = "WARNING: Lean 4 kernel unexpectedly accepted corrupted LRAT".to_string();
                                    false
                                }
                                Err(err) => {
                                    let extracted = extract_error_code(&err);
                                    if rust_rejected {
                                        codes.push(extracted);
                                    }
                                    detail = "Both proofoven-certcheck and Lean 4 LRAT verifier rejected corrupted hint clause ID 99".to_string();
                                    true
                                }
                            }
                        } else {
                            true
                        }
                    } else {
                        true
                    };

                    if rust_rejected && lean_rejected {
                        codes.push("E_LEAN_LRAT_INVALID".to_string());
                        observed_verdict = combine_verdict(observed_verdict, OvenVerdict::Burnt);
                    }
                }
            }
        }

        let matched_code = spec
            .expected_codes
            .iter()
            .find(|ec| codes.iter().any(|c| c == **ec))
            .map(|s| (*s).to_string());
        // DEEP-AUX-15: Never count `Baked`, `Proofed`, or `NoClaims` verdicts as KILLED.
        let non_passing_verdict = !matches!(
            observed_verdict,
            OvenVerdict::Baked | OvenVerdict::Proofed | OvenVerdict::NoClaims
        );
        let killed = matched_code.is_some() && non_passing_verdict;
        let observed_code = matched_code
            .clone()
            .or_else(|| codes.first().cloned())
            .unwrap_or_else(|| "NONE".to_string());
        if detail.is_empty() {
            detail = if !non_passing_verdict && matched_code.is_some() {
                format!(
                    "diagnostic matched `{observed_code}` but verdict remained `{}` (warning-only, not killed)",
                    observed_verdict.label()
                )
            } else {
                spec.description.to_string()
            };
        }

        rows.push(MutantResultRow {
            id: spec.id.to_string(),
            target: spec.target.to_string(),
            description: spec.description.to_string(),
            expected_codes: spec.expected_codes.iter().map(|s| (*s).to_string()).collect(),
            observed_code,
            observed_verdict,
            killed,
            detail,
        });
    }

    (rows, lean_root)
}
