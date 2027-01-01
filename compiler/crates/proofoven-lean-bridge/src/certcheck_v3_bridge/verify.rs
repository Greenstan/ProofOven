//! End-to-end V3 theorem synthesis and live Lean 4 `CoreV3` kernel certification.

use super::extract::extract_claim_from_ast;
use super::lower_games::lower_scheme_ind_cpa_ddh_to_core_v3;
use super::scope::{check_v3_theorem_l3_no_admit, collect_theorem_scope_decls};
use super::steps_ideal::synthesize_ideal_steps;
use super::steps_real::synthesize_real_steps;
use super::{LeanV3CertResult, V3SynthesisOutcome, V3_ALLOWED_AXIOMS};
use crate::runner;
use proofoven_certcheck::core_v3::{
    check_cert_v3, compute_advantage_curve, compute_core_v3_blake3, emit_lean_v3_check_module,
    prog_well_typed, CertCheckResultV3, ProofCertificateV3, CORE_V3_SCHEMA_VERSION,
};
use proofoven_ir::TypedIr;
use proofoven_prover::TheoremProofReport;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

/// Synthesize and Rust-verify a `ProofCertificateV3` for a `claim: <Scheme> is IND_CPA`
/// theorem proved via `by reduce DDH(G) using <Reduction>`.
///
/// On failure (e.g., broken scheme or flawed reduction), runs `compute_advantage_curve`
/// on `real_game` over `q ∈ {5, 11, 23}` to report concrete small-instance attack signals.
pub fn synthesize_v3_for_theorem(
    ir: &TypedIr,
    thm_report: &TheoremProofReport,
) -> V3SynthesisOutcome {
    let decls = collect_theorem_scope_decls(&ir.ast.items, &thm_report.theorem_name);

    if let Err(err) = check_v3_theorem_l3_no_admit(ir, &decls, thm_report) {
        return V3SynthesisOutcome {
            certificate: None,
            check_result: None,
            core_blake3: None,
            failure_reason: Some(err),
            advantage_curve: None,
            proved_statement: None,
            trusted_base: Vec::new(),
        };
    }

    let (claim, prover_linked) = match &thm_report.scheme_notion_claim {
        Some(c) => (c.clone(), true),
        None => match extract_claim_from_ast(&decls, &thm_report.theorem_name) {
            Some(c) => (c, false),
            None => {
                return V3SynthesisOutcome {
                    certificate: None,
                    check_result: None,
                    core_blake3: None,
                    failure_reason: Some(format!(
                        "theorem `{}` is not a linked `claim: <Scheme> is IND_CPA` reduction",
                        thm_report.theorem_name
                    )),
                    advantage_curve: None,
                    proved_statement: None,
                    trusted_base: Vec::new(),
                };
            }
        },
    };

    let bundle = match lower_scheme_ind_cpa_ddh_to_core_v3(
        ir,
        &thm_report.theorem_name,
        &claim.scheme_name,
        &claim.notion_name,
        &claim.assumption_name,
        &claim.reduction_name,
    ) {
        Ok(b) => b,
        Err(err) => {
            return V3SynthesisOutcome {
                certificate: None,
                check_result: None,
                core_blake3: None,
                failure_reason: Some(format!("CoreV3 lowering failed: {err}")),
                advantage_curve: None,
                proved_statement: None,
                trusted_base: Vec::new(),
            };
        }
    };

    let core_blake3 = compute_core_v3_blake3(
        &bundle.real_game,
        &bundle.ddh_real_composed,
        &bundle.ddh_ideal_composed,
    );

    let mut trusted_base = vec![
        "Lean 4 kernel (ProofOven.Kernel.CoreV3)".to_string(),
        format!(".oven -> CoreV3 lowering (blake3:{core_blake3})"),
    ];
    if let Some(inst) = &bundle.trusted_instance {
        trusted_base.push(format!("trusted instance: {inst}"));
    }

    let make_failure = |reason: String, check_result: Option<CertCheckResultV3>| {
        let curve = compute_advantage_curve(&bundle.real_game, &[5, 11, 23]);
        V3SynthesisOutcome {
            certificate: None,
            check_result,
            core_blake3: Some(core_blake3.clone()),
            failure_reason: Some(reason),
            advantage_curve: Some(curve),
            proved_statement: None,
            trusted_base: trusted_base.clone(),
        }
    };

    if !prover_linked {
        return make_failure(
            format!(
                "prover did not link theorem `{}` (verdict: {:?})",
                thm_report.theorem_name, thm_report.verdict
            ),
            None,
        );
    }

    if let Err(err) = prog_well_typed(&bundle.real_game) {
        return make_failure(format!("real_game ill-typed in CoreV3: {err}"), None);
    }
    if let Err(err) = prog_well_typed(&bundle.ddh_real_composed) {
        return make_failure(
            format!("ddh_real_composed ill-typed in CoreV3: {err}"),
            None,
        );
    }
    if let Err(err) = prog_well_typed(&bundle.ddh_ideal_composed) {
        return make_failure(
            format!("ddh_ideal_composed ill-typed in CoreV3: {err}"),
            None,
        );
    }

    let real_steps = match synthesize_real_steps(&bundle.real_game, &bundle.ddh_real_composed) {
        Ok(s) => s,
        Err(err) => {
            return make_failure(
                format!("real equivalence synthesis failed: {err}"),
                None,
            );
        }
    };

    let ideal_steps = match synthesize_ideal_steps(&bundle.ddh_ideal_composed) {
        Ok(s) => s,
        Err(err) => {
            return make_failure(format!("ideal half synthesis failed: {err}"), None);
        }
    };

    let mut cert = ProofCertificateV3 {
        schema_version: CORE_V3_SCHEMA_VERSION,
        theorem_name: thm_report.theorem_name.clone(),
        scheme_name: bundle.scheme_name.clone(),
        notion_name: bundle.notion_name.clone(),
        assumption_name: bundle.assumption_name.clone(),
        reduction_name: bundle.reduction_name.clone(),
        trusted_instance: bundle.trusted_instance.clone(),
        cost_summary: bundle.cost_summary.clone(),
        core_blake3: String::new(),
        real_game: bundle.real_game.clone(),
        ddh_real_composed: bundle.ddh_real_composed.clone(),
        ddh_ideal_composed: bundle.ddh_ideal_composed.clone(),
        real_steps,
        ideal_steps,
    };
    cert.seal_core_blake3();

    let check_result = check_cert_v3(&cert);
    if !check_result.accepted {
        let err_msg = check_result
            .error
            .clone()
            .unwrap_or_else(|| "check_cert_v3 rejected certificate".to_string());
        return make_failure(err_msg, Some(check_result));
    }

    // AUD-KRN-05: Reject broken PKE `decrypt` even when `encrypt`/reduction passed `CoreV3`.
    if let Some(dec_err) = bundle.decrypt_check_error {
        return make_failure(dec_err, None);
    }
    if thm_report.admit_count > 0 {
        return make_failure(
            format!(
                "theorem `{}` contains {} open admit(s) (forbidden at L3)",
                thm_report.theorem_name, thm_report.admit_count
            ),
            None,
        );
    }

    let proved_statement = format!(
        "∀{adv}. Adv_{notion}({scheme}, {adv}) ≤ Adv_{assump}({group}, {red}({adv})); {cost}",
        adv = bundle.adv_name,
        notion = bundle.notion_name,
        scheme = bundle.scheme_name,
        assump = bundle.assumption_base,
        group = bundle.group_name,
        red = bundle.reduction_name,
        cost = bundle.cost_summary,
    );

    let cert_blake3 = cert.core_blake3.clone();
    trusted_base[1] = format!(".oven -> CoreV3 lowering (blake3:{cert_blake3})");

    V3SynthesisOutcome {
        certificate: Some(cert),
        check_result: Some(check_result),
        core_blake3: Some(cert_blake3),
        failure_reason: None,
        advantage_curve: None,
        proved_statement: Some(proved_statement),
        trusted_base,
    }
}

// ============================================================================
// Live Lean 4 V3 Certification (`certify_v3_with_lean`)
// ============================================================================

static TMP_FILE_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempFileGuard(PathBuf);

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// Auto-detect the ProofOven `lean/` workspace root directory.
pub fn find_lean_root() -> Result<PathBuf, String> {
    if let Some(env_root) = std::env::var_os("PROOFO_LEAN_ROOT") {
        let p = PathBuf::from(env_root);
        if runner::validate_lean_root(&p).is_ok() {
            return Ok(p);
        }
    }

    if let Ok(cwd) = std::env::current_dir() {
        let mut dir = Some(cwd.as_path());
        while let Some(cur) = dir {
            let direct = cur.join("lean");
            if runner::validate_lean_root(&direct).is_ok() {
                return Ok(direct);
            }
            if runner::validate_lean_root(cur).is_ok() {
                return Ok(cur.to_path_buf());
            }
            dir = cur.parent();
        }
    }

    let manifest_candidate = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../lean");
    if runner::validate_lean_root(&manifest_candidate).is_ok() {
        return Ok(manifest_candidate);
    }

    Err(
        "could not locate ProofOven `lean/` workspace with lakefile.toml".to_string(),
    )
}

fn make_unique_temp_lean_file(prefix: &str) -> PathBuf {
    let seq = TMP_FILE_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    std::env::temp_dir().join(format!("proofoven_{prefix}_{pid}_{nanos}_{seq}.lean"))
}

/// Execute `lake env lean <tmp.lean>` against `lean_root` and return `(exit_ok, stdout, stderr, elapsed_ms)`.
pub fn run_lake_env_lean_source(
    lean_source: &str,
    lean_root: Option<&Path>,
    tmp_prefix: &str,
) -> Result<(bool, String, String, u128), String> {
    let root = match lean_root {
        Some(p) => {
            runner::validate_lean_root(p)?;
            p.to_path_buf()
        }
        None => find_lean_root()?,
    };
    let lake_bin = runner::find_lake()?;
    let path_env = runner::path_with_lake_dir(&lake_bin);

    let tmp_path = make_unique_temp_lean_file(tmp_prefix);
    std::fs::write(&tmp_path, lean_source).map_err(|e| {
        format!(
            "failed to write temp Lean file {}: {e}",
            tmp_path.display()
        )
    })?;
    let _guard = TempFileGuard(tmp_path.clone());

    let start = Instant::now();
    let output = Command::new(&lake_bin)
        .arg("env")
        .arg("lean")
        .arg(&tmp_path)
        .current_dir(&root)
        .env("PATH", path_env)
        .output()
        .map_err(|e| format!("failed to run `lake env lean`: {e}"))?;
    let elapsed_ms = start.elapsed().as_millis();

    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    Ok((output.status.success(), stdout, stderr, elapsed_ms))
}

/// Certify a `ProofCertificateV3` live with Lean 4 (`ProofOven.Kernel.CoreV3`),
/// checking `cert_valid : checkReductionCertV3 cert = true := by decide`,
/// `security_theorem := checkReductionCertV3_sound cert cert_valid`, and verifying
/// that `#print axioms security_theorem` uses ONLY a subset of `["propext", "Quot.sound"]`.
pub fn certify_v3_with_lean(
    cert: &ProofCertificateV3,
    lean_root: Option<&Path>,
) -> LeanV3CertResult {
    let raw_lean_source = emit_lean_v3_check_module(cert);
    // Lean 4 requires an explicit type signature on `theorem` declarations.
    // Normalize `theorem security_theorem := checkReductionCertV3_sound cert cert_valid`
    // emitted by `emit_lean_v3_check_module` into the explicit universal theorem statement.
    let lean_source = raw_lean_source.replace(
        "theorem security_theorem := checkReductionCertV3_sound cert cert_valid",
        "theorem security_theorem (Γ : CycGroup) (A : CoreAdversary Γ) :\n\
         \x20   evalProg Γ A emptyEnv cert.realGame = evalProg Γ A emptyEnv cert.ddhRealComposed ∧\n\
         \x20   2 * evalProg Γ A emptyEnv cert.ddhIdealComposed = totalOutcomes Γ A cert.ddhIdealComposed :=\n\
         \x20 checkReductionCertV3_sound cert cert_valid Γ A",
    );
    let (exit_ok, stdout, stderr, elapsed_ms) =
        match run_lake_env_lean_source(&lean_source, lean_root, "v3_cert") {
            Ok(res) => res,
            Err(err) => {
                return LeanV3CertResult {
                    accepted: false,
                    elapsed_ms: 0,
                    axioms: Vec::new(),
                    forbidden_axioms: Vec::new(),
                    lean_source,
                    stdout: String::new(),
                    stderr: String::new(),
                    error: Some(err),
                };
            }
        };

    let combined = if stderr.is_empty() {
        stdout.clone()
    } else if stdout.is_empty() {
        stderr.clone()
    } else {
        format!("{stdout}\n{stderr}")
    };

    let (axioms, per_theorem) = runner::parse_printed_axioms(&combined);
    let forbidden_axioms: Vec<String> = axioms
        .iter()
        .filter(|ax| !V3_ALLOWED_AXIOMS.contains(&ax.as_str()))
        .cloned()
        .collect();
    let saw_security_theorem = per_theorem
        .iter()
        .any(|(name, _)| name == "security_theorem" || name.ends_with(".security_theorem"));

    let mut errors = Vec::new();
    if !exit_ok {
        errors.push(format!(
            "Lean 4 kernel rejected CoreV3 certificate (stderr: {}, stdout: {})",
            stderr.trim(),
            stdout.trim()
        ));
    }
    if !forbidden_axioms.is_empty() {
        errors.push(format!(
            "forbidden axioms detected in security_theorem: [{}]",
            forbidden_axioms.join(", ")
        ));
    }
    if exit_ok && !saw_security_theorem {
        errors.push("missing `#print axioms security_theorem` confirmation in Lean output".to_string());
    }

    let accepted = exit_ok && forbidden_axioms.is_empty() && saw_security_theorem;
    LeanV3CertResult {
        accepted,
        elapsed_ms,
        axioms,
        forbidden_axioms,
        lean_source,
        stdout,
        stderr,
        error: if errors.is_empty() {
            None
        } else {
            Some(errors.join("; "))
        },
    }
}
