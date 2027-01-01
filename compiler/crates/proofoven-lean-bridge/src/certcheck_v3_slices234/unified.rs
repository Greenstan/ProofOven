use super::common::{find_theorem_decl, find_theorem_scheme_notion};
use super::slice2_mac::{certify_v3_mac_with_lean, synthesize_v3_mac_for_theorem};
use super::slice3_sim::{certify_v3_sim_with_lean, synthesize_v3_sim_for_theorem};
use super::slice4_hybrid::{certify_v3_hybrid_with_lean, synthesize_v3_hybrid_for_theorem};
use super::slice4_hybrid_lower::is_kem_dem_functor_scheme;
use crate::certcheck_v3_bridge::{LeanV3CertResult, V3SynthesisOutcome, V3_ALLOWED_AXIOMS, certify_v3_with_lean, collect_theorem_scope_decls, run_lake_env_lean_source, synthesize_v3_for_theorem};
use crate::runner;
use proofoven_certcheck::core_v3::{ProofCertificateV3, check_cert_v3_json};
use proofoven_certcheck::core_v3_hybrid::{ProofCertificateV3Hybrid, check_hybrid_cert_v3_json};
use proofoven_certcheck::core_v3_mac::{ProofCertificateV3Mac, check_mac_cert_v3_json};
use proofoven_certcheck::core_v3_sim::{ProofCertificateV3Sim, check_sim_cert_v3_json};
use proofoven_ir::TypedIr;
use proofoven_prover::TheoremProofReport;
use proofoven_syntax::Expr;
use serde::{Deserialize, Serialize};
use std::path::Path;

// ============================================================================
// A. Unified V3 Certificate Enum (`V3AnyCert`) & Unified Helpers
// ============================================================================

/// Unified Spec 15 V3 certificate covering Slices 1–4.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(untagged)]
pub enum V3AnyCert {
    IndCpaDdh(ProofCertificateV3),
    EufCmaMac(ProofCertificateV3Mac),
    Simulation(ProofCertificateV3Sim),
    HybridKemDem(ProofCertificateV3Hybrid),
}

impl V3AnyCert {
    /// Return the canonical BLAKE3 digest (`core_blake3` or `sim_blake3`).
    pub fn core_blake3(&self) -> &str {
        match self {
            V3AnyCert::IndCpaDdh(c) => &c.core_blake3,
            V3AnyCert::EufCmaMac(c) => &c.core_blake3,
            V3AnyCert::Simulation(c) => &c.sim_blake3,
            V3AnyCert::HybridKemDem(c) => &c.core_blake3,
        }
    }

    /// Return the theorem (or scheme) name carried by the certificate.
    pub fn theorem_name(&self) -> &str {
        match self {
            V3AnyCert::IndCpaDdh(c) => &c.theorem_name,
            V3AnyCert::EufCmaMac(c) => &c.theorem_name,
            V3AnyCert::Simulation(c) => &c.theorem_name,
            V3AnyCert::HybridKemDem(c) => &c.theorem_name,
        }
    }

    /// Return the stable kind label for this V3 certificate variant.
    pub fn kind_label(&self) -> &'static str {
        match self {
            V3AnyCert::IndCpaDdh(_) => "ind_cpa_ddh",
            V3AnyCert::EufCmaMac(_) => "euf_cma",
            V3AnyCert::Simulation(_) => "simulation",
            V3AnyCert::HybridKemDem(_) => "hybrid_kem_dem",
        }
    }

    /// Serialize this certificate as pretty-printed JSON.
    pub fn to_json_pretty(&self) -> Result<String, String> {
        serde_json::to_string_pretty(self)
            .map_err(|e| format!("failed to serialize V3 certificate: {e}"))
    }

    /// Strictly parse and validate a V3 certificate JSON payload by inspecting its `"kind"` field
    /// and delegating to the corresponding `proofoven-certcheck` strict JSON verifier and
    /// `#[serde(deny_unknown_fields)]` parser.
    pub fn from_json_str(raw: &str) -> Result<Self, String> {
        let val: serde_json::Value = serde_json::from_str(raw)
            .map_err(|e| format!("malformed V3 certificate JSON: {e}"))?;
        let kind = val.get("kind").and_then(|v| v.as_str());

        match kind {
            Some("euf_cma") => {
                let check = check_mac_cert_v3_json(raw);
                if !check.accepted {
                    return Err(check
                        .error
                        .unwrap_or_else(|| "ProofCertificateV3Mac rejected".to_string()));
                }
                let cert: ProofCertificateV3Mac = serde_json::from_str(raw)
                    .map_err(|e| format!("malformed ProofCertificateV3Mac JSON: {e}"))?;
                Ok(V3AnyCert::EufCmaMac(cert))
            }
            Some("simulation") => {
                let check = check_sim_cert_v3_json(raw);
                if !check.accepted {
                    return Err(check
                        .error
                        .unwrap_or_else(|| "ProofCertificateV3Sim rejected".to_string()));
                }
                let cert: ProofCertificateV3Sim = serde_json::from_str(raw)
                    .map_err(|e| format!("malformed ProofCertificateV3Sim JSON: {e}"))?;
                Ok(V3AnyCert::Simulation(cert))
            }
            Some("hybrid_kem_dem") => {
                let check = check_hybrid_cert_v3_json(raw);
                if !check.accepted {
                    return Err(check
                        .error
                        .unwrap_or_else(|| "ProofCertificateV3Hybrid rejected".to_string()));
                }
                let cert: ProofCertificateV3Hybrid = serde_json::from_str(raw)
                    .map_err(|e| format!("malformed ProofCertificateV3Hybrid JSON: {e}"))?;
                Ok(V3AnyCert::HybridKemDem(cert))
            }
            _ => {
                let check = check_cert_v3_json(raw);
                if !check.accepted {
                    return Err(check
                        .error
                        .unwrap_or_else(|| "ProofCertificateV3 rejected".to_string()));
                }
                let cert: ProofCertificateV3 = serde_json::from_str(raw)
                    .map_err(|e| format!("malformed ProofCertificateV3 JSON: {e}"))?;
                Ok(V3AnyCert::IndCpaDdh(cert))
            }
        }
    }
}

/// Unified synthesis + Rust certcheck outcome across all Spec 15 V3 slices (Slices 1–4).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct V3AnySynthesisOutcome {
    pub certificate: Option<V3AnyCert>,
    pub rust_accepted: bool,
    pub failure_reason: Option<String>,
    pub core_blake3: Option<String>,
    pub proved_statement: Option<String>,
    pub trusted_base: Vec<String>,
    pub counterexample_summary: Option<String>,
    pub slice1_outcome: Option<V3SynthesisOutcome>,
}

/// Returns `true` when `thm` targets any Spec 15 V3 semantic kernel (Slices 1–4).
pub fn theorem_targets_v3(thm: &TheoremProofReport) -> bool {
    thm.scheme_notion_claim.is_some() || thm.sim_claim.is_some()
}

/// Dispatch `.oven -> CoreV3` lowering and Rust `proofoven-certcheck` verification
/// across Slices 1–4 for `thm`.
pub fn synthesize_any_v3_for_theorem(
    ir: &TypedIr,
    thm: &TheoremProofReport,
) -> V3AnySynthesisOutcome {
    if thm.sim_claim.is_some() {
        return synthesize_v3_sim_for_theorem(ir, thm);
    }
    if let Some(claim) = &thm.scheme_notion_claim {
        if claim.is_hybrid_kem_dem {
            return synthesize_v3_hybrid_for_theorem(ir, thm);
        }
        if claim.notion_name == "EUF_CMA" {
            return synthesize_v3_mac_for_theorem(ir, thm);
        }
    } else {
        // Fallback AST dispatch when prover rejected a mutant theorem before setting claim metadata.
        let decls = collect_theorem_scope_decls(&ir.ast.items, &thm.theorem_name);
        if find_theorem_decl(&decls, &thm.theorem_name)
            .and_then(|(_, h, _, _)| h.claim.as_ref())
            .is_some_and(|c| matches!(c.node, Expr::Realizes { .. }))
        {
            return synthesize_v3_sim_for_theorem(ir, thm);
        }
        if let Some((sname, nname)) = find_theorem_scheme_notion(&decls, &thm.theorem_name) {
            if is_kem_dem_functor_scheme(&decls, &sname) {
                return synthesize_v3_hybrid_for_theorem(ir, thm);
            }
            if nname == "EUF_CMA" {
                return synthesize_v3_mac_for_theorem(ir, thm);
            }
        }
    }

    let s1 = synthesize_v3_for_theorem(ir, thm);
    let rust_accepted = s1.certificate.is_some()
        && s1.check_result.as_ref().is_some_and(|r| r.accepted);
    let counterexample_summary = s1.advantage_curve.as_ref().map(|curve| {
        let pts: Vec<String> = curve
            .points
            .iter()
            .map(|p| format!("q={}: adv={:.4}", p.q, p.advantage))
            .collect();
        format!("finite IND-CPA advantage curve: {}", pts.join(", "))
    });
    V3AnySynthesisOutcome {
        certificate: s1.certificate.clone().map(V3AnyCert::IndCpaDdh),
        rust_accepted,
        failure_reason: s1.failure_reason.clone(),
        core_blake3: s1.core_blake3.clone(),
        proved_statement: s1.proved_statement.clone(),
        trusted_base: s1.trusted_base.clone(),
        counterexample_summary,
        slice1_outcome: Some(s1),
    }
}

/// Certify any `V3AnyCert` live with Lean 4 (`lake env lean` + strict
/// `#print axioms` whitelist `["propext", "Quot.sound"]`).
pub fn certify_any_v3_with_lean(
    cert: &V3AnyCert,
    lean_root: Option<&Path>,
) -> LeanV3CertResult {
    match cert {
        V3AnyCert::IndCpaDdh(c) => certify_v3_with_lean(c, lean_root),
        V3AnyCert::EufCmaMac(c) => certify_v3_mac_with_lean(c, lean_root),
        V3AnyCert::Simulation(c) => certify_v3_sim_with_lean(c, lean_root),
        V3AnyCert::HybridKemDem(c) => certify_v3_hybrid_with_lean(c, lean_root),
    }
}

/// Shared live Lean 4 execution & strict `["propext", "Quot.sound"]` axiom audit helper.
pub(crate) fn run_and_audit_lean_v3(
    lean_source: String,
    lean_root: Option<&Path>,
    tmp_prefix: &str,
    expected_theorem: &str,
) -> LeanV3CertResult {
    let (exit_ok, stdout, stderr, elapsed_ms) =
        match run_lake_env_lean_source(&lean_source, lean_root, tmp_prefix) {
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
    let suffix = format!(".{expected_theorem}");
    let saw_theorem = per_theorem
        .iter()
        .any(|(name, _)| name == expected_theorem || name.ends_with(&suffix));

    let mut errors = Vec::new();
    if !exit_ok {
        errors.push(format!(
            "Lean 4 kernel rejected V3 certificate (stderr: {}, stdout: {})",
            stderr.trim(),
            stdout.trim()
        ));
    }
    if !forbidden_axioms.is_empty() {
        errors.push(format!(
            "forbidden axioms detected in {expected_theorem}: [{}]",
            forbidden_axioms.join(", ")
        ));
    }
    if exit_ok && !saw_theorem {
        errors.push(format!(
            "missing `#print axioms {expected_theorem}` confirmation in Lean output"
        ));
    }

    let accepted = exit_ok && forbidden_axioms.is_empty() && saw_theorem;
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
