//! Top-level `ProofCertificateV3Sim` verification entry points.

use super::reduction::{
    check_corruption_coverage, check_sim_step_v3, sim_is_isolated, validate_sim_expr_limits,
    validate_sim_step_limits,
};
use super::types::{
    compute_sim_v3_blake3, CertCheckResultV3Sim, ProofCertificateV3Sim, SimStepV3, SIM_V3_KIND,
    SIM_V3_SCHEMA_VERSION,
};
use crate::cert::{is_valid_blake3_hex, prescan_strict_json};

/// Single-mask `ShamirLinearMask` only proves single-share uniformity, so it is sound
/// only when `threshold == 1` and `corrupted_parties == [party_idx]` (`RT-W14-16`).
/// Mirrors `CoreV3Sim.shamirStepBindingOk` 1-to-1.
fn shamir_step_binding_ok(
    threshold: u64,
    corrupted_parties: &[u64],
    step: &SimStepV3,
) -> Result<(), String> {
    match step {
        SimStepV3::OtpUniformMask { .. } => Ok(()),
        SimStepV3::ShamirLinearMask { party_idx, .. } => {
            if threshold != 1 || corrupted_parties != [*party_idx] {
                return Err(format!(
                    "single-mask ShamirLinearMask requires threshold == 1 and corrupted_parties == [{}], found threshold={} and corrupted_parties={:?}",
                    party_idx, threshold, corrupted_parties
                ));
            }
            Ok(())
        }
        SimStepV3::PairLeft { step: inner } | SimStepV3::PairRight { step: inner } => {
            shamir_step_binding_ok(threshold, corrupted_parties, inner)
        }
    }
}

/// Independently verify a `ProofCertificateV3Sim`, mirroring `CoreV3Sim.checkSimCertV3`
/// plus BLAKE3 digest binding and DoS resource limits.
pub fn check_sim_cert_v3(cert: &ProofCertificateV3Sim) -> CertCheckResultV3Sim {
    let computed_digest = compute_sim_v3_blake3(cert);

    if cert.schema_version != SIM_V3_SCHEMA_VERSION {
        return CertCheckResultV3Sim::reject(
            computed_digest,
            0,
            format!(
                "invalid schema_version {}: expected {}",
                cert.schema_version, SIM_V3_SCHEMA_VERSION
            ),
        );
    }

    if cert.kind != SIM_V3_KIND {
        return CertCheckResultV3Sim::reject(
            computed_digest,
            0,
            format!(
                "invalid certificate kind `{}`: expected `{}`",
                cert.kind, SIM_V3_KIND
            ),
        );
    }

    for (field, val) in [
        ("theorem_name", cert.theorem_name.as_str()),
        ("protocol_name", cert.protocol_name.as_str()),
        ("functionality_name", cert.functionality_name.as_str()),
    ] {
        if val.trim().is_empty() {
            return CertCheckResultV3Sim::reject(
                computed_digest,
                0,
                format!("certificate field `{}` must be non-empty", field),
            );
        }
    }

    if !is_valid_blake3_hex(&cert.sim_blake3) || cert.sim_blake3 != computed_digest {
        return CertCheckResultV3Sim::reject(
            computed_digest.clone(),
            0,
            format!(
                "sim_blake3 mismatch: claimed `{}`, computed `{}`",
                cert.sim_blake3, computed_digest
            ),
        );
    }

    if cert.modulus < 2 {
        return CertCheckResultV3Sim::reject(computed_digest, 0, "modulus must be >= 2");
    }

    if let Err(err) = check_corruption_coverage(cert.total_parties, cert.threshold, &cert.cases) {
        return CertCheckResultV3Sim::reject(computed_digest, 0, err);
    }

    for (idx, c) in cert.cases.iter().enumerate() {
        if c.case_name.trim().is_empty() {
            return CertCheckResultV3Sim::reject(
                computed_digest,
                idx,
                format!("case {} has empty case_name", idx),
            );
        }
        if c.real_sample_var.trim().is_empty() || c.sim_sample_var.trim().is_empty() {
            return CertCheckResultV3Sim::reject(
                computed_digest,
                idx,
                format!("case `{}` has empty sample variable name", c.case_name),
            );
        }
        if let Err(err) = validate_sim_expr_limits(&c.real_view)
            .and_then(|_| validate_sim_expr_limits(&c.sim_view))
            .and_then(|_| validate_sim_step_limits(&c.step))
        {
            return CertCheckResultV3Sim::reject(
                computed_digest,
                idx,
                format!("case `{}` resource limit exceeded: {}", c.case_name, err),
            );
        }
        if !sim_is_isolated(&cert.declared_leakage, &c.sim_view) {
            return CertCheckResultV3Sim::reject(
                computed_digest,
                idx,
                format!(
                    "case `{}` simulator view violates isolation (references honest input, undeclared leakage, or wrongSimOp)",
                    c.case_name
                ),
            );
        }
        if let Err(err) = shamir_step_binding_ok(cert.threshold, &c.corrupted_parties, &c.step) {
            return CertCheckResultV3Sim::reject(
                computed_digest,
                idx,
                format!("case `{}` invalid Shamir step binding: {}", c.case_name, err),
            );
        }
        if let Err(err) = check_sim_step_v3(
            cert.modulus,
            &c.real_sample_var,
            &c.sim_sample_var,
            &c.real_view,
            &c.sim_view,
            &c.step,
        ) {
            return CertCheckResultV3Sim::reject(
                computed_digest,
                idx,
                format!("case `{}` simulation step failed: {}", c.case_name, err),
            );
        }
    }

    CertCheckResultV3Sim::accept(computed_digest, cert.cases.len())
}

/// Strictly parse (rejecting duplicate JSON keys, unknown fields, excessive depth/size,
/// and trailing garbage) and verify a `ProofCertificateV3Sim` JSON payload.
pub fn check_sim_cert_v3_json(json: &str) -> CertCheckResultV3Sim {
    let raw_digest = blake3::hash(json.as_bytes()).to_hex().to_string();

    if let Err(reason) = prescan_strict_json(json) {
        return CertCheckResultV3Sim::reject(
            raw_digest,
            0,
            format!("strict JSON prescan rejected payload: {}", reason),
        );
    }

    match serde_json::from_str::<ProofCertificateV3Sim>(json) {
        Ok(cert) => check_sim_cert_v3(&cert),
        Err(err) => CertCheckResultV3Sim::reject(
            raw_digest,
            0,
            format!("malformed ProofCertificateV3Sim JSON: {}", err),
        ),
    }
}
