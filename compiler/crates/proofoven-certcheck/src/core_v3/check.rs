//! Top-level `ProofCertificateV3` verification entry points and trusted-instance validation.

use super::ddh::check_ddh_shared_reduction;
use super::digest::compute_cert_v3_blake3;
use super::steps::{check_equiv_steps_v3, check_ideal_half_v3};
use super::typecheck::{prog_well_typed, validate_prog_limits_v3};
use super::types::{
    CertCheckResultV3, ProofCertificateV3, CORE_V3_SCHEMA_VERSION, MAX_V3_STEPS,
};
use crate::cert::{is_valid_blake3_hex, prescan_strict_json};

/// Validate an optional `trusted_instance` claim against the recognized prime-order
/// cryptographic group registry (`G8`, `Opus RT-2-3`), rejecting composite/weak/unknown groups
/// such as `"Z_15 satisfies PrimeOrderGroup"` or `"Z_2 satisfies PrimeOrderGroup"` even in
/// standalone `check_cert_v3` verification.
pub fn validate_trusted_instance_v3(inst: &str) -> Result<(), String> {
    let trimmed = inst.trim();
    if trimmed.is_empty() {
        return Err("trusted_instance must be non-empty when present".to_string());
    }
    let (raw_group, bound_opt) = if let Some((lhs, rhs)) = trimmed.split_once(" satisfies ") {
        (lhs.trim(), Some(rhs.trim()))
    } else {
        (trimmed, None)
    };
    if let Some(bound) = bound_opt {
        if !matches!(
            bound,
            "PrimeOrderGroup" | "CyclicGroup" | "EllipticCurve" | "PrimeOrderCyclicGroup"
        ) {
            return Err(format!(
                "invalid trusted_instance group bound `{bound}`: expected PrimeOrderGroup"
            ));
        }
    }
    let group_token = if let Some((ns, g)) = raw_group.split_once('.') {
        let ns_lower = ns.trim().to_ascii_lowercase();
        if !matches!(ns_lower.as_str(), "curve" | "group" | "curves" | "groups" | "ec") {
            return Err(format!(
                "unrecognized trusted_instance group namespace `{ns}` in `{inst}`"
            ));
        }
        g.trim()
    } else {
        raw_group
    };
    if group_token.is_empty()
        || !group_token
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
    {
        return Err(format!(
            "malformed trusted_instance group name `{group_token}` in `{inst}`"
        ));
    }
    let norm: String = group_token
        .chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .map(|c| c.to_ascii_lowercase())
        .collect();
    let is_known = matches!(
        norm.as_str(),
        "p192"
            | "nistp192"
            | "secp192r1"
            | "p224"
            | "nistp224"
            | "secp224r1"
            | "p256"
            | "nistp256"
            | "secp256r1"
            | "p384"
            | "nistp384"
            | "secp384r1"
            | "p521"
            | "nistp521"
            | "secp521r1"
            | "secp256k1"
            | "ristretto255"
            | "decaf448"
            | "pallas"
            | "vesta"
            | "starkcurve"
            | "bn254"
    );
    if !is_known {
        return Err(format!(
            "unrecognized or non-prime-order trusted_instance group `{group_token}` in `{inst}`"
        ));
    }
    Ok(())
}

/// Verify a `ProofCertificateV3` end-to-end:
/// - `schema_version == 3`, non-empty metadata fields,
/// - `core_blake3` matches recomputed digest of `(real_game, ddh_real_composed, ddh_ideal_composed)`,
/// - deterministic resource limits on all programs and steps,
/// - syntactic well-typedness of `real_game`, `ddh_real_composed`, and `ddh_ideal_composed`,
/// - `check_equiv_steps_v3(&real_game, &ddh_real_composed, &real_steps)`,
/// - `check_ideal_half_v3(&ddh_ideal_composed, &ideal_steps)`.
pub fn check_cert_v3(cert: &ProofCertificateV3) -> CertCheckResultV3 {
    let computed_digest = compute_cert_v3_blake3(cert);

    if cert.schema_version != CORE_V3_SCHEMA_VERSION {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!(
                "invalid schema_version: expected {}, found {}",
                CORE_V3_SCHEMA_VERSION, cert.schema_version
            ),
        );
    }

    for (field, val) in [
        ("theorem_name", cert.theorem_name.as_str()),
        ("scheme_name", cert.scheme_name.as_str()),
        ("notion_name", cert.notion_name.as_str()),
        ("assumption_name", cert.assumption_name.as_str()),
        ("reduction_name", cert.reduction_name.as_str()),
        ("cost_summary", cert.cost_summary.as_str()),
    ] {
        if val.trim().is_empty() {
            return CertCheckResultV3::reject(
                computed_digest,
                0,
                0,
                format!("certificate field `{}` must be non-empty", field),
            );
        }
    }

    // RT-W1-1: Slice 1 `CoreV3` strictly proves IND-CPA security from a DDH assumption;
    // reject forged notion/assumption metadata claims (such as `"IND_CCA2"`).
    if cert.notion_name != "IND_CPA" {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!(
                "invalid Slice 1 notion_name `{}`: CoreV3 Slice 1 only certifies `IND_CPA`",
                cert.notion_name
            ),
        );
    }
    let assump_upper = cert.assumption_name.to_ascii_uppercase();
    if assump_upper != "DDH" && !assump_upper.starts_with("DDH(") {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!(
                "invalid Slice 1 assumption_name `{}`: CoreV3 Slice 1 only certifies `DDH` reductions",
                cert.assumption_name
            ),
        );
    }

    if let Some(ref inst) = cert.trusted_instance {
        if let Err(err) = validate_trusted_instance_v3(inst) {
            return CertCheckResultV3::reject(computed_digest, 0, 0, err);
        }
    }

    if !is_valid_blake3_hex(&cert.core_blake3) || cert.core_blake3 != computed_digest {
        return CertCheckResultV3::reject(
            computed_digest.clone(),
            0,
            0,
            format!(
                "core_blake3 mismatch: claimed `{}`, computed `{}`",
                cert.core_blake3, computed_digest
            ),
        );
    }

    if let Err(err) = validate_prog_limits_v3("real_game", &cert.real_game)
        .and_then(|_| validate_prog_limits_v3("ddh_real_composed", &cert.ddh_real_composed))
        .and_then(|_| validate_prog_limits_v3("ddh_ideal_composed", &cert.ddh_ideal_composed))
    {
        return CertCheckResultV3::reject(computed_digest, 0, 0, err);
    }

    if cert.real_steps.len() > MAX_V3_STEPS {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!(
                "real_steps length {} exceeds limit {}",
                cert.real_steps.len(),
                MAX_V3_STEPS
            ),
        );
    }
    if cert.ideal_steps.len() > MAX_V3_STEPS {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!(
                "ideal_steps length {} exceeds limit {}",
                cert.ideal_steps.len(),
                MAX_V3_STEPS
            ),
        );
    }

    if let Err(err) = prog_well_typed(&cert.real_game) {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!("real_game ill-typed: {}", err),
        );
    }
    if let Err(err) = prog_well_typed(&cert.ddh_real_composed) {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!("ddh_real_composed ill-typed: {}", err),
        );
    }
    if let Err(err) = prog_well_typed(&cert.ddh_ideal_composed) {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!("ddh_ideal_composed ill-typed: {}", err),
        );
    }

    if !check_ddh_shared_reduction(&cert.ddh_real_composed, &cert.ddh_ideal_composed) {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            "ddh_real_composed and ddh_ideal_composed failed shared DDH reduction link check (check_ddh_shared_reduction)",
        );
    }

    if let Err(err) =
        check_equiv_steps_v3(&cert.real_game, &cert.ddh_real_composed, &cert.real_steps)
    {
        return CertCheckResultV3::reject(
            computed_digest,
            0,
            0,
            format!("real equivalence failed: {}", err),
        );
    }

    if let Err(err) = check_ideal_half_v3(&cert.ddh_ideal_composed, &cert.ideal_steps) {
        return CertCheckResultV3::reject(
            computed_digest,
            cert.real_steps.len(),
            0,
            format!("ideal half failed: {}", err),
        );
    }

    CertCheckResultV3::accept(
        computed_digest,
        cert.real_steps.len(),
        cert.ideal_steps.len(),
    )
}

/// Strictly parse (rejecting duplicate JSON keys, unknown fields, excessive depth/size,
/// and trailing garbage) and verify a `ProofCertificateV3` JSON payload.
pub fn check_cert_v3_json(json: &str) -> CertCheckResultV3 {
    let raw_digest = blake3::hash(json.as_bytes()).to_hex().to_string();

    if let Err(reason) = prescan_strict_json(json) {
        return CertCheckResultV3::reject(
            raw_digest,
            0,
            0,
            format!("strict JSON prescan rejected payload: {}", reason),
        );
    }

    match serde_json::from_str::<ProofCertificateV3>(json) {
        Ok(cert) => check_cert_v3(&cert),
        Err(err) => CertCheckResultV3::reject(
            raw_digest,
            0,
            0,
            format!("malformed ProofCertificateV3 JSON: {}", err),
        ),
    }
}
