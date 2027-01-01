use proofoven_lean_bridge::V3AnyCert;
use std::collections::BTreeSet;

pub(super) fn cert_v1_requires_source_binding(cert: &proofoven_certcheck::ProofCertificateV1) -> bool {
    proofoven_certcheck::has_v1_reduction_hop(cert)
}

pub(super) const V1_UNBOUND_REDUCTION_MSG: &str = "V1 certificate contains Reduction hop(s) whose endpoint traces are not bound to embedded games; pass --source <file.oven> (or emit a V2/V3 certificate) to bind claims to source";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum MixedCertElemKind {
    V3Correct,
    V3,
    V2,
    V1,
}

pub(super) fn classify_cert_element(val: &serde_json::Value) -> Option<MixedCertElemKind> {
    let map = val.as_object()?;
    match map.get("schema_version").and_then(|v| v.as_u64()) {
        Some(3) => {
            if map.get("kind").and_then(|v| v.as_str()) == Some("correctness") {
                Some(MixedCertElemKind::V3Correct)
            } else {
                Some(MixedCertElemKind::V3)
            }
        }
        Some(2) => Some(MixedCertElemKind::V2),
        Some(1) | None => Some(MixedCertElemKind::V1),
        Some(_) => None,
    }
}

/// Detect whether `raw` is a JSON array containing elements from at least two
/// distinct certificate schemas (e.g. `[V3, V1]` emitted by `oven bake --emit-cert`).
pub(super) fn detect_mixed_cert_array(raw: &str) -> bool {
    let Ok(serde_json::Value::Array(items)) = serde_json::from_str::<serde_json::Value>(raw) else {
        return false;
    };
    if items.len() < 2 {
        return false;
    }
    let mut kinds = BTreeSet::new();
    for item in &items {
        let Some(k) = classify_cert_element(item) else {
            return false;
        };
        kinds.insert(k);
    }
    kinds.len() >= 2
}

pub(super) fn check_mixed_v3_metadata(
    idx: usize,
    cert: &V3AnyCert,
    rc: &V3AnyCert,
    mismatches: &mut Vec<String>,
) {
    if rc.kind_label() != cert.kind_label() || rc.theorem_name() != cert.theorem_name() {
        mismatches.push(format!(
            "cert[{idx}] (`{}`): kind/name mismatch against recompiled source (cert={}/{}, recompiled={}/{})",
            cert.theorem_name(),
            cert.kind_label(),
            cert.theorem_name(),
            rc.kind_label(),
            rc.theorem_name()
        ));
    }
    match (cert, rc) {
        (V3AnyCert::IndCpaDdh(c), V3AnyCert::IndCpaDdh(r)) => {
            for (field, cv, rv) in [
                ("scheme_name", c.scheme_name.as_str(), r.scheme_name.as_str()),
                ("notion_name", c.notion_name.as_str(), r.notion_name.as_str()),
                ("assumption_name", c.assumption_name.as_str(), r.assumption_name.as_str()),
                ("reduction_name", c.reduction_name.as_str(), r.reduction_name.as_str()),
                ("cost_summary", c.cost_summary.as_str(), r.cost_summary.as_str()),
            ] {
                if cv != rv {
                    mismatches.push(format!(
                        "cert[{idx}] (`{}`): metadata field `{field}` mismatch (cert=`{cv}`, recompiled=`{rv}`)",
                        cert.theorem_name()
                    ));
                }
            }
            if c.trusted_instance != r.trusted_instance {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): metadata field `trusted_instance` mismatch (cert={:?}, recompiled={:?})",
                    cert.theorem_name(),
                    c.trusted_instance,
                    r.trusted_instance
                ));
            }
        }
        (V3AnyCert::EufCmaMac(c), V3AnyCert::EufCmaMac(r)) => {
            for (field, cv, rv) in [
                ("scheme_name", c.scheme_name.as_str(), r.scheme_name.as_str()),
                ("notion_name", c.notion_name.as_str(), r.notion_name.as_str()),
                ("assumption_name", c.assumption_name.as_str(), r.assumption_name.as_str()),
                ("reduction_name", c.reduction_name.as_str(), r.reduction_name.as_str()),
                ("claimed_guess_num", c.claimed_guess_num.as_str(), r.claimed_guess_num.as_str()),
                ("claimed_guess_den", c.claimed_guess_den.as_str(), r.claimed_guess_den.as_str()),
            ] {
                if cv != rv {
                    mismatches.push(format!(
                        "cert[{idx}] (`{}`): metadata field `{field}` mismatch (cert=`{cv}`, recompiled=`{rv}`)",
                        cert.theorem_name()
                    ));
                }
            }
        }
        (V3AnyCert::Simulation(c), V3AnyCert::Simulation(r)) => {
            for (field, cv, rv) in [
                ("protocol_name", c.protocol_name.as_str(), r.protocol_name.as_str()),
                ("functionality_name", c.functionality_name.as_str(), r.functionality_name.as_str()),
            ] {
                if cv != rv {
                    mismatches.push(format!(
                        "cert[{idx}] (`{}`): metadata field `{field}` mismatch (cert=`{cv}`, recompiled=`{rv}`)",
                        cert.theorem_name()
                    ));
                }
            }
            if c.declared_leakage != r.declared_leakage
                || c.modulus != r.modulus
                || c.total_parties != r.total_parties
                || c.threshold != r.threshold
            {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): simulation parameters mismatch against recompiled source",
                    cert.theorem_name()
                ));
            }
        }
        (V3AnyCert::HybridKemDem(c), V3AnyCert::HybridKemDem(r)) => {
            for (field, cv, rv) in [
                ("theorem_name", c.theorem_name.as_str(), r.theorem_name.as_str()),
                ("scheme_name", c.scheme_name.as_str(), r.scheme_name.as_str()),
                ("notion_name", c.notion_name.as_str(), r.notion_name.as_str()),
                ("kem_param", c.kem_param.as_str(), r.kem_param.as_str()),
                ("dem_param", c.dem_param.as_str(), r.dem_param.as_str()),
            ] {
                if cv != rv {
                    mismatches.push(format!(
                        "cert[{idx}] (`{}`): metadata field `{field}` mismatch (cert=`{cv}`, recompiled=`{rv}`)",
                        cert.theorem_name()
                    ));
                }
            }
            if c.assumptions != r.assumptions
                || c.claimed_kem_coeff != r.claimed_kem_coeff
                || c.claimed_dem_coeff != r.claimed_dem_coeff
            {
                mismatches.push(format!(
                    "cert[{idx}] (`{}`): hybrid KEM-DEM parameters mismatch against recompiled source",
                    cert.theorem_name()
                ));
            }
        }
        _ => {}
    }
}
