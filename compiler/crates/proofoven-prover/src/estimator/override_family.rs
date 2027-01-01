use std::collections::BTreeMap;

use proofoven_ir::assumptions::{lookup_assumption_meta, AssumptionClass};

use super::lookup::{normalize_ident_key, parse_assumption_parts};
use super::types::key_norm;

pub(super) fn lookup_estimator_override<'a>(
    name: &str,
    estimators: &'a BTreeMap<String, String>,
) -> Option<&'a str> {
    if estimators.is_empty() {
        return None;
    }
    if let Some(v) = estimators.get(name) {
        return Some(v.as_str());
    }
    let name_key = normalize_ident_key(name);
    for (k, v) in estimators {
        if normalize_ident_key(k) == name_key {
            return Some(v.as_str());
        }
    }
    // AUD-EST-3: only fall back to base-name matching when the override key has no arguments,
    // so `DDH(P256)` never matches `DDH(P384)` and `DDH(P384)` never matches bare `DDH`.
    let name_base = normalize_ident_key(parse_assumption_parts(name).0.as_str());
    for (k, v) in estimators {
        let (k_base_raw, k_args) = parse_assumption_parts(k);
        if k_args.is_empty() && normalize_ident_key(&k_base_raw) == name_base {
            return Some(v.as_str());
        }
    }
    None
}

pub(super) fn parse_directive_args(raw_args: &str) -> (BTreeMap<String, String>, Vec<String>) {
    let mut kv = BTreeMap::new();
    let mut pos = Vec::new();
    for item in raw_args.split(',') {
        let trimmed = item.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some((k, v)) = trimmed.split_once('=').or_else(|| trimmed.split_once(':')) {
            kv.insert(key_norm(k.trim()), v.trim().to_string());
        } else {
            pos.push(trimmed.to_string());
        }
    }
    (kv, pos)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum EstimatorDirectiveFamily {
    Lattice,
    GroupDlog,
    FactoringRsa,
    Symmetric,
    Other,
}

pub(super) fn classify_estimator_directive_family(est_spec: &str) -> EstimatorDirectiveFamily {
    let trimmed = est_spec.trim();
    if trimmed.is_empty() {
        return EstimatorDirectiveFamily::Other;
    }
    let head_raw = trimmed.split('(').next().unwrap_or(trimmed);
    let head_norm = key_norm(head_raw);
    if matches!(
        head_norm.as_str(),
        "coresvp"
            | "bkz"
            | "lattice"
            | "lwe"
            | "mlwe"
            | "rlwe"
            | "sis"
            | "msis"
            | "ringsis"
            | "mlkem512"
            | "mlkem768"
            | "mlkem1024"
            | "kyber512"
            | "kyber768"
            | "kyber1024"
            | "mldsa44"
            | "mldsa65"
            | "mldsa87"
            | "dilithium2"
            | "dilithium3"
            | "dilithium5"
            | "lwe128"
            | "lwe192"
            | "lwe256"
            | "falcon"
            | "ntru"
    ) || head_norm.starts_with("bkz")
        || head_norm.starts_with("coresvp")
        || head_norm.starts_with("mlkem")
        || head_norm.starts_with("mldsa")
        || head_norm.starts_with("kyber")
        || head_norm.starts_with("dilithium")
        || head_norm.starts_with("lwe")
    {
        EstimatorDirectiveFamily::Lattice
    } else if matches!(
        head_norm.as_str(),
        "pollardrho" | "ecdlp" | "dlog" | "ggm" | "tnfs"
    ) {
        EstimatorDirectiveFamily::GroupDlog
    } else if matches!(head_norm.as_str(), "gnfs" | "rsa" | "factoring") {
        EstimatorDirectiveFamily::FactoringRsa
    } else if matches!(
        head_norm.as_str(),
        "grover"
            | "symmetric"
            | "sym"
            | "aes256"
            | "aes192"
            | "aes128"
            | "chacha20"
            | "3des"
            | "tdes"
            | "des"
    ) {
        EstimatorDirectiveFamily::Symmetric
    } else {
        EstimatorDirectiveFamily::Other
    }
}

/// Cross-check a `refine ... estimators:` entry (`assump_name = est_spec`) for family
/// compatibility. Returns `Some(reason)` when a catalogued cryptographic assumption is
/// paired with an estimator from an incompatible mathematical family.
pub fn check_estimator_family_mismatch(assump_name: &str, est_spec: &str) -> Option<String> {
    let est_fam = classify_estimator_directive_family(est_spec);
    if matches!(est_fam, EstimatorDirectiveFamily::Other) {
        return None;
    }
    let Some(meta) = lookup_assumption_meta(assump_name) else {
        return None;
    };
    match meta.class {
        AssumptionClass::LatticeLwe | AssumptionClass::LatticeSis => {
            if matches!(
                est_fam,
                EstimatorDirectiveFamily::GroupDlog
                    | EstimatorDirectiveFamily::FactoringRsa
                    | EstimatorDirectiveFamily::Symmetric
            ) {
                return Some(format!(
                    "lattice assumption '{assump_name}' cannot use incompatible estimator '{est_spec}' (expected CoreSVP / LWE / SIS / BKZ)"
                ));
            }
        }
        AssumptionClass::GroupDlog => {
            if matches!(
                est_fam,
                EstimatorDirectiveFamily::Lattice
                    | EstimatorDirectiveFamily::FactoringRsa
                    | EstimatorDirectiveFamily::Symmetric
            ) {
                return Some(format!(
                    "group/discrete-log assumption '{assump_name}' cannot use incompatible estimator '{est_spec}' (expected PollardRho / ECDLP)"
                ));
            }
        }
        AssumptionClass::FactoringRsa => {
            if matches!(
                est_fam,
                EstimatorDirectiveFamily::Lattice
                    | EstimatorDirectiveFamily::GroupDlog
                    | EstimatorDirectiveFamily::Symmetric
            ) {
                return Some(format!(
                    "factoring/RSA assumption '{assump_name}' cannot use incompatible estimator '{est_spec}' (expected GNFS)"
                ));
            }
        }
        AssumptionClass::Symmetric | AssumptionClass::QuantumPhysical => {
            if !matches!(est_fam, EstimatorDirectiveFamily::Symmetric) {
                return Some(format!(
                    "symmetric assumption '{assump_name}' cannot use incompatible estimator '{est_spec}' (expected Grover / Symmetric)"
                ));
            }
        }
    }
    None
}

