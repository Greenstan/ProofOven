use proofoven_certcheck::{ALLOWED_LEAN_AXIOMS, HopEvidence};
use proofoven_ir::TypedIr;
use proofoven_lean_bridge::LeanCertResult;
use proofoven_lean_bridge::emit::derive_module_name;
use proofoven_prover::ProverReport;
use std::collections::BTreeSet;
use super::source_bind_common::canonical_bound;

/// G7: Structurally bind V1 hop `evidence` endpoints against the canonical re-synthesized
/// certificate from `--source` (forbids substituting `0 == 0` / `x == x`, swapping real↔ideal
/// traces, or changing reduction assumptions/factors while allowing any valid kernel-checked
/// rewrite `steps` connecting the exact canonical endpoints).
pub(super) fn bind_hop_evidence_v1(
    cert_idx: usize,
    theorem_name: &str,
    hop_idx: usize,
    ce: &HopEvidence,
    re: &HopEvidence,
    mismatches: &mut Vec<String>,
) {
    match (ce, re) {
        (
            HopEvidence::CryptoExprEquiv {
                lhs: c_lhs,
                rhs: c_rhs,
                ..
            },
            HopEvidence::CryptoExprEquiv {
                lhs: r_lhs,
                rhs: r_rhs,
                ..
            },
        ) => {
            if c_lhs != r_lhs || c_rhs != r_rhs {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: CryptoExprEquiv endpoints mismatch against recompiled source (forged lhs/rhs)"
                ));
            }
        }
        (HopEvidence::Reduction(cr), HopEvidence::Reduction(rr)) => {
            if cr.assumption_name != rr.assumption_name {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Reduction assumption_name mismatch (cert=`{}`, source=`{}`)",
                    cr.assumption_name, rr.assumption_name
                ));
            }
            // RT-GW1-9: Bind `Reduction.adversary_name` so forged/altered adversary names fail closed!
            if cr.adversary_name != rr.adversary_name {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Reduction adversary_name mismatch (cert=`{}`, source=`{}`)",
                    cr.adversary_name, rr.adversary_name
                ));
            }
            if cr.advantage_factor != rr.advantage_factor {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Reduction advantage_factor mismatch (cert={:?}, source={:?})",
                    cr.advantage_factor, rr.advantage_factor
                ));
            }
            if canonical_bound(cr.reduction_loss_term.clone())
                != canonical_bound(rr.reduction_loss_term.clone())
            {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Reduction reduction_loss_term mismatch"
                ));
            }
            match (&cr.real_endpoint_trace, &rr.real_endpoint_trace) {
                (Some(ct), Some(rt)) => {
                    if ct.lhs != rt.lhs || ct.rhs != rt.rhs {
                        mismatches.push(format!(
                            "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Reduction real_endpoint_trace endpoints mismatch against recompiled source"
                        ));
                    }
                }
                (None, None) => {}
                _ => {
                    mismatches.push(format!(
                        "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Reduction real_endpoint_trace presence mismatch against recompiled source"
                    ));
                }
            }
            match (&cr.ideal_endpoint_trace, &rr.ideal_endpoint_trace) {
                (Some(ct), Some(rt)) => {
                    if ct.lhs != rt.lhs || ct.rhs != rt.rhs {
                        mismatches.push(format!(
                            "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Reduction ideal_endpoint_trace endpoints mismatch against recompiled source"
                        ));
                    }
                }
                (None, None) => {}
                _ => {
                    mismatches.push(format!(
                        "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Reduction ideal_endpoint_trace presence mismatch against recompiled source"
                    ));
                }
            }
        }
        (
            HopEvidence::HybridLift {
                count_expr: cc,
                inner: ci,
            },
            HopEvidence::HybridLift {
                count_expr: rc,
                inner: ri,
            },
        ) => {
            if cc != rc {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: HybridLift count_expr mismatch (cert=`{cc}`, source=`{rc}`)"
                ));
            }
            bind_hop_evidence_v1(cert_idx, theorem_name, hop_idx, ci, ri, mismatches);
        }
        (HopEvidence::CaseSplit { branches: cb }, HopEvidence::CaseSplit { branches: rb }) => {
            if cb.len() != rb.len() {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: CaseSplit branch count mismatch (cert={}, source={})",
                    cb.len(),
                    rb.len()
                ));
            } else {
                for (c_br, r_br) in cb.iter().zip(rb.iter()) {
                    bind_hop_evidence_v1(cert_idx, theorem_name, hop_idx, c_br, r_br, mismatches);
                }
            }
        }
        (HopEvidence::BadEvent(c), HopEvidence::BadEvent(r)) => {
            if c != r {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: BadEvent evidence mismatch against recompiled source"
                ));
            }
        }
        (HopEvidence::Statistical(c), HopEvidence::Statistical(r)) => {
            if c != r {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Statistical evidence mismatch against recompiled source"
                ));
            }
        }
        (HopEvidence::QromO2h(c), HopEvidence::QromO2h(r)) => {
            if c != r {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: QromO2h evidence mismatch against recompiled source"
                ));
            }
        }
        (HopEvidence::HCoeff(c), HopEvidence::HCoeff(r)) => {
            if c != r {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: HCoeff evidence mismatch against recompiled source"
                ));
            }
        }
        (HopEvidence::Indiff(c), HopEvidence::Indiff(r)) => {
            if c != r {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Indiff evidence mismatch against recompiled source"
                ));
            }
        }
        (HopEvidence::Agm(c), HopEvidence::Agm(r)) => {
            if c != r {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: Agm evidence mismatch against recompiled source"
                ));
            }
        }
        (HopEvidence::LeanWitness(c), HopEvidence::LeanWitness(r)) => {
            if c.theorem_name != r.theorem_name {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: LeanWitness theorem_name mismatch (cert=`{}`, source=`{}`)",
                    c.theorem_name, r.theorem_name
                ));
            }
            if c.axioms.is_empty()
                || c.axioms
                    .iter()
                    .any(|ax| !ALLOWED_LEAN_AXIOMS.contains(&ax.as_str()))
            {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: LeanWitness has empty or non-standard axioms ({:?})",
                    c.axioms
                ));
            }
        }
        (HopEvidence::LratUnsat { cnf: cc, .. }, HopEvidence::LratUnsat { cnf: rc, .. }) => {
            if cc != rc {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: LratUnsat CNF mismatch against recompiled source"
                ));
            }
        }
        (
            HopEvidence::LegacyRewriteEquiv {
                lhs: cl, rhs: cr, ..
            },
            HopEvidence::LegacyRewriteEquiv {
                lhs: rl, rhs: rr, ..
            },
        ) => {
            if cl != rl || cr != rr {
                mismatches.push(format!(
                    "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: LegacyRewriteEquiv endpoints mismatch against recompiled source"
                ));
            }
        }
        _ => {
            mismatches.push(format!(
                "cert[{cert_idx}] (`{theorem_name}`) hop[{hop_idx}]: evidence variant mismatch against recompiled source"
            ));
        }
    }
}

/// Canonical V1/V2 `protocol_name`, matching `emit_certcheck_v1` and `emit_certcheck_v2` exactly.
pub(super) fn expected_v1_v2_protocol_name(ir: &TypedIr, prover_report: &ProverReport) -> String {
    ir.proto_items
        .first()
        .map(|p| p.name.clone())
        .unwrap_or_else(|| {
            derive_module_name(ir, prover_report)
                .rsplit('.')
                .next()
                .unwrap_or("ProofOvenModule")
                .to_string()
        })
}

/// Validate a certificate's declared `axioms` metadata: non-empty, only allowed Lean kernel
/// axioms, and no duplicates (Opus:RT-2-2).
pub(super) fn check_cert_axioms_metadata(
    idx: usize,
    theorem_name: &str,
    axioms: &[String],
    mismatches: &mut Vec<String>,
) {
    if axioms.is_empty() {
        mismatches.push(format!(
            "cert[{idx}] (`{theorem_name}`): `axioms` list is empty (tampered/missing Lean axiom audit)"
        ));
        return;
    }
    let mut seen = BTreeSet::new();
    for ax in axioms {
        if !ALLOWED_LEAN_AXIOMS.contains(&ax.as_str()) {
            mismatches.push(format!(
                "cert[{idx}] (`{theorem_name}`): forbidden/non-standard axiom `{ax}` in `axioms`"
            ));
        } else if !seen.insert(ax.as_str()) {
            mismatches.push(format!(
                "cert[{idx}] (`{theorem_name}`): duplicate axiom `{ax}` in `axioms`"
            ));
        }
    }
}

/// Verify that every axiom actually printed by Lean `#print axioms` is allowed and declared
/// in the certificate's `axioms` list (Opus:RT-2-2).
pub(super) fn check_v1_v2_lean_axioms_consistency(
    idx: usize,
    theorem_name: &str,
    cert_axioms: &[String],
    lean_res: &LeanCertResult,
    mismatches: &mut Vec<String>,
) {
    for ax in &lean_res.axioms_used {
        if !ALLOWED_LEAN_AXIOMS.contains(&ax.as_str()) {
            mismatches.push(format!(
                "cert[{idx}] (`{theorem_name}`): live Lean `#print axioms` reported forbidden axiom `{ax}`"
            ));
        } else if !cert_axioms.iter().any(|c| c == ax) {
            mismatches.push(format!(
                "cert[{idx}] (`{theorem_name}`): certificate `axioms` {cert_axioms:?} omits `{ax}` reported by live Lean `#print axioms` ({:?})",
                lean_res.axioms_used
            ));
        }
    }
}
