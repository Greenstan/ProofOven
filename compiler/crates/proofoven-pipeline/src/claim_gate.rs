//! Claim-gated filtering of Stage 2 cryptanalysis witnesses.

use crate::claim_types::{canonical_notion_key, ClaimSet, ExtractedClaim};
use crate::diags::{
    combine_verdict, fold_error_verdict, reconcile_horizon_label, strip_witness_error_diags,
};
use proofoven_cryptanalysis::{
    witness_refutes_claim, AccessModel, AnalysisReport, AttackWitness,
};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, Severity};
use std::collections::BTreeSet;

const KEY_RECOVERY_REFUTED_NOTIONS: &[&str] = &[
    "IND_EAV",
    "EAV",
    "OT_IND",
    "IND_OT",
    "IND_OT_CPA",
    "IND_CPA",
    "SYM_IND_CPA",
    "IND_CCA",
    "IND_CCA2",
    "OW_CPA",
    "KEM_IND_CPA",
    "KEM_IND_CCA",
    "PRF",
    "PRP",
    "SPRP",
    "EUF_CMA",
    "SUF_CMA",
    "INT_CTXT",
    "INT_PTXT",
    "AEAD",
    "AE",
];

const CPA_DISTINGUISHER_REFUTED_NOTIONS: &[&str] = &[
    "IND_CPA",
    "SYM_IND_CPA",
    "IND_CCA",
    "IND_CCA2",
    "KEM_IND_CPA",
    "KEM_IND_CCA",
    "PRF",
    "PRP",
    "SPRP",
];

const CCA_DISTINGUISHER_REFUTED_NOTIONS: &[&str] = &[
    "SPRP",
    "PRP_CCA",
    "PRP_CCA2",
    "SYM_IND_CCA",
    "IND_CCA",
    "IND_CCA2",
    "KEM_IND_CCA",
];

pub fn is_protocol_reduction_or_legacy_witness(w: &AttackWitness) -> bool {
    w.attack_id.starts_with("PROTO-")
        || w.attack_id.starts_with("SYM-")
        || w.attack_id == "NONCE-REUSE"
        || w.attack_id.starts_with("RED-")
        || w.attack_id.starts_with("LEG-")
        || w.attack_id.starts_with("ZK-")
        || w.attack_id.starts_with("ROS-")
        || w.attack_id.starts_with("PLG-")
        || matches!(
            w.attack_class.as_str(),
            "ReductionCounterexample"
                | "SymbolicProtocolAttack"
                | "BrokenPrimitive"
                | "WeakLegacyPrimitive"
                | "Replay"
                | "NonceReuse"
                | "UserPluginFinding"
                | "ZkOverConstrainedUnsat"
                | "ZkUnderConstrained"
                | "ZkCircuitDefect"
        )
}

pub fn scope_matches_ident(targets: &BTreeSet<String>, ident: &str) -> bool {
    if targets.contains(ident) {
        return true;
    }
    let leaf = ident.rsplit('.').next().unwrap_or(ident);
    let targets_have_qualified_for_leaf = targets
        .iter()
        .any(|t| t.contains('.') && t.rsplit('.').next() == Some(leaf));
    if ident.contains('.') {
        if targets_have_qualified_for_leaf {
            return false;
        }
        return targets.contains(leaf);
    }
    if targets_have_qualified_for_leaf {
        return false;
    }
    targets.contains(leaf)
}

/// Extract the qualified scheme owner from a scheme-dispatched witness summary
/// (e.g. `Target scheme: `AES_ECB`` or `(scheme `Mod.F3`, kind BlockCipher)`).
pub fn witness_scheme_owner(w: &AttackWitness) -> Option<String> {
    for marker in ["Target scheme: `", "scheme `"] {
        if let Some(i) = w.summary.find(marker) {
            let rest = &w.summary[i + marker.len()..];
            if let Some(j) = rest.find('`') {
                let name = rest[..j].trim();
                if !name.is_empty() {
                    return Some(name.to_string());
                }
            }
        }
    }
    None
}

pub fn claim_scopes_witness(claim: &ExtractedClaim, w: &AttackWitness) -> bool {
    let Some(ref targets) = claim.scoped_targets else {
        return true;
    };
    if let Some(owner) = witness_scheme_owner(w) {
        if scope_matches_ident(targets, &owner) {
            return true;
        }
        return false;
    }
    if scope_matches_ident(targets, &w.target_name) {
        return true;
    }
    if w.attack_id == "BRK-21-CCA" {
        let mut rest = w.summary.as_str();
        while let Some(i) = rest.find('`') {
            rest = &rest[i + 1..];
            if let Some(j) = rest.find('`') {
                let ident = &rest[..j];
                if scope_matches_ident(targets, ident) {
                    return true;
                }
                rest = &rest[j + 1..];
            } else {
                break;
            }
        }
    }
    false
}

pub fn format_unclaimed_witness_warning(
    w: &AttackWitness,
    file_path: &str,
) -> DiagnosticEnvelope {
    let goal_str = w
        .goal
        .map(|g| g.to_string())
        .unwrap_or_else(|| w.attack_class.clone());
    let access_str = w
        .access_model
        .map(|a| a.to_string())
        .unwrap_or_else(|| "Unspecified".to_string());
    let queries_str = w
        .queries
        .map(|q| q.to_string())
        .unwrap_or_else(|| "n/a".to_string());
    let adv_str = w
        .observed_advantage
        .map(|a| format!("{a:.4}"))
        .unwrap_or_else(|| "n/a".to_string());
    let msg = format!(
        "Unclaimed attack witness [{}] on `{}` (goal={goal_str}, access={access_str}, queries={queries_str}, observed_advantage={adv_str}): {}. Run 'oven attack {file_path}' to inspect full cryptanalysis witnesses, or declare a `theorem` security claim (for example `claim: S is IND_CPA`) or a `protocol` with security headers to bake against a notion.",
        w.attack_id, w.target_name, w.summary
    );
    let mut d =
        DiagnosticEnvelope::warning("W_UNCLAIMED_ATTACK_FOUND", w.diagnostic.primary_span, msg);
    d.witness_artifact = Some(w.attack_id.clone());
    d
}

fn explicit_notion_witness_refutes(
    w: &AttackWitness,
    notion: &str,
    claimed_bound: Option<f64>,
) -> Option<bool> {
    let observed = w.observed_advantage?;
    if !observed.is_finite() || observed <= 0.0 {
        return Some(false);
    }
    if matches!(w.access_model, None | Some(AccessModel::StaticAudit)) {
        return Some(false);
    }
    if let Some(bound) = claimed_bound
        && (!bound.is_finite() || bound < 0.0 || observed <= bound + bound.abs() * 1e-9)
    {
        return Some(false);
    }
    let key = canonical_notion_key(notion);
    let refuted = match w.attack_id.as_str() {
        "BRK-19" | "BRK-20" | "BRK-22" | "BRK-23" | "BRK-24" => KEY_RECOVERY_REFUTED_NOTIONS,
        "BRK-21" | "BRK-ECB" | "BRK-25" => CPA_DISTINGUISHER_REFUTED_NOTIONS,
        "BRK-21-CCA" => CCA_DISTINGUISHER_REFUTED_NOTIONS,
        _ => return None,
    };
    Some(refuted.iter().any(|n| *n == key))
}

fn claim_is_refuted_by_witness(claim: &ExtractedClaim, w: &AttackWitness) -> bool {
    if let Some(ref notion) = claim.notion
        && let Some(refuted) = explicit_notion_witness_refutes(w, notion, claim.numeric_bound)
    {
        if !refuted {
            return false;
        }
        return witness_refutes_claim(w, &claim.claim_text, &claim.threat_text, claim.numeric_bound);
    }
    witness_refutes_claim(w, &claim.claim_text, &claim.threat_text, claim.numeric_bound)
}

/// Filter Stage 2 `analysis.witnesses` against the file's declared security claims.
pub fn gate_analysis_against_claims(
    claims: &ClaimSet,
    file_path: &str,
    analysis: &mut AnalysisReport,
) {
    let original_witnesses = std::mem::take(&mut analysis.witnesses);
    let mut kept_witnesses = Vec::new();
    let mut dropped_witnesses = Vec::new();
    let mut extra_warnings = Vec::new();

    for mut w in original_witnesses {
        if is_protocol_reduction_or_legacy_witness(&w) {
            kept_witnesses.push(w);
            continue;
        }

        let in_scope_claims: Vec<&ExtractedClaim> = claims
            .claims
            .iter()
            .filter(|c| claim_scopes_witness(c, &w))
            .collect();

        if in_scope_claims.is_empty() {
            extra_warnings.push(format_unclaimed_witness_warning(&w, file_path));
            dropped_witnesses.push(w);
            continue;
        }

        if let Some(matched) = in_scope_claims
            .iter()
            .find(|c| claim_is_refuted_by_witness(c, &w))
        {
            w.claimed_bound = matched.numeric_bound;
            kept_witnesses.push(w);
        } else {
            let goal_str = w
                .goal
                .map(|g| g.to_string())
                .unwrap_or_else(|| w.attack_class.clone());
            let access_str = w
                .access_model
                .map(|a| a.to_string())
                .unwrap_or_else(|| "Unspecified".to_string());
            let queries_str = w
                .queries
                .map(|q| q.to_string())
                .unwrap_or_else(|| "n/a".to_string());
            let claim_names: Vec<String> = in_scope_claims
                .iter()
                .map(|c| {
                    if c.threat_text.is_empty() {
                        format!("{} `{}`", c.kind, c.name)
                    } else {
                        format!("{} `{}` (threat: {})", c.kind, c.name, c.threat_text)
                    }
                })
                .collect();
            let msg = format!(
                "Attack witness [{}] on `{}` (goal={goal_str}, access={access_str}, queries={queries_str}) lies outside the stated threat model of [{}] and does not refute the declared claim(s): {}",
                w.attack_id,
                w.target_name,
                claim_names.join("; "),
                w.summary
            );
            let mut d = DiagnosticEnvelope::warning(
                "W_ATTACK_OUTSIDE_THREAT_MODEL",
                w.diagnostic.primary_span,
                msg,
            );
            d.witness_artifact = Some(w.attack_id.clone());
            extra_warnings.push(d);
            dropped_witnesses.push(w);
        }
    }

    strip_witness_error_diags(&mut analysis.diagnostics, &dropped_witnesses);
    analysis.diagnostics.extend(extra_warnings);
    analysis.witnesses = kept_witnesses;

    let mut recomputed = if analysis.verdict == OvenVerdict::ParBaked {
        OvenVerdict::ParBaked
    } else {
        OvenVerdict::Baked
    };
    for w in &analysis.witnesses {
        recomputed = combine_verdict(recomputed, w.diagnostic.verdict_impact);
    }
    recomputed = fold_error_verdict(recomputed, &analysis.diagnostics);
    analysis.verdict = recomputed;
    let has_inconc = analysis
        .diagnostics
        .iter()
        .any(|d| d.code == "W_ATTACK_INCONCLUSIVE");
    let has_findings = !analysis.witnesses.is_empty()
        || analysis
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error);
    reconcile_horizon_label(
        &mut analysis.horizon,
        analysis.verdict,
        has_inconc,
        has_findings,
    );
}
