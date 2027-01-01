use proofoven_ir::assumptions::{lookup_assumption_meta, AssumptionClass};

use super::lookup::parse_assumption_parts;
use super::primitives::curve_order_bits;
use super::types::RefineProfile;

pub(super) fn build_suggestions(
    bottleneck: &str,
    direct: f64,
    provable: f64,
    gap: f64,
    target: f64,
    is_quantum: bool,
    profile: &RefineProfile,
) -> Vec<String> {
    let mut tips = Vec::new();
    let meta = lookup_assumption_meta(bottleneck);
    let is_shor = meta.is_some_and(|m| m.shor_broken);

    if is_quantum && is_shor {
        tips.push(format!(
            "Assumption '{bottleneck}' is broken by Shor's algorithm under a quantum adversary; replace with post-quantum lattice/hash primitives (MLWE / LatticeTLP / ML-KEM / ML-DSA)."
        ));
        return tips;
    }

    match meta.map(|m| m.class) {
        Some(AssumptionClass::FactoringRsa) => {
            let cur = profile.rsa_bits.unwrap_or(1024.0);
            let rec = if target + gap <= 128.0 {
                3072
            } else if target + gap <= 145.0 {
                4096
            } else if target + gap <= 192.0 {
                7680
            } else {
                15360
            };
            tips.push(format!(
                "Increase RSA modulus {cur:.0} -> {rec} bits to achieve >= {target:.0}-bit provable security."
            ));
        }
        Some(AssumptionClass::GroupDlog) => {
            let cur = profile
                .group_param
                .clone()
                .unwrap_or_else(|| "current curve".to_string());
            let needed_group = (target + gap) * 2.0;
            let next_curve = if needed_group <= 256.0 {
                "P-256"
            } else if needed_group <= 384.0 {
                "P-384"
            } else {
                "P-521"
            };
            let group_bits = profile.group_param.as_deref().and_then(curve_order_bits);
            let cur_bits = curve_order_bits(&cur);
            if group_bits.is_some_and(|b| b <= 192.0) || cur_bits.is_some_and(|b| b <= 192.0) {
                tips.push(format!("Upgrade curve P-192 -> {next_curve} to clear {target:.0}-bit target (current provable: {provable:.1} b)."));
            } else {
                tips.push(format!(
                    "Use a group with prime order >= {needed_group:.0} bits or tighten the reduction (current {cur} gives {provable:.1} b < {target:.0} b with {gap:.1} b loss; consider {next_curve})."
                ));
            }
        }
        Some(AssumptionClass::LatticeLwe) => {
            let k = profile.param_k.unwrap_or(3);
            tips.push(format!(
                "Increase MLWE/LWE module rank k = {k} -> {} (or lattice dimension n) to reach >= {target:.0}-bit Core-SVP security.",
                k + 1
            ));
        }
        Some(AssumptionClass::LatticeSis) => {
            let k = profile.param_k.unwrap_or(4);
            tips.push(format!(
                "Increase SIS/MSIS module rank k = {k} -> {} (or tighten norm bound beta_sis) to reach >= {target:.0}-bit Core-SVP security.",
                k + 2
            ));
        }
        _ if bottleneck.starts_with("Birthday/") || bottleneck.starts_with("LinearStat/") => {
            let req = (target
                + 2.0
                    * profile
                        .q_h
                        .unwrap_or(1.0)
                        .max(profile.delta.unwrap_or(1.0))
                        .log2())
            .ceil() as u32;
            tips.push(format!(
                "Increase hash/security parameter lambda to >= {req} bits to overcome statistical loss."
            ));
        }
        _ if direct < 1e-6 => {
            let base = parse_assumption_parts(bottleneck).0;
            tips.push(format!(
                "Assumption '{bottleneck}' is unmodeled; declare `assumption {base}:` with a concrete estimator or use a standard assumption from `std.assump.*`."
            ));
        }
        _ => {
            tips.push(format!(
                "Strengthen '{bottleneck}' parameters (current provable: {provable:.1} b < target {target:.0} b)."
            ));
        }
    }

    tips
}
