//! Custom S-box differential, linear, and algebraic strength checks.

use super::types_report::{AuditPolicy, CheckResult, TargetAuditReport};
use super::types_targets::CustomSBoxTarget;
use super::witness_helpers::{horizon_for, warning_diagnostic};
use crate::symmetric_trails::{analyze_sbox, SBoxReport};

pub(super) fn audit_sbox(
    t: &CustomSBoxTarget,
    policy: &AuditPolicy,
    fallback_name: &str,
) -> TargetAuditReport {
    let target_name = t.label.clone().unwrap_or_else(|| fallback_name.to_string());
    let mut checks = Vec::new();
    let mut diagnostics = Vec::new();
    let witnesses = Vec::new();
    let searched = vec![format!(
        "Custom S-box differential/linear/boomerang table audit ({})",
        t.name
    )];
    let mut bounds = Vec::new();
    let mut unmodeled = vec![
        "Full cipher trail search / LRAT tightness bound requires cipher IR (SPN linear layer & key schedule)".to_string(),
        "Statistical / algebraic invariant attacks beyond DDT/LAT/BCT".to_string(),
    ];
    let n = t.table.len();
    if n < 4 || !n.is_power_of_two() {
        let msg = format!("S-box table length {n} is not a power of two >= 4");
        checks.push(CheckResult::warning("Custom S-box table", "W_SYM_WEAK_SBOX", &msg));
        diagnostics.push(warning_diagnostic(
            "W_SYM_WEAK_SBOX",
            &msg,
            &["Provide a 2^k-entry S-box table with k >= 2".to_string()],
        ));
        return TargetAuditReport {
            target_name,
            target_kind: "custom_sbox".to_string(),
            checks,
            witnesses,
            diagnostics,
            horizon: horizon_for(searched, bounds, unmodeled, false),
        };
    }
    let report: SBoxReport = analyze_sbox(&t.name, &t.table);
    bounds.push(format!(
        "{} entries, {} bits; max_ddt={}, max_lat={}, max_bct={}, degree={}",
        report.size, report.bits, report.max_ddt, report.max_lat, report.max_bct, report.algebraic_degree_est
    ));
    let bits = report.bits;
    let ddt_limit = policy.sbox_max_ddt.unwrap_or(match bits {
        4 => 4,
        5 => 8,
        6 => 8,
        7 => 16,
        8 => 4,
        _ => 1u32 << ((bits + 1) / 2),
    });
    let lat_limit = policy.sbox_max_lat.unwrap_or_else(|| match bits {
        0..=2 => 0, // Every 2-bit S-box is affine (max_LAT = 2 = N/2)
        3 => 2,     // Strict < N/2 = 4 so 100%-linear 3-bit S-boxes warn
        _ => 1i32 << ((bits + 1) / 2),
    });
    let mut weak = false;
    if !report.is_bijective {
        weak = true;
        let msg = format!(
            "S-box `{}` is not bijective (not a permutation over {}-bit words)",
            report.name, bits
        );
        checks.push(CheckResult::warning("S-box bijectivity", "W_SYM_WEAK_SBOX", &msg));
        diagnostics.push(warning_diagnostic(
            "W_SYM_WEAK_SBOX",
            &msg,
            &["Use a bijective S-box or declare it as a non-permutation component".to_string()],
        ));
    }
    if report.max_ddt > ddt_limit {
        weak = true;
        let msg = format!(
            "S-box `{}` has weak differential uniformity: max_DDT={} > {}",
            report.name, report.max_ddt, ddt_limit
        );
        let repairs = vec![
            "Use an AES-grade / APN-like S-box (e.g. inverse over GF(2^8) with affine transform)".to_string(),
        ];
        checks.push(CheckResult::warning("S-box differential uniformity", "W_SYM_WEAK_SBOX", &msg));
        diagnostics.push(warning_diagnostic("W_SYM_WEAK_SBOX", &msg, &repairs));
    }
    if report.max_lat > lat_limit {
        weak = true;
        let msg = format!(
            "S-box `{}` has weak linear bias: max_LAT={} > {}",
            report.name, report.max_lat, lat_limit
        );
        let repairs = vec!["Choose an S-box with lower linear hull bias (AES: max_LAT=16 for 8-bit)".to_string()];
        checks.push(CheckResult::warning("S-box linear bias", "W_SYM_WEAK_SBOX", &msg));
        diagnostics.push(warning_diagnostic("W_SYM_WEAK_SBOX", &msg, &repairs));
    }
    if !weak {
        checks.push(CheckResult::passed(
            "Custom S-box table",
            format!(
                "bijective={} max_DDT={} <= {} and max_LAT={} <= {}",
                report.is_bijective, report.max_ddt, ddt_limit, report.max_lat, lat_limit
            ),
        ));
    }
    if t.rounds.is_some() && t.branch_number.is_some() {
        unmodeled.push("Generic LRAT active-S-box certificate (table-only target; supply cipher IR for certified bounds)".to_string());
    }
    unmodeled.retain(|s| !s.starts_with("Full cipher trail search") || t.rounds.is_none());
    TargetAuditReport {
        target_name,
        target_kind: "custom_sbox".to_string(),
        checks,
        witnesses,
        diagnostics,
        horizon: horizon_for(searched, bounds, unmodeled, false),
    }
}

