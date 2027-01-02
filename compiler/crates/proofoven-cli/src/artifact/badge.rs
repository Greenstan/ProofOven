use crate::render::{render_card, RenderConfig};
use proofoven_ir::audit_types::StageAudit;
use proofoven_ir::{ClaimAuditRecord, OvenVerdict, ToolchainAudit};
use serde::Serialize;
use std::path::Path;

#[derive(Debug, Clone, Copy, Default)]
pub struct VerifyArtifactOptions<'a> {
    pub out_badge: Option<&'a Path>,
    pub strict: bool,
    pub lean_root: Option<&'a Path>,
    pub certify_lean: bool,
    pub certify_both: bool,
    pub no_lean: bool,
    pub emit_certs: Option<&'a Path>,
    pub cert_v2: bool,
    pub seed: Option<&'a str>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ArtifactFileReport {
    pub path: String,
    pub blake3: String,
    pub level: String,
    pub verdict: OvenVerdict,
    pub theorems: usize,
    pub open_admits: usize,
    pub errors: usize,
    pub attack_witnesses: usize,
    #[serde(default)]
    pub unclaimed_verified_witnesses: usize,
    pub tests_total: usize,
    pub tests_passed: usize,
    pub tests_failed: usize,
    pub cert_backend: String,
    pub v3_semantic_certified: bool,
    pub certificates_verified: usize,
    pub certificates_failed: usize,
    pub cert_blake3: Option<String>,
    pub emitted_cert_path: Option<String>,
    pub details: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub stage_audits: Vec<StageAudit>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub claim_provenance: Vec<ClaimAuditRecord>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub toolchain_audit: Option<ToolchainAudit>,
}

#[derive(Debug, Clone, Serialize)]
pub struct StrictAuditSummary {
    pub mutation_suite: String,
    pub mutants_total: usize,
    pub mutants_killed: usize,
    pub mutation_kill_rate: f64,
    pub lean_root: Option<String>,
    pub lean_skipped: bool,
    pub lean_bijection_ok: Option<bool>,
    pub lean_axiom_hygiene_clean: Option<bool>,
    pub forbidden_axioms: Vec<String>,
    pub passed: bool,
    pub notes: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ArtifactBadgeV1 {
    pub schema: &'static str,
    pub ok: bool,
    pub exit_code: i32,
    pub target: String,
    pub badge_tier: String,
    pub badge_label: String,
    pub verdict: OvenVerdict,
    pub rigor_level: String,
    pub artifact_blake3: String,
    pub short_blake3: String,
    pub kitchen_manifest_included: bool,
    pub lockfile_included: bool,
    pub hashed_files: Vec<String>,
    pub files_checked: usize,
    pub total_theorems: usize,
    pub open_admits: usize,
    pub total_errors: usize,
    pub attack_witnesses: usize,
    #[serde(default)]
    pub unclaimed_verified_witnesses: usize,
    pub tests_total: usize,
    pub tests_passed: usize,
    pub tests_failed: usize,
    pub cert_backend: String,
    pub v3_semantic_certified: bool,
    pub certificates_verified: usize,
    pub certificates_failed: usize,
    pub strict_mode: bool,
    pub no_lean: bool,
    pub strict_audit: Option<StrictAuditSummary>,
    pub badge_svg_path: Option<String>,
    pub files: Vec<ArtifactFileReport>,
    pub elapsed_ms: f64,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub stage_audits: Vec<StageAudit>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub claim_provenance: Vec<ClaimAuditRecord>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub toolchain_audit: Option<ToolchainAudit>,
}

fn xml_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&apos;"),
            c => out.push(c),
        }
    }
    out
}

fn format_gold_backend_tag(cert_backend: &str, no_lean: bool) -> &'static str {
    match cert_backend {
        "Dual-Certified (Rust + Lean 4)" => "(Rust+Lean4)",
        "Lean-Certified (Lean 4)" => "(Lean4)",
        _ if no_lean => "(Rust, no-lean)",
        _ => "(Rust)",
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn format_badge_status_text(
    badge_tier: &str,
    rigor_level: &str,
    cert_backend: &str,
    no_lean: bool,
    open_admits: usize,
    verdict: OvenVerdict,
    short_blake3: &str,
    structurally_checked_l3: bool,
) -> String {
    match badge_tier {
        "Gold / Certified" => {
            let tag = format_gold_backend_tag(cert_backend, no_lean);
            format!(
                "ProofOven Verified · {rigor_level} Certified {tag} · BLAKE3:{short_blake3}"
            )
        }
        "Silver / Functional" => {
            if open_admits > 0 || verdict == OvenVerdict::ParBaked {
                format!("ProofOven Functional · Par-Baked · BLAKE3:{short_blake3}")
            } else if structurally_checked_l3 {
                format!(
                    "ProofOven Functional · {rigor_level} Structurally Checked (V3 Pending) · BLAKE3:{short_blake3}"
                )
            } else {
                format!(
                    "ProofOven Functional · {rigor_level} Executable · BLAKE3:{short_blake3}"
                )
            }
        }
        _ => format!("ProofOven Unverified · Failed · BLAKE3:{short_blake3}"),
    }
}

/// Render an editorial charcoal-and-hearth SVG conference verification badge.
pub fn render_verification_badge_svg(badge: &ArtifactBadgeV1) -> String {
    let status_text = if !badge.badge_label.is_empty() {
        badge.badge_label.clone()
    } else {
        format_badge_status_text(
            &badge.badge_tier,
            &badge.rigor_level,
            &badge.cert_backend,
            badge.no_lean,
            badge.open_admits,
            badge.verdict,
            &badge.short_blake3,
            false,
        )
    };
    let (accent, seal_bg, seal_mark) = match badge.badge_tier.as_str() {
        "Gold / Certified" => ("#c9964a", "#252017", "✓"),
        "Silver / Functional" => ("#8c99ad", "#1c212b", "◐"),
        _ => ("#b85c5c", "#26191b", "✗"),
    };

    let width = (status_text.len() * 7 + 128).max(420);
    let escaped_text = xml_escape(&status_text);
    let escaped_tier = xml_escape(&badge.badge_tier);

    format!(
        r##"<?xml version="1.0" encoding="UTF-8"?>
<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="34" viewBox="0 0 {width} 34" role="img" aria-label="{escaped_text}">
  <title>{escaped_text} ({escaped_tier})</title>
  <rect x="0.5" y="0.5" width="{w1}" height="33" rx="6" fill="#161922" stroke="#2b3245" stroke-width="1"/>
  <rect x="1" y="1" width="34" height="32" rx="5" fill="{seal_bg}"/>
  <line x1="35" y1="1" x2="35" y2="33" stroke="#2b3245" stroke-width="1"/>
  <circle cx="18" cy="17" r="9" fill="none" stroke="{accent}" stroke-width="1.5"/>
  <text x="18" y="21" text-anchor="middle" fill="{accent}" font-family="ui-monospace, SFMono-Regular, Menlo, monospace" font-size="11" font-weight="700">{seal_mark}</text>
  <text x="48" y="21" fill="#e6eaf2" font-family="Inter, -apple-system, BlinkMacSystemFont, sans-serif" font-size="12" font-weight="600" letter-spacing="0.01em">{escaped_text}</text>
</svg>
"##,
        w1 = width - 1,
    )
}

pub(super) fn print_artifact_summary_card(receipt: &ArtifactBadgeV1, cfg: &RenderConfig) {
    let mut sec_meta = vec![
        format!("Target   {}", cfg.bold(&receipt.target)),
        format!(
            "BLAKE3   {} (kitchen: {}, lockfile: {})",
            cfg.cyan(&receipt.artifact_blake3),
            if receipt.kitchen_manifest_included { "yes" } else { "no" },
            if receipt.lockfile_included { "yes" } else { "no" }
        ),
        format!(
            "Summary  {} file(s) · {} theorem(s) ({} certified, {} failed) · {} test(s) ({} passed, {} failed) · {} admit(s) · {} witness(es)",
            receipt.files_checked,
            receipt.total_theorems,
            receipt.certificates_verified,
            receipt.certificates_failed,
            receipt.tests_total,
            receipt.tests_passed,
            receipt.tests_failed,
            receipt.open_admits,
            receipt.attack_witnesses
        ),
        format!(
            "Backend  {}{}",
            cfg.bold(&receipt.cert_backend),
            if receipt.no_lean { " (no-lean)" } else { "" }
        ),
        format!("Badge    {}", cfg.bold(&receipt.badge_label)),
    ];
    if let Some(ref svg) = receipt.badge_svg_path {
        sec_meta.push(format!("SVG      → {svg}"));
    }

    let mut sec_files = Vec::new();
    for f in &receipt.files {
        sec_files.push(format!(
            "  {}  [{}]  {}  (theorems={}, certs={}/{}, tests={}/{}, admits={}, witnesses={})",
            f.path,
            f.level,
            f.verdict.label(),
            f.theorems,
            f.certificates_verified,
            f.theorems,
            f.tests_passed,
            f.tests_total,
            f.open_admits,
            f.attack_witnesses
        ));
        for d in &f.details {
            sec_files.push(format!("    · {d}"));
        }
    }

    let mut sections = vec![sec_meta, sec_files];
    if let Some(ref sa) = receipt.strict_audit {
        let mut s = vec![
            cfg.bold("Strict Soundness & Hygiene Audit"),
            format!(
                "  Mutants  {}/{} killed ({:.1}%)",
                sa.mutants_killed, sa.mutants_total, sa.mutation_kill_rate
            ),
        ];
        if sa.lean_skipped {
            s.push("  Lean 4   skipped (no-lean)".to_string());
        } else if let (Some(b), Some(a)) = (sa.lean_bijection_ok, sa.lean_axiom_hygiene_clean) {
            s.push(format!("  Lean 4   bijection={}  axioms_clean={}", b, a));
        } else {
            s.push("  Lean 4   FAILED / UNAVAILABLE".to_string());
        }
        for n in &sa.notes {
            s.push(format!("  Note     {n}"));
        }
        sections.push(s);
    }

    let (badge_str, accent) = match receipt.badge_tier.as_str() {
        "Gold / Certified" => (cfg.emerald("★ GOLD / CERTIFIED"), (52, 211, 153)),
        "Silver / Functional" => (cfg.amber("◐ SILVER / FUNCTIONAL"), (245, 194, 66)),
        _ => (cfg.crimson("✗ FAILED"), (239, 68, 68)),
    };

    print!(
        "{}",
        render_card(
            "ProofOven Conference Artifact Verification",
            &badge_str,
            &sections,
            cfg,
            Some(accent),
        )
    );
}

/// Build a valid SARIF 2.1.0 report for `oven verify-artifact --format sarif` (`Kimi:RT-4-21`).
pub(super) fn build_artifact_sarif(receipt: &ArtifactBadgeV1) -> serde_json::Value {
    const SARIF_SCHEMA: &str =
        "https://raw.githubusercontent.com/oasis-tcs/sarif-spec/master/Schemata/sarif-schema-2.1.0.json";
    let mut rules_map = std::collections::BTreeMap::<String, String>::new();
    let mut results = Vec::<serde_json::Value>::new();

    for f in &receipt.files {
        let has_issue = f.errors > 0
            || f.tests_failed > 0
            || f.attack_witnesses > 0
            || f.unclaimed_verified_witnesses > 0
            || f.certificates_failed > 0
            || matches!(
                f.verdict,
                OvenVerdict::Raw
                    | OvenVerdict::Burnt
                    | OvenVerdict::BurntWeak
                    | OvenVerdict::Underbaked
                    | OvenVerdict::NoClaims
            );
        for d in &f.details {
            let (rule_id, msg) = if let Some(rest) = d.strip_prefix('[')
                && let Some((code, body)) = rest.split_once(']')
            {
                (code.trim().to_string(), body.trim().to_string())
            } else if d.starts_with("unclaimed cryptanalysis witness") {
                ("W_UNCLAIMED_ATTACK_FOUND".to_string(), d.clone())
            } else if d.starts_with("attack witness:") {
                ("E_CA_ATTACK_VERIFIED".to_string(), d.clone())
            } else {
                ("E_VERIFY_ARTIFACT".to_string(), d.clone())
            };
            let level = if rule_id.starts_with("W_") && !has_issue {
                "warning"
            } else if has_issue {
                "error"
            } else {
                "note"
            };
            rules_map
                .entry(rule_id.clone())
                .or_insert_with(|| msg.clone());
            results.push(serde_json::json!({
                "ruleId": rule_id,
                "level": level,
                "message": { "text": msg },
                "locations": [{
                    "physicalLocation": {
                        "artifactLocation": { "uri": f.path },
                        "region": { "startLine": 1, "startColumn": 1, "endLine": 1, "endColumn": 2 }
                    }
                }],
                "properties": {
                    "verdict": f.verdict.label(),
                    "badgeTier": receipt.badge_tier,
                }
            }));
        }
        if has_issue && f.details.is_empty() {
            let rule_id = if f.verdict == OvenVerdict::NoClaims {
                "E_VERIFY_ARTIFACT_NO_CLAIMS"
            } else {
                "E_VERIFY_ARTIFACT_FAILED"
            };
            let msg = format!(
                "Artifact file `{}` failed verification (verdict: {:?}, badge_tier: {})",
                f.path, f.verdict, receipt.badge_tier
            );
            rules_map
                .entry(rule_id.to_string())
                .or_insert_with(|| msg.clone());
            results.push(serde_json::json!({
                "ruleId": rule_id,
                "level": "error",
                "message": { "text": msg },
                "locations": [{
                    "physicalLocation": {
                        "artifactLocation": { "uri": f.path },
                        "region": { "startLine": 1, "startColumn": 1, "endLine": 1, "endColumn": 2 }
                    }
                }],
                "properties": {
                    "verdict": f.verdict.label(),
                    "badgeTier": receipt.badge_tier,
                }
            }));
        }
    }

    if !receipt.ok && results.is_empty() {
        let rule_id = "E_VERIFY_ARTIFACT_FAILED";
        let msg = format!(
            "Artifact verification failed (badge_tier: {}, exit_code: {})",
            receipt.badge_tier, receipt.exit_code
        );
        rules_map
            .entry(rule_id.to_string())
            .or_insert_with(|| msg.clone());
        results.push(serde_json::json!({
            "ruleId": rule_id,
            "level": "error",
            "message": { "text": msg },
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": { "uri": receipt.target },
                    "region": { "startLine": 1, "startColumn": 1, "endLine": 1, "endColumn": 2 }
                }
            }]
        }));
    }

    let rules: Vec<serde_json::Value> = rules_map
        .into_iter()
        .map(|(id, desc)| {
            serde_json::json!({
                "id": id,
                "name": id,
                "shortDescription": { "text": desc },
            })
        })
        .collect();

    serde_json::json!({
        "$schema": SARIF_SCHEMA,
        "version": "2.1.0",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "ProofOven",
                    "version": env!("CARGO_PKG_VERSION"),
                    "informationUri": "https://github.com/proofoven/proofoven",
                    "rules": rules,
                }
            },
            "results": results,
            "properties": {
                "ok": receipt.ok,
                "exit_code": receipt.exit_code,
                "badge_tier": receipt.badge_tier,
                "verdict": receipt.verdict,
                "artifact_blake3": receipt.artifact_blake3,
            }
        }]
    })
}
