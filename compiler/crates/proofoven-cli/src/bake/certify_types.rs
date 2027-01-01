use proofoven_certcheck::{
    CertCheckResult,
    ProofCertificateV1,
    ProofCertificateV2,
    compute_cert_blake3,
    compute_cert_v2_blake3,
};
use proofoven_certcheck::core_v3::emit_lean_v3_check_module;
use proofoven_certcheck::core_v3_hybrid::emit_lean_v3_hybrid_module;
use proofoven_certcheck::core_v3_mac::emit_lean_v3_mac_module;
use proofoven_certcheck::core_v3_sim::emit_lean_v3_sim_module;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use proofoven_lean_bridge::{
    DifferentialCertReport,
    LeanCertResult,
    LeanV3CertResult,
    V3AnyCert,
    V3AnySynthesisOutcome,
};
use proofoven_prover::{ProverReport, SecurityRegime};
use proofoven_syntax::Level;
use std::collections::BTreeSet;
use std::path::Path;

#[derive(Default)]
pub(crate) struct Stage4CertOptions<'a> {
    pub export_lean: Option<&'a Path>,
    pub emit_cert: Option<&'a Path>,
    pub lean_root_override: Option<&'a Path>,
    pub certify_rust: bool,
    pub certify_lean: bool,
    pub certify_both: bool,
    pub strict: bool,
    pub no_lean: bool,
    pub no_certify: bool,
    pub cert_v2: bool,
}

pub(crate) struct V3TheoremOutcome {
    pub theorem_index: usize,
    pub theorem_name: String,
    pub outcome: V3AnySynthesisOutcome,
}

pub(crate) struct Stage4CertOutcome {
    pub emitted_lean_path: Option<String>,
    pub emitted_cert_path: Option<String>,
    pub lean_cert: Option<LeanCertResult>,
    pub rust_cert_results: Vec<CertCheckResult>,
    pub differential_reports: Vec<DifferentialCertReport>,
    pub rust_certified: bool,
    pub v3_semantic_certified: bool,
    pub v3_outcomes: Vec<V3TheoremOutcome>,
    pub v3_lean_results: Vec<LeanV3CertResult>,
    pub v3_lean_verified_indices: BTreeSet<usize>,
    pub v3_failed_indices: BTreeSet<usize>,
    pub certificates_verified: usize,
    pub certificates_failed: usize,
    pub cert_backend: &'static str,
    pub cert_schema_version: u32,
    pub cert_blake3: Option<String>,
    pub lean_stage_note: String,
    pub diagnostics: Vec<DiagnosticEnvelope>,
    pub verdict_impact: Option<OvenVerdict>,
}

pub(super) fn format_v3_adversary_name(raw: &str) -> String {
    match raw {
        "mask_drop_distinguisher" => "MaskDropDistinguisher".to_string(),
        "ciphertext_match_distinguisher" => "CiphertextMatchDistinguisher".to_string(),
        "key_recovery_distinguisher" => "KeyRecoveryDistinguisher".to_string(),
        other => other.to_string(),
    }
}

pub(super) fn format_v3_concrete_bits(est: Option<&proofoven_prover::ComplexityEstimate>, quantum: bool) -> String {
    let mode = if quantum { "quantum" } else { "classical" };
    match est {
        None => format!("unspecified ({mode})"),
        Some(e) if e.overall_provable_bits.is_infinite() => "∞ (IT)".to_string(),
        Some(e) => {
            let rounded = e.overall_provable_bits.round();
            if (e.overall_provable_bits - rounded).abs() < 1e-6 {
                format!("{} bits {mode}", rounded as i64)
            } else {
                format!("{:.1} bits {mode}", e.overall_provable_bits)
            }
        }
    }
}

pub(super) fn compute_aggregate_cert_v3_blake3(certs: &[V3AnyCert]) -> Option<String> {
    match certs.len() {
        0 => None,
        1 => Some(certs[0].core_blake3().to_string()),
        _ => {
            let joined = certs
                .iter()
                .map(|c| c.core_blake3())
                .collect::<Vec<_>>()
                .join(",");
            Some(blake3::hash(joined.as_bytes()).to_hex().to_string())
        }
    }
}

pub(super) fn emit_lean_v3_any_module(cert: &V3AnyCert) -> String {
    match cert {
        V3AnyCert::IndCpaDdh(c) => emit_lean_v3_check_module(c),
        V3AnyCert::EufCmaMac(c) => emit_lean_v3_mac_module(c),
        V3AnyCert::Simulation(c) => emit_lean_v3_sim_module(c),
        V3AnyCert::HybridKemDem(c) => emit_lean_v3_hybrid_module(c),
    }
}

pub(super) fn v3_cert_assumptions(cert: &V3AnyCert) -> Vec<String> {
    match cert {
        V3AnyCert::IndCpaDdh(c) => vec![c.assumption_name.clone()],
        V3AnyCert::EufCmaMac(c) => vec![c.assumption_name.clone()],
        V3AnyCert::Simulation(_) => Vec::new(),
        V3AnyCert::HybridKemDem(c) => c.assumptions.clone(),
    }
}

pub(super) fn v3_cert_theorem_name(cert: &V3AnyCert) -> &str {
    match cert {
        V3AnyCert::IndCpaDdh(c) => &c.theorem_name,
        V3AnyCert::EufCmaMac(c) => &c.theorem_name,
        V3AnyCert::Simulation(c) => &c.theorem_name,
        V3AnyCert::HybridKemDem(c) => &c.theorem_name,
    }
}

/// Combine multiple Lean 4 module sources into one cohesive file by hoisting
/// deduplicated `import ...` lines to the top while preserving every theorem.
pub(super) fn combine_lean_modules(sources: &[String]) -> String {
    if sources.len() <= 1 {
        return sources.first().cloned().unwrap_or_default();
    }
    let mut imports: Vec<String> = Vec::new();
    let mut seen_imports: BTreeSet<String> = BTreeSet::new();
    let mut bodies: Vec<String> = Vec::with_capacity(sources.len());
    for src in sources {
        let mut body_lines = Vec::new();
        for line in src.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("import ") {
                if seen_imports.insert(trimmed.to_string()) {
                    imports.push(trimmed.to_string());
                }
            } else {
                body_lines.push(line);
            }
        }
        bodies.push(body_lines.join("\n"));
    }
    let mut out = String::new();
    for imp in &imports {
        out.push_str(imp);
        out.push('\n');
    }
    if !imports.is_empty() {
        out.push('\n');
    }
    out.push_str(&bodies.join("\n\n"));
    out.push('\n');
    out
}

/// S17-A-01: Never claim `Lean 4 kernel` in `Trusted base:` unless live Lean 4
/// was actually invoked and verified cleanly in this run.
pub(super) fn honest_v3_trusted_base(raw: &[String], live_lean_verified: bool) -> Vec<String> {
    if live_lean_verified {
        return raw.to_vec();
    }
    const RUST_ONLY_LABEL: &str = "proofoven-certcheck (Rust mirror; Lean 4 kernel not invoked — pass --certify-lean or --certify-both for Lean 4 certification)";
    let mut out: Vec<String> = Vec::new();
    let mut inserted_rust_note = false;
    for entry in raw {
        let low = entry.to_ascii_lowercase();
        if low.contains("lean 4") || low.contains("proofoven.kernel") {
            if !inserted_rust_note {
                out.push(RUST_ONLY_LABEL.to_string());
                inserted_rust_note = true;
            }
        } else {
            out.push(entry.clone());
        }
    }
    if !inserted_rust_note {
        out.insert(0, RUST_ONLY_LABEL.to_string());
    }
    out
}


pub(super) fn compute_aggregate_cert_blake3(certs: &[ProofCertificateV1]) -> Option<String> {
    match certs.len() {
        0 => None,
        1 => Some(compute_cert_blake3(&certs[0])),
        _ => {
            let joined = certs
                .iter()
                .map(compute_cert_blake3)
                .collect::<Vec<_>>()
                .join(",");
            Some(blake3::hash(joined.as_bytes()).to_hex().to_string())
        }
    }
}

pub(super) fn compute_aggregate_cert_v2_blake3(certs: &[ProofCertificateV2]) -> Option<String> {
    match certs.len() {
        0 => None,
        1 => Some(compute_cert_v2_blake3(&certs[0])),
        _ => {
            let joined = certs
                .iter()
                .map(compute_cert_v2_blake3)
                .collect::<Vec<_>>()
                .join(",");
            Some(blake3::hash(joined.as_bytes()).to_hex().to_string())
        }
    }
}

pub(super) fn cert_covers_theorem(cert_name: &str, thm_name: &str) -> bool {
    cert_name == thm_name
        || cert_name
            .strip_prefix(thm_name)
            .is_some_and(|rest| rest.starts_with("__"))
}


/// Apply D2/ES-10 honesty rules to theorem complexity estimates after Stage 4
/// certification. Certified L3 theorems keep their estimates (and lose the
/// provisional Stage-3 `inconclusive hop` condition); rejected or uncertified
/// L3 theorems are marked conditional and never claim `∞ (IT)`.
pub(crate) fn apply_l3_cert_conditional_estimates(
    eff_level: Level,
    no_certify: bool,
    prover_report: &mut ProverReport,
    v3_outcomes: &[V3TheoremOutcome],
    v3_failed_indices: &BTreeSet<usize>,
) {
    if eff_level != Level::L3 {
        return;
    }
    let certified_indices: BTreeSet<usize> = v3_outcomes
        .iter()
        .filter(|o| {
            o.outcome.rust_accepted
                && o.outcome.certificate.is_some()
                && !v3_failed_indices.contains(&o.theorem_index)
        })
        .map(|o| o.theorem_index)
        .collect();
    for (thm_idx, thm) in prover_report.theorems.iter_mut().enumerate() {
        if certified_indices.contains(&thm_idx) {
            if let Some(est) = thm.complexity.as_mut() {
                est.conditional_on
                    .retain(|c| !c.starts_with("inconclusive hop "));
            }
            continue;
        }
        let label = if v3_failed_indices.contains(&thm_idx) {
            "V3 semantic certification rejected".to_string()
        } else if no_certify {
            "V3 semantic certification skipped (--no-certify)".to_string()
        } else {
            "V3 semantic certificate not verified".to_string()
        };
        if let Some(est) = thm.complexity.as_mut() {
            if !est.conditional_on.iter().any(|x| x == &label) {
                est.conditional_on.push(label);
            }
            if est.regime == SecurityRegime::PerfectIT {
                est.regime = SecurityRegime::StatisticalIT;
                est.overall_provable_bits = 0.0;
                est.tightness_gap_bits = 0.0;
                est.bottleneck = "Unestablished (uncertified V3 theorem)".to_string();
            }
        }
    }
}
