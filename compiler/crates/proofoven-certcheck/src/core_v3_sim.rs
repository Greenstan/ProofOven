//! Spec 15 Slice 3 — Isolated-Simulator Simulation Proofs (`Gate G-S3`:
//! OTP Channel realizing `F_SMT` & Shamir 2-of-3 Passive realizing `F_SecretShare`).
//!
//! Pure-Rust 1-to-1 mirror of `lean/ProofOven/Kernel/CoreV3Sim.lean` with
//! `#![forbid(unsafe_code)]`, zero shared prover/rewrite code, strict
//! `#[serde(deny_unknown_fields)]`, duplicate JSON key rejection, BLAKE3 digest
//! integrity, exact finite simulator-view distribution evaluator, and standalone
//! Lean 4 V3 simulation module emitter (`emit_lean_v3_sim_module`).
//! Fully `wasm32-unknown-unknown` compatible.

use crate::cert::{is_valid_blake3_hex, prescan_strict_json};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Required `schema_version` for `ProofCertificateV3Sim`.
pub const SIM_V3_SCHEMA_VERSION: u32 = 3;

/// Required `kind` discriminator for `ProofCertificateV3Sim`.
pub const SIM_V3_KIND: &str = "simulation";

/// Maximum parties supported in passive corruption-set enumeration.
pub const MAX_SIM_PARTIES: u64 = 32;

/// Maximum corruption cases accepted in a single certificate.
pub const MAX_SIM_CASES: usize = 4_096;

/// Maximum AST depth of any `SimExpr` or `SimStepV3`.
pub const MAX_SIM_EXPR_DEPTH: usize = 128;

/// Maximum AST nodes across a `SimExpr`.
pub const MAX_SIM_EXPR_NODES: usize = 16_384;

/// Maximum finite modulus allowed by `eval_sim_view_dist_rust` to prevent OOM.
pub const MAX_SIM_FIN_EVAL_MODULUS: u64 = 65_536;

// ============================================================================
// 1. Deep-Embedded Simulation AST & Proof Steps (1-to-1 mirror of CoreV3Sim.lean)
// ============================================================================

/// Deep-embedded simulation expression AST mirroring `ProofOven.Kernel.CoreV3Sim.SimExpr`.
/// `HonestInput` is strictly forbidden inside isolated simulator expressions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum SimExpr {
    HonestInput { party: String },
    Leakage { name: String },
    SampleVar { name: String },
    ConstNat { v: u64 },
    ModAdd { a: Box<SimExpr>, b: Box<SimExpr> },
    ModMul { a: Box<SimExpr>, b: Box<SimExpr> },
    Pair { a: Box<SimExpr>, b: Box<SimExpr> },
    WrongSimOp { tag: String },
}

/// Verified simulation-equivalence proof step mirroring `ProofOven.Kernel.CoreV3Sim.SimStepV3`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum SimStepV3 {
    OtpUniformMask {
        honest_party: String,
    },
    ShamirLinearMask {
        honest_party: String,
        party_idx: u64,
        inv_idx: u64,
    },
    PairLeft {
        step: Box<SimStepV3>,
    },
    PairRight {
        step: Box<SimStepV3>,
    },
}

/// Certificate for a single passive corruption case mirroring `CorruptionCaseCert`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CorruptionCaseCert {
    pub case_name: String,
    pub corrupted_parties: Vec<u64>,
    pub real_sample_var: String,
    pub sim_sample_var: String,
    pub real_view: SimExpr,
    pub sim_view: SimExpr,
    pub step: SimStepV3,
}

/// Canonical Spec 15 Slice 3 simulation security certificate (`ProofCertificateV3Sim`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProofCertificateV3Sim {
    pub schema_version: u32,
    pub kind: String,
    pub theorem_name: String,
    pub protocol_name: String,
    pub functionality_name: String,
    pub modulus: u64,
    pub total_parties: u64,
    pub threshold: u64,
    pub declared_leakage: Vec<String>,
    pub cases: Vec<CorruptionCaseCert>,
    pub sim_blake3: String,
}

#[derive(Serialize)]
struct SimV3DigestPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    theorem_name: &'a str,
    protocol_name: &'a str,
    functionality_name: &'a str,
    modulus: u64,
    total_parties: u64,
    threshold: u64,
    declared_leakage: &'a [String],
    cases: &'a [CorruptionCaseCert],
}

impl ProofCertificateV3Sim {
    /// Compute and populate `self.sim_blake3` over all semantic fields.
    pub fn seal_sim_blake3(&mut self) {
        self.sim_blake3 = compute_sim_v3_blake3(self);
    }
}

/// Structured verification outcome returned by `check_sim_cert_v3` and `check_sim_cert_v3_json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertCheckResultV3Sim {
    pub accepted: bool,
    pub sim_blake3: String,
    pub cases_checked: usize,
    pub error: Option<String>,
}

impl CertCheckResultV3Sim {
    fn accept(sim_blake3: String, cases_checked: usize) -> Self {
        Self {
            accepted: true,
            sim_blake3,
            cases_checked,
            error: None,
        }
    }

    fn reject(sim_blake3: String, cases_checked: usize, error: impl Into<String>) -> Self {
        Self {
            accepted: false,
            sim_blake3,
            cases_checked,
            error: Some(error.into()),
        }
    }
}

/// Compute the canonical 64-char hex BLAKE3 digest of a `ProofCertificateV3Sim`
/// (all semantic fields excluding `sim_blake3` itself).
pub fn compute_sim_v3_blake3(cert: &ProofCertificateV3Sim) -> String {
    let payload = SimV3DigestPayload {
        schema_version: cert.schema_version,
        kind: &cert.kind,
        theorem_name: &cert.theorem_name,
        protocol_name: &cert.protocol_name,
        functionality_name: &cert.functionality_name,
        modulus: cert.modulus,
        total_parties: cert.total_parties,
        threshold: cert.threshold,
        declared_leakage: &cert.declared_leakage,
        cases: &cert.cases,
    };
    let bytes = serde_json::to_vec(&payload).unwrap_or_default();
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ProofOven.ProofCertificateV3Sim:");
    hasher.update(&bytes);
    hasher.finalize().to_hex().to_string()
}

// ============================================================================
// 2. Static Resource Limits, Isolation Predicate & Sample-Var Analysis
// ============================================================================

fn validate_sim_expr_limits(expr: &SimExpr) -> Result<usize, String> {
    let mut stack: Vec<(&SimExpr, usize)> = vec![(expr, 1)];
    let mut nodes: usize = 0;
    while let Some((e, depth)) = stack.pop() {
        if depth > MAX_SIM_EXPR_DEPTH {
            return Err(format!(
                "SimExpr depth {} exceeds limit {}",
                depth, MAX_SIM_EXPR_DEPTH
            ));
        }
        nodes = nodes.saturating_add(1);
        if nodes > MAX_SIM_EXPR_NODES {
            return Err(format!(
                "SimExpr node count {} exceeds limit {}",
                nodes, MAX_SIM_EXPR_NODES
            ));
        }
        match e {
            SimExpr::HonestInput { .. }
            | SimExpr::Leakage { .. }
            | SimExpr::SampleVar { .. }
            | SimExpr::ConstNat { .. }
            | SimExpr::WrongSimOp { .. } => {}
            SimExpr::ModAdd { a, b } | SimExpr::ModMul { a, b } | SimExpr::Pair { a, b } => {
                stack.push((b, depth + 1));
                stack.push((a, depth + 1));
            }
        }
    }
    Ok(nodes)
}

fn validate_sim_step_limits(step: &SimStepV3) -> Result<(), String> {
    let mut cur = step;
    let mut depth = 1usize;
    loop {
        if depth > MAX_SIM_EXPR_DEPTH {
            return Err(format!(
                "SimStepV3 depth {} exceeds limit {}",
                depth, MAX_SIM_EXPR_DEPTH
            ));
        }
        match cur {
            SimStepV3::OtpUniformMask { .. } | SimStepV3::ShamirLinearMask { .. } => return Ok(()),
            SimStepV3::PairLeft { step: inner } | SimStepV3::PairRight { step: inner } => {
                cur = inner;
                depth += 1;
            }
        }
    }
}

/// Strict simulator isolation predicate mirroring `CoreV3Sim.simIsIsolated`:
/// - Rejects ANY `HonestInput`,
/// - Rejects ANY `Leakage` name not in `allowed_leakage`,
/// - Rejects ANY `WrongSimOp`.
pub fn sim_is_isolated(allowed_leakage: &[String], expr: &SimExpr) -> bool {
    match expr {
        SimExpr::HonestInput { .. } => false,
        SimExpr::Leakage { name } => allowed_leakage.iter().any(|allowed| allowed == name),
        SimExpr::SampleVar { .. } | SimExpr::ConstNat { .. } => true,
        SimExpr::ModAdd { a, b } | SimExpr::ModMul { a, b } | SimExpr::Pair { a, b } => {
            sim_is_isolated(allowed_leakage, a) && sim_is_isolated(allowed_leakage, b)
        }
        SimExpr::WrongSimOp { .. } => false,
    }
}

/// Returns `true` iff `expr` references `SampleVar { name }` where `name == var`.
/// Mirrors `CoreV3Sim.simExprHasSampleVar`.
pub fn sim_expr_has_sample_var(var: &str, expr: &SimExpr) -> bool {
    match expr {
        SimExpr::HonestInput { .. }
        | SimExpr::Leakage { .. }
        | SimExpr::ConstNat { .. }
        | SimExpr::WrongSimOp { .. } => false,
        SimExpr::SampleVar { name } => name == var,
        SimExpr::ModAdd { a, b } | SimExpr::ModMul { a, b } | SimExpr::Pair { a, b } => {
            sim_expr_has_sample_var(var, a) || sim_expr_has_sample_var(var, b)
        }
    }
}

fn sim_expr_has_any_sample_var(expr: &SimExpr) -> bool {
    match expr {
        SimExpr::SampleVar { .. } => true,
        SimExpr::HonestInput { .. }
        | SimExpr::Leakage { .. }
        | SimExpr::ConstNat { .. }
        | SimExpr::WrongSimOp { .. } => false,
        SimExpr::ModAdd { a, b } | SimExpr::ModMul { a, b } | SimExpr::Pair { a, b } => {
            sim_expr_has_any_sample_var(a) || sim_expr_has_any_sample_var(b)
        }
    }
}

fn sim_expr_has_honest_input(expr: &SimExpr) -> bool {
    match expr {
        SimExpr::HonestInput { .. } => true,
        SimExpr::Leakage { .. }
        | SimExpr::SampleVar { .. }
        | SimExpr::ConstNat { .. }
        | SimExpr::WrongSimOp { .. } => false,
        SimExpr::ModAdd { a, b } | SimExpr::ModMul { a, b } | SimExpr::Pair { a, b } => {
            sim_expr_has_honest_input(a) || sim_expr_has_honest_input(b)
        }
    }
}

// ============================================================================
// 3. Corruption-Case Coverage & Simulation Step Verifier
// ============================================================================

fn binom_capped(n: u64, k: u64, cap: usize) -> Option<usize> {
    if k > n {
        return Some(0);
    }
    let k = k.min(n - k);
    let mut acc: u128 = 1;
    for i in 1..=k {
        acc = acc.saturating_mul((n - k + i) as u128) / (i as u128);
        if acc > cap as u128 {
            return None;
        }
    }
    Some(acc as usize)
}

fn combinations_rec(
    pool: &[u64],
    k: usize,
    cur: &mut Vec<u64>,
    out: &mut Vec<Vec<u64>>,
) {
    if k == 0 {
        out.push(cur.clone());
        return;
    }
    if pool.len() < k {
        return;
    }
    for idx in 0..=(pool.len() - k) {
        cur.push(pool[idx]);
        combinations_rec(&pool[idx + 1..], k - 1, cur, out);
        cur.pop();
    }
}

/// Enumerate all required maximal passive corruption sets of size `threshold`
/// among parties `1..=total_parties`, mirroring `CoreV3Sim.requiredCorruptionSets`.
pub fn required_corruption_sets(
    total_parties: u64,
    threshold: u64,
) -> Result<Vec<Vec<u64>>, String> {
    if total_parties == 0 {
        return Err("total_parties must be >= 1".to_string());
    }
    if total_parties > MAX_SIM_PARTIES {
        return Err(format!(
            "total_parties {} exceeds limit {}",
            total_parties, MAX_SIM_PARTIES
        ));
    }
    if threshold >= total_parties {
        return Err(format!(
            "threshold {} must be strictly less than total_parties {}",
            threshold, total_parties
        ));
    }
    let expected = binom_capped(total_parties, threshold, MAX_SIM_CASES).ok_or_else(|| {
        format!(
            "required corruption sets C({}, {}) exceeds limit {}",
            total_parties, threshold, MAX_SIM_CASES
        )
    })?;
    let pool: Vec<u64> = (1..=total_parties).collect();
    let mut out = Vec::with_capacity(expected);
    let mut cur = Vec::with_capacity(threshold as usize);
    combinations_rec(&pool, threshold as usize, &mut cur, &mut out);
    Ok(out)
}

fn is_strictly_sorted_in_range(total_parties: u64, parties: &[u64]) -> bool {
    let mut prev = 0u64;
    for &p in parties {
        if p <= prev || p > total_parties {
            return false;
        }
        prev = p;
    }
    true
}

/// Verify passive corruption-case coverage mirroring `CoreV3Sim.checkCorruptionCoverage`.
/// Rejects missing cases (`mf05`), duplicates, out-of-range indices, unsorted subsets,
/// and subsets larger than `threshold`.
pub fn check_corruption_coverage(
    total_parties: u64,
    threshold: u64,
    cases: &[CorruptionCaseCert],
) -> Result<(), String> {
    if cases.len() > MAX_SIM_CASES {
        return Err(format!(
            "cases count {} exceeds limit {}",
            cases.len(),
            MAX_SIM_CASES
        ));
    }
    let required = required_corruption_sets(total_parties, threshold)?;
    let mut seen: BTreeSet<Vec<u64>> = BTreeSet::new();

    for c in cases {
        if !is_strictly_sorted_in_range(total_parties, &c.corrupted_parties) {
            return Err(format!(
                "case `{}` has unsorted or out-of-range corrupted_parties {:?} for total_parties={}",
                c.case_name, c.corrupted_parties, total_parties
            ));
        }
        if (c.corrupted_parties.len() as u64) > threshold {
            return Err(format!(
                "case `{}` corrupts {} parties, exceeding threshold {}",
                c.case_name,
                c.corrupted_parties.len(),
                threshold
            ));
        }
        if !seen.insert(c.corrupted_parties.clone()) {
            return Err(format!(
                "duplicate corruption case for corrupted_parties {:?}",
                c.corrupted_parties
            ));
        }
    }

    for req in &required {
        if !seen.contains(req) {
            return Err(format!(
                "missing required passive corruption case for parties {:?}",
                req
            ));
        }
    }

    Ok(())
}

/// Verify a single `SimStepV3` relating `real_view` (over `real_var`) to `sim_view`
/// (over `sim_var`) modulo `q`, mirroring `CoreV3Sim.checkSimStepV3` 1-to-1.
pub fn check_sim_step_v3(
    q: u64,
    real_var: &str,
    sim_var: &str,
    real_view: &SimExpr,
    sim_view: &SimExpr,
    step: &SimStepV3,
) -> Result<(), String> {
    if q == 0 {
        return Err("modulus q must be >= 1".to_string());
    }
    match step {
        SimStepV3::OtpUniformMask { honest_party } => {
            let expected_sim = SimExpr::SampleVar {
                name: sim_var.to_string(),
            };
            if sim_view != &expected_sim {
                return Err(format!(
                    "OtpUniformMask expects sim_view = SampleVar({:?}), found {:?}",
                    sim_var, sim_view
                ));
            }
            let h = SimExpr::HonestInput {
                party: honest_party.clone(),
            };
            let s = SimExpr::SampleVar {
                name: real_var.to_string(),
            };
            let ok = *real_view
                == SimExpr::ModAdd {
                    a: Box::new(h.clone()),
                    b: Box::new(s.clone()),
                }
                || *real_view
                    == SimExpr::ModAdd {
                        a: Box::new(s),
                        b: Box::new(h),
                    };
            if !ok {
                return Err(format!(
                    "OtpUniformMask real_view {:?} is not a uniform additive mask of HonestInput({:?}) with SampleVar({:?})",
                    real_view, honest_party, real_var
                ));
            }
            Ok(())
        }
        SimStepV3::ShamirLinearMask {
            honest_party,
            party_idx,
            inv_idx,
        } => {
            if *party_idx == 0 || *party_idx >= q {
                return Err(format!(
                    "ShamirLinearMask party_idx {} must satisfy 0 < party_idx < {}",
                    party_idx, q
                ));
            }
            let prod_mod = ((*party_idx as u128) * (*inv_idx as u128)) % (q as u128);
            if prod_mod != 1 {
                return Err(format!(
                    "ShamirLinearMask invalid modular inverse: ({} * {}) % {} = {} != 1",
                    party_idx, inv_idx, q, prod_mod
                ));
            }
            let expected_sim = SimExpr::SampleVar {
                name: sim_var.to_string(),
            };
            if sim_view != &expected_sim {
                return Err(format!(
                    "ShamirLinearMask expects sim_view = SampleVar({:?}), found {:?}",
                    sim_var, sim_view
                ));
            }
            let h = SimExpr::HonestInput {
                party: honest_party.clone(),
            };
            let s = SimExpr::SampleVar {
                name: real_var.to_string(),
            };
            let c = SimExpr::ConstNat { v: *party_idx };
            let m1 = SimExpr::ModMul {
                a: Box::new(s.clone()),
                b: Box::new(c.clone()),
            };
            let m2 = SimExpr::ModMul {
                a: Box::new(c),
                b: Box::new(s),
            };
            let ok = *real_view
                == SimExpr::ModAdd {
                    a: Box::new(h.clone()),
                    b: Box::new(m1.clone()),
                }
                || *real_view
                    == SimExpr::ModAdd {
                        a: Box::new(h.clone()),
                        b: Box::new(m2.clone()),
                    }
                || *real_view
                    == SimExpr::ModAdd {
                        a: Box::new(m1),
                        b: Box::new(h.clone()),
                    }
                || *real_view
                    == SimExpr::ModAdd {
                        a: Box::new(m2),
                        b: Box::new(h),
                    };
            if !ok {
                return Err(format!(
                    "ShamirLinearMask real_view {:?} is not a linear Shamir mask for party_idx={} with SampleVar({:?})",
                    real_view, party_idx, real_var
                ));
            }
            Ok(())
        }
        SimStepV3::PairLeft { step: inner } => match (real_view, sim_view) {
            (SimExpr::Pair { a: ra, b: rb }, SimExpr::Pair { a: sa, b: sb }) => {
                if rb != sb {
                    return Err("PairLeft right components must be identical".to_string());
                }
                if sim_expr_has_sample_var(real_var, rb) || sim_expr_has_sample_var(sim_var, sb) {
                    return Err(
                        "PairLeft right component must not depend on sampled variables".to_string(),
                    );
                }
                check_sim_step_v3(q, real_var, sim_var, ra, sa, inner)
            }
            _ => Err("PairLeft requires both real_view and sim_view to be Pair".to_string()),
        },
        SimStepV3::PairRight { step: inner } => match (real_view, sim_view) {
            (SimExpr::Pair { a: ra, b: rb }, SimExpr::Pair { a: sa, b: sb }) => {
                if ra != sa {
                    return Err("PairRight left components must be identical".to_string());
                }
                if sim_expr_has_sample_var(real_var, ra) || sim_expr_has_sample_var(sim_var, sa) {
                    return Err(
                        "PairRight left component must not depend on sampled variables".to_string(),
                    );
                }
                check_sim_step_v3(q, real_var, sim_var, rb, sb, inner)
            }
            _ => Err("PairRight requires both real_view and sim_view to be Pair".to_string()),
        },
    }
}

// ============================================================================
// 4. Top-Level Certificate Verifier (`check_sim_cert_v3`, `check_sim_cert_v3_json`)
// ============================================================================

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

// ============================================================================
// 5. Exact Finite Simulator-View Evaluator & Total-Variation Distance
// ============================================================================

/// Structured evaluation value mirroring `CoreV3Sim.SimVal`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum SimValRust {
    Nat(u64),
    Pair(Box<SimValRust>, Box<SimValRust>),
    Err,
}

/// Evaluate `expr` over `ℤ_q` with fixed `secret`, `leak`, and uniform sample value `sample`.
pub fn eval_sim_expr_rust(
    q: u64,
    secret: u64,
    leak: u64,
    sample: u64,
    expr: &SimExpr,
) -> SimValRust {
    if q == 0 {
        return SimValRust::Err;
    }
    let q128 = q as u128;
    match expr {
        SimExpr::HonestInput { .. } => SimValRust::Nat(secret % q),
        SimExpr::Leakage { .. } => SimValRust::Nat(leak % q),
        SimExpr::SampleVar { .. } => SimValRust::Nat(sample % q),
        SimExpr::ConstNat { v } => SimValRust::Nat(*v % q),
        SimExpr::ModAdd { a, b } => match (
            eval_sim_expr_rust(q, secret, leak, sample, a),
            eval_sim_expr_rust(q, secret, leak, sample, b),
        ) {
            (SimValRust::Nat(x), SimValRust::Nat(y)) => {
                SimValRust::Nat(((x as u128 + y as u128) % q128) as u64)
            }
            _ => SimValRust::Err,
        },
        SimExpr::ModMul { a, b } => match (
            eval_sim_expr_rust(q, secret, leak, sample, a),
            eval_sim_expr_rust(q, secret, leak, sample, b),
        ) {
            (SimValRust::Nat(x), SimValRust::Nat(y)) => {
                SimValRust::Nat(((x as u128 * y as u128) % q128) as u64)
            }
            _ => SimValRust::Err,
        },
        SimExpr::Pair { a, b } => SimValRust::Pair(
            Box::new(eval_sim_expr_rust(q, secret, leak, sample, a)),
            Box::new(eval_sim_expr_rust(q, secret, leak, sample, b)),
        ),
        SimExpr::WrongSimOp { .. } => SimValRust::Err,
    }
}

fn eval_sim_scalar_for_hist(
    q: u64,
    secret: u64,
    leak: u64,
    sample: u64,
    expr: &SimExpr,
) -> Option<u64> {
    match expr {
        SimExpr::Pair { a, b } => {
            if !sim_expr_has_any_sample_var(a) && !sim_expr_has_honest_input(a) {
                eval_sim_scalar_for_hist(q, secret, leak, sample, b)
            } else if !sim_expr_has_any_sample_var(b) && !sim_expr_has_honest_input(b) {
                eval_sim_scalar_for_hist(q, secret, leak, sample, a)
            } else {
                eval_sim_scalar_for_hist(q, secret, leak, sample, b)
            }
        }
        other => match eval_sim_expr_rust(q, secret, leak, sample, other) {
            SimValRust::Nat(v) => Some(v),
            SimValRust::Pair(_, _) | SimValRust::Err => None,
        },
    }
}

/// Exact finite simulator-view histogram over `0..q` (enumerating all `r in 0..q`).
/// Returns a `Vec<u64>` of length `q` where entry `v` counts outcomes hitting `v`,
/// or an empty `Vec` if `q == 0` or `q > MAX_SIM_FIN_EVAL_MODULUS`.
pub fn eval_sim_view_dist_rust(q: u64, secret: u64, leak: u64, expr: &SimExpr) -> Vec<u64> {
    if q == 0 || q > MAX_SIM_FIN_EVAL_MODULUS {
        return Vec::new();
    }
    let mut hist = vec![0u64; q as usize];
    for r in 0..q {
        if let Some(v) = eval_sim_scalar_for_hist(q, secret, leak, r, expr) {
            if (v as usize) < hist.len() {
                hist[v as usize] += 1;
            }
        }
    }
    hist
}

/// Exact structured finite distribution over `SimValRust` (preserving `Pair` values).
pub fn eval_sim_val_dist_rust(
    q: u64,
    secret: u64,
    leak: u64,
    expr: &SimExpr,
) -> BTreeMap<SimValRust, u64> {
    let mut dist = BTreeMap::new();
    if q == 0 || q > MAX_SIM_FIN_EVAL_MODULUS {
        return dist;
    }
    for r in 0..q {
        let v = eval_sim_expr_rust(q, secret, leak, r, expr);
        *dist.entry(v).or_insert(0) += 1;
    }
    dist
}

/// Exact total-variation distance `0.5 * sum_v |p_a(v) - p_b(v)|` between two
/// finite count histograms over `0..q`.
pub fn total_variation_distance(hist_a: &[u64], hist_b: &[u64]) -> f64 {
    let total_a: u128 = hist_a.iter().map(|&c| c as u128).sum();
    let total_b: u128 = hist_b.iter().map(|&c| c as u128).sum();
    if total_a == 0 || total_b == 0 {
        return if total_a == total_b { 0.0 } else { 1.0 };
    }
    let len = hist_a.len().max(hist_b.len());
    let mut l1 = 0.0f64;
    for i in 0..len {
        let pa = (*hist_a.get(i).unwrap_or(&0) as f64) / (total_a as f64);
        let pb = (*hist_b.get(i).unwrap_or(&0) as f64) / (total_b as f64);
        l1 += (pa - pb).abs();
    }
    0.5 * l1
}

/// Exact total-variation distance between two structured `SimValRust` distributions.
pub fn total_variation_distance_vals(
    a: &BTreeMap<SimValRust, u64>,
    b: &BTreeMap<SimValRust, u64>,
) -> f64 {
    let total_a: u128 = a.values().map(|&c| c as u128).sum();
    let total_b: u128 = b.values().map(|&c| c as u128).sum();
    if total_a == 0 || total_b == 0 {
        return if total_a == total_b { 0.0 } else { 1.0 };
    }
    let mut keys: BTreeSet<&SimValRust> = BTreeSet::new();
    keys.extend(a.keys());
    keys.extend(b.keys());
    let mut l1 = 0.0f64;
    for k in keys {
        let pa = (*a.get(k).unwrap_or(&0) as f64) / (total_a as f64);
        let pb = (*b.get(k).unwrap_or(&0) as f64) / (total_b as f64);
        l1 += (pa - pb).abs();
    }
    0.5 * l1
}

// ============================================================================
// 6. Standalone Lean 4 V3 Simulation Module Emitter (`emit_lean_v3_sim_module`)
// ============================================================================

fn lean_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn emit_lean_sim_expr(e: &SimExpr) -> String {
    match e {
        SimExpr::HonestInput { party } => format!("(.honestInput {})", lean_quote(party)),
        SimExpr::Leakage { name } => format!("(.leakage {})", lean_quote(name)),
        SimExpr::SampleVar { name } => format!("(.sampleVar {})", lean_quote(name)),
        SimExpr::ConstNat { v } => format!("(.constNat {})", v),
        SimExpr::ModAdd { a, b } => {
            format!(
                "(.modAdd {} {})",
                emit_lean_sim_expr(a),
                emit_lean_sim_expr(b)
            )
        }
        SimExpr::ModMul { a, b } => {
            format!(
                "(.modMul {} {})",
                emit_lean_sim_expr(a),
                emit_lean_sim_expr(b)
            )
        }
        SimExpr::Pair { a, b } => {
            format!(
                "(.pair {} {})",
                emit_lean_sim_expr(a),
                emit_lean_sim_expr(b)
            )
        }
        SimExpr::WrongSimOp { tag } => format!("(.wrongSimOp {})", lean_quote(tag)),
    }
}

fn emit_lean_sim_step(step: &SimStepV3) -> String {
    match step {
        SimStepV3::OtpUniformMask { honest_party } => {
            format!("(.otpUniformMask {})", lean_quote(honest_party))
        }
        SimStepV3::ShamirLinearMask {
            honest_party,
            party_idx,
            inv_idx,
        } => format!(
            "(.shamirLinearMask {} {} {})",
            lean_quote(honest_party),
            party_idx,
            inv_idx
        ),
        SimStepV3::PairLeft { step: inner } => {
            format!("(.pairLeft {})", emit_lean_sim_step(inner))
        }
        SimStepV3::PairRight { step: inner } => {
            format!("(.pairRight {})", emit_lean_sim_step(inner))
        }
    }
}

fn emit_lean_u64_list(xs: &[u64]) -> String {
    let items: Vec<String> = xs.iter().map(|x| x.to_string()).collect();
    format!("[{}]", items.join(", "))
}

fn emit_lean_str_list(xs: &[String]) -> String {
    let items: Vec<String> = xs.iter().map(|s| lean_quote(s)).collect();
    format!("[{}]", items.join(", "))
}

fn emit_lean_case(c: &CorruptionCaseCert) -> String {
    format!(
        "    {{\n      \
         caseName := {},\n      \
         corruptedParties := {},\n      \
         realSampleVar := {},\n      \
         simSampleVar := {},\n      \
         realView := {},\n      \
         simView := {},\n      \
         step := {}\n    \
         }}",
        lean_quote(&c.case_name),
        emit_lean_u64_list(&c.corrupted_parties),
        lean_quote(&c.real_sample_var),
        lean_quote(&c.sim_sample_var),
        emit_lean_sim_expr(&c.real_view),
        emit_lean_sim_expr(&c.sim_view),
        emit_lean_sim_step(&c.step),
    )
}

/// Emit a standalone Lean 4 module importing `ProofOven.Kernel.CoreV3Sim`,
/// defining `def cert : SimCertV3 := ...`, proving `cert_valid` by `decide`,
/// instantiating `checkSimCertV3_sound`, and printing axioms.
pub fn emit_lean_v3_sim_module(cert: &ProofCertificateV3Sim) -> String {
    let mut out = String::new();
    let theorem_name = crate::core_v3::sanitize_lean_block_comment_field(&cert.theorem_name);
    let protocol_name = crate::core_v3::sanitize_lean_block_comment_field(&cert.protocol_name);
    let functionality_name =
        crate::core_v3::sanitize_lean_block_comment_field(&cert.functionality_name);
    let sim_blake3 = crate::core_v3::sanitize_lean_block_comment_field(&cert.sim_blake3);
    out.push_str("/-\n");
    out.push_str("  Generated by proofoven-certcheck::core_v3_sim::emit_lean_v3_sim_module\n");
    out.push_str(&format!(
        "  Theorem: {} ({} realizes {})\n",
        theorem_name, protocol_name, functionality_name
    ));
    out.push_str(&format!("  Sim BLAKE3: {}\n", sim_blake3));
    out.push_str("-/\n\n");
    out.push_str("import ProofOven.Kernel.CoreV3Sim\n\n");
    out.push_str("open ProofOven.Kernel.CoreV3Sim\n\n");
    out.push_str("def cert : SimCertV3 := {\n");
    out.push_str(&format!("  schemaVersion := {},\n", cert.schema_version));
    out.push_str(&format!("  kind := {},\n", lean_quote(&cert.kind)));
    out.push_str(&format!(
        "  theoremName := {},\n",
        lean_quote(&cert.theorem_name)
    ));
    out.push_str(&format!(
        "  protocolName := {},\n",
        lean_quote(&cert.protocol_name)
    ));
    out.push_str(&format!(
        "  functionalityName := {},\n",
        lean_quote(&cert.functionality_name)
    ));
    out.push_str(&format!("  modulus := {},\n", cert.modulus));
    out.push_str(&format!("  totalParties := {},\n", cert.total_parties));
    out.push_str(&format!("  threshold := {},\n", cert.threshold));
    out.push_str(&format!(
        "  declaredLeakage := {},\n",
        emit_lean_str_list(&cert.declared_leakage)
    ));
    if cert.cases.is_empty() {
        out.push_str("  cases := [],\n");
    } else {
        let rendered: Vec<String> = cert.cases.iter().map(emit_lean_case).collect();
        out.push_str(&format!("  cases := [\n{}\n  ],\n", rendered.join(",\n")));
    }
    out.push_str(&format!(
        "  simDigest := {}\n",
        lean_quote(&cert.sim_blake3)
    ));
    out.push_str("}\n\n");
    out.push_str("theorem cert_valid : checkSimCertV3 cert = true := by decide\n\n");
    out.push_str(
        "theorem security_theorem : SimCertHolds cert :=\n  \
         checkSimCertV3_sound cert cert_valid\n\n",
    );
    out.push_str("#print axioms security_theorem\n");
    out
}
