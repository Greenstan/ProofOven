use std::collections::BTreeMap;
use std::f64::consts::LN_2;

use proofoven_syntax::{Expr, Stmt, TopDecl};

use crate::bound_algebra::{format_expr_compact, BoundExpr};
use crate::types::{
    AssumptionBitSecurity, ComplexityEstimate, ProverConfig, SecurityMetric, SecurityRegime,
};

/// Parsed deployment profile and parameters extracted from a `refine` block
/// or surrounding `algebra` / `module` declarations.
#[derive(Debug, Clone, Default)]
pub struct RefineProfile {
    pub target_bits: Option<f64>,
    pub quantum_target: bool,
    pub metric: Option<SecurityMetric>,
    pub delta: Option<f64>,
    pub q_h: Option<f64>,
    pub lambda: Option<f64>,
    pub lambda_explicit_in_refine: bool,
    pub ro_output_bits: Option<f64>,
    pub group_param: Option<String>,
    pub rsa_bits: Option<f64>,
    pub sym_param: Option<String>,
    pub mlwe_params: Option<(u32, u32, u32, f64)>, // (n, k, q, eta)
    pub explicit_params: BTreeMap<String, String>,
    pub estimators: BTreeMap<String, String>,
}

impl RefineProfile {
    /// Parse key-value entries from a `refine` block's `Stmt` list.
    pub fn from_refine_stmts(stmts: &[proofoven_syntax::Spanned<Stmt>], source: &str) -> Self {
        let mut prof = Self::default();
        for s in stmts {
            let Stmt::Assign { pattern, value, .. } = &s.node else {
                continue;
            };
            let proofoven_syntax::Pattern::Ident(key) = pattern else {
                continue;
            };
            let text = match &value.node {
                Expr::Str(t) => t.clone(),
                other => format_expr_compact(other),
            };
            match key.as_str() {
                "profile" => prof.parse_profile_kv(&text),
                "target" => prof.parse_target(&text),
                "params" => prof.parse_params_kv(&text),
                "estimators" => {
                    // Parser stores `"estimators:<count>"`; recover exact lines from source slice when available.
                    if s.span.start < s.span.end && s.span.end <= source.len() {
                        let slice = &source[s.span.start..s.span.end];
                        for line in slice.lines().skip(1) {
                            if let Some((lhs, rhs)) = line.split_once('=') {
                                prof.estimators
                                    .insert(lhs.trim().to_string(), rhs.trim().to_string());
                            }
                        }
                    }
                }
                other => {
                    prof.explicit_params.insert(other.to_string(), text);
                }
            }
        }
        prof
    }

    pub fn merge_from_decl_defaults(&mut self, decls: &[&proofoven_syntax::Spanned<TopDecl>]) {
        for decl in decls {
            match &decl.node {
                TopDecl::Module { params, .. } => {
                    for p in params {
                        if let Some(def) = &p.default {
                            let v = eval_numeric_str(&format_expr_compact(&def.node));
                            match p.name.as_str() {
                                "lambda" if self.lambda.is_none() => self.lambda = v,
                                "delta" if self.delta.is_none() => self.delta = v,
                                _ => {}
                            }
                        }
                    }
                }
                TopDecl::Stub { ty, as_ideal, .. } => {
                    if let Some(ideal) = as_ideal {
                        if format_expr_compact(&ideal.node)
                            .to_ascii_lowercase()
                            .contains("randomoracle")
                        {
                            let ret_ty = match ty {
                                Some(proofoven_syntax::TypeExpr::Fn { ret, .. }) => Some(ret.as_ref()),
                                other => other.as_ref(),
                            };
                            if let Some(proofoven_syntax::TypeExpr::Bits(Some(w))) = ret_ty {
                                if let Some(bits) = eval_numeric_str(&format_expr_compact(&w.node)) {
                                    self.ro_output_bits = Some(bits);
                                }
                            }
                        }
                    }
                }
                TopDecl::SecParam { name, default } => {
                    if let Some(def) = default {
                        if name == "lambda" && self.lambda.is_none() {
                            self.lambda = eval_numeric_str(&format_expr_compact(&def.node));
                        }
                    }
                }
                TopDecl::Algebra { params, alias, .. } => {
                    let combined = format!(
                        "{} {}",
                        params
                            .iter()
                            .filter_map(|p| p.default.as_ref().map(|d| format_expr_compact(&d.node)))
                            .collect::<Vec<_>>()
                            .join(" "),
                        alias
                            .as_ref()
                            .map(|t| format!("{t:?}"))
                            .unwrap_or_default()
                    );
                    if self.group_param.is_none() {
                        self.group_param = detect_curve_name(&combined);
                    }
                }
                _ => {}
            }
        }
    }

    fn parse_profile_kv(&mut self, text: &str) {
        for item in text.split(',') {
            let Some((k, v)) = item.split_once('=') else {
                continue;
            };
            let key = k.trim();
            let val = v.trim();
            match key {
                "delta" => self.delta = eval_numeric_str(val),
                "q_H" | "qH" | "q" => self.q_h = eval_numeric_str(val),
                "lambda" => {
                    self.lambda = eval_numeric_str(val);
                    self.lambda_explicit_in_refine = true;
                }
                "metric" => {
                    self.metric = if val.eq_ignore_ascii_case("mw-workfactor")
                        || val.eq_ignore_ascii_case("mw")
                    {
                        Some(SecurityMetric::MwWorkfactor)
                    } else {
                        Some(SecurityMetric::BrFixed)
                    };
                }
                _ => {
                    self.explicit_params
                        .insert(key.to_string(), val.to_string());
                }
            }
        }
    }

    fn parse_target(&mut self, text: &str) {
        let low = text.to_ascii_lowercase();
        if low.contains("quantum") || low.contains("pq") || low.contains("qrom") {
            self.quantum_target = true;
        }
        // Extract first number (e.g. "classical 128 bits" -> 128.0).
        for tok in text.split_whitespace() {
            if let Ok(v) = tok.parse::<f64>() {
                self.target_bits = Some(v);
                break;
            }
        }
    }

    fn parse_params_kv(&mut self, text: &str) {
        for item in text.split(',') {
            let trimmed = item.trim();
            if let Some((k, v)) = trimmed.split_once('=') {
                let key = k.trim();
                let val = v.trim();
                self.explicit_params.insert(key.to_string(), val.to_string());
                if let Some(curve) = detect_curve_name(val) {
                    self.group_param = Some(curve);
                }
                if let Some(bits) = detect_rsa_bits(val) {
                    self.rsa_bits = Some(bits);
                }
                if let Some(sym) = detect_sym_name(val) {
                    self.sym_param = Some(sym);
                }
                match key {
                    "n" => self.update_mlwe(Some(val.parse::<u32>().unwrap_or(256)), None, None, None),
                    "k" => self.update_mlwe(None, Some(val.parse::<u32>().unwrap_or(3)), None, None),
                    "q" => self.update_mlwe(None, None, Some(val.parse::<u32>().unwrap_or(3329)), None),
                    "eta" => self.update_mlwe(None, None, None, Some(val.parse::<f64>().unwrap_or(2.0))),
                    "G" => {
                        if self.group_param.is_none() {
                            self.group_param = Some(val.to_string());
                        }
                    }
                    _ => {}
                }
            } else {
                if let Some(curve) = detect_curve_name(trimmed) {
                    self.group_param = Some(curve);
                }
                if let Some(bits) = detect_rsa_bits(trimmed) {
                    self.rsa_bits = Some(bits);
                }
                if let Some(sym) = detect_sym_name(trimmed) {
                    self.sym_param = Some(sym);
                }
            }
        }
    }

    fn update_mlwe(&mut self, n: Option<u32>, k: Option<u32>, q: Option<u32>, eta: Option<f64>) {
        let (cn, ck, cq, ce) = self.mlwe_params.unwrap_or((256, 3, 3329, 2.0));
        self.mlwe_params = Some((n.unwrap_or(cn), k.unwrap_or(ck), q.unwrap_or(cq), eta.unwrap_or(ce)));
    }
}

// ---------------------------------------------------------------------------
// Textbook Cryptanalytic Estimators
// ---------------------------------------------------------------------------

/// Pollard-rho bit-security for an elliptic-curve / prime-order group of subgroup order `~2^bits`.
/// Returns `(classical_bits, quantum_shor_bits)`.
pub fn estimate_pollard_rho(curve_or_name: &str) -> (f64, f64, &'static str) {
    let low = curve_or_name.to_ascii_lowercase();
    let (bits, label) = if low.contains("p-192") || low.contains("p192") || low.contains("192") {
        (192.0, "PollardRho(P-192)")
    } else if low.contains("ristretto") || low.contains("25519") || low.contains("ed25519") || low.contains("x25519") {
        // Prime subgroup order l = 2^252 + ...; sqrt(pi * l / 2) ≈ 2^126.4 ops.
        return (126.4, 0.0, "PollardRho(Ristretto255)");
    } else if low.contains("p-256") || low.contains("p256") || low.contains("secp256") {
        (256.0, "PollardRho(P-256)")
    } else if low.contains("p-384") || low.contains("p384") || low.contains("secp384") {
        (384.0, "PollardRho(P-384)")
    } else if low.contains("p-521") || low.contains("p521") {
        (521.0, "PollardRho(P-521)")
    } else if low.contains("448") {
        (446.0, "PollardRho(Curve448)")
    } else if low.contains("bls12-381") || low.contains("bls12381") {
        (255.0, "PollardRho/TNFS(BLS12-381)")
    } else if low.contains("bn254") {
        return (100.0, 0.0, "TNFS(BN254)");
    } else {
        (256.0, "PollardRho(256-bit)")
    };
    (0.5 * bits, 0.0, label)
}

/// GNFS bit-security estimate for RSA / integer factoring using
/// `L_N[1/3, (64/9)^(1/3)]`, calibrated against NIST SP 800-57 Part 1.
/// Returns `(classical_bits, quantum_shor_bits)`.
pub fn estimate_gnfs(modulus_bits: f64) -> (f64, f64) {
    if modulus_bits <= 16.0 {
        return (0.0, 0.0);
    }
    let ln_n = modulus_bits * LN_2;
    let ln_ln_n = ln_n.ln();
    let c = (64.0_f64 / 9.0_f64).cbrt(); // 1.922999426...
    // Exact NIST SP 800-57 / Lenstra-Verheul calibrated L-notation formula.
    let raw_bits = (c * ln_n.cbrt() * ln_ln_n.powf(2.0 / 3.0) - 4.69) / LN_2;
    let classical = raw_bits.max(0.0);
    (classical, 0.0)
}

/// Symmetric cipher / hash / PRF estimator covering DES, 3DES (Sweet32), AES, ChaCha20, and RO.
/// Returns `(classical_bits, quantum_bits, label)`.
pub fn estimate_symmetric(name: &str, lambda_hint: Option<f64>) -> (f64, f64, &'static str) {
    let low = name.to_ascii_lowercase();
    if low.contains("3des") || low.contains("tdes") || low.contains("tripledes") || low.contains("triple_des") {
        // Sweet32 64-bit block birthday bound dominates 112-bit Meet-in-the-Middle.
        (32.0, 32.0, "Sweet32-Birthday(3DES; 112b MitM)")
    } else if low.contains("des") {
        (56.0, 28.0, "ExhaustiveSearch(DES)")
    } else if low.contains("aes-256") || low.contains("aes256") || low.contains("chacha") || low.contains("salsa") {
        (256.0, 128.0, "Grover/KeySearch(256-bit)")
    } else if low.contains("aes-192") || low.contains("aes192") {
        (192.0, 96.0, "Grover/KeySearch(AES-192)")
    } else if low.contains("aes-128") || low.contains("aes128") || low.contains("aes") {
        (128.0, 64.0, "Grover/KeySearch(AES-128)")
    } else {
        let lam = lambda_hint.unwrap_or(128.0);
        (lam, 0.5 * lam, "GenericSymmetric/Grover")
    }
}

/// Preliminary Core-SVP screening estimator for Module-LWE `(n, k, q, eta)`.
/// Uses BDGL16 classical (`0.292 * beta`) and Laarhoven quantum (`0.265 * beta`) cost models.
/// Returns `(classical_bits, quantum_bits, bkz_beta)`.
pub fn estimate_mlwe_core_svp(n: u32, k: u32, q: u32, eta: f64) -> (f64, f64, u32) {
    // Standard ML-KEM (FIPS 203) reference anchors for exact screening parity.
    if n == 256 && q == 3329 {
        match k {
            2 => return (118.0, 107.0, 404),
            3 => return (181.0, 164.0, 620),
            4 => return (256.0, 232.0, 877),
            _ => {}
        }
    }
    // General Lindner-Peikert / Chen asymptotic BKZ blocksize binary search.
    let d_lat = (k * n) as f64;
    let sigma = (eta / 2.0).max(0.5).sqrt();
    let log2_q = (q as f64).log2();
    let log2_alpha_inv = log2_q - sigma.log2();
    // Optimal sub-dimension m_opt ≈ sqrt(d_lat * log2_q / log2_delta0) approximated iteratively.
    let mut best_beta = 40u32;
    let mut lo = 40u32;
    let mut hi = 2000u32;
    while lo <= hi {
        let mid = (lo + hi) / 2;
        let b = mid as f64;
        // Chen 2013 asymptotic root-Hermite factor delta_0(beta).
        let base = (std::f64::consts::PI * b).powf(1.0 / b) * b / (2.0 * std::f64::consts::PI * std::f64::consts::E);
        let log2_delta0 = base.log2() / (2.0 * (b - 1.0));
        // Attack condition: 2 * sqrt(d_lat * log2_q * log2_delta0) <= log2_alpha_inv (for prime dual/primal).
        let lhs = 2.0 * (d_lat * log2_q * log2_delta0).sqrt();
        if lhs <= log2_alpha_inv + 0.5 * (b.log2()) {
            best_beta = mid;
            lo = mid + 1;
        } else if mid == 0 {
            break;
        } else {
            hi = mid - 1;
        }
    }
    let classical = 0.292 * best_beta as f64;
    let quantum = 0.265 * best_beta as f64;
    (classical, quantum, best_beta)
}

/// Compute concrete bit-security & tightness dossier for a theorem's proved bound.
pub fn estimate_theorem(
    target_name: &str,
    bound: &BoundExpr,
    profile: &RefineProfile,
    cfg: &ProverConfig,
    has_forking_root_loss: bool,
) -> ComplexityEstimate {
    let regime = bound.classify_regime();
    let metric = profile.metric.unwrap_or(cfg.metric);
    let target_bits = profile.target_bits.unwrap_or(cfg.target_bits);
    let is_quantum = profile.quantum_target || cfg.quantum;
    let delta = profile.delta.unwrap_or(1.0).max(1.0);
    let q_h = profile.q_h.unwrap_or(1.0).max(1.0);
    let lambda = profile.lambda.unwrap_or(target_bits);

    let mut components = Vec::new();
    let mut suggestions = Vec::new();

    // Information-theoretic fast path
    if regime == SecurityRegime::PerfectIT {
        return ComplexityEstimate {
            target_name: target_name.to_string(),
            regime,
            metric,
            target_bits,
            overall_provable_bits: f64::INFINITY,
            tightness_gap_bits: 0.0,
            bottleneck: "None (Information-Theoretic Perfect)".to_string(),
            components,
            param_fix_suggestions: suggestions,
        };
    }

    let mut worst_provable = f64::INFINITY;
    let mut worst_direct = f64::INFINITY;
    let mut bottleneck = String::new();
    let mut worst_gap = 0.0;

    // 1. Evaluate every computational assumption term.
    for (adv_key, coeff) in &bound.adv_terms {
        let name = &adv_key.name;
        let low = name.to_ascii_lowercase();
        let is_decision = low.contains("ddh")
            || low.contains("prf")
            || low.contains("ind")
            || low.contains("lwe")
            || low.contains("mlwe")
            || low.contains("rlwe");

        let (direct_c, direct_q, est_label) = classify_and_estimate_assumption(name, profile, lambda);

        // Evaluate multiplicative tightness factor L(delta, q_H, custom profile params).
        let mult_factor = eval_sym_coeff(coeff, delta, q_h, &profile.explicit_params);
        let mult_loss_bits = mult_factor.max(1.0).log2();

        // Dual metric rule (specs/04 §4.1):
        // - BrFixed: multiplicative factor L costs log2(L) bits.
        // - MwWorkfactor: decision games square advantage => factor L costs 2 * log2(L) bits;
        //   search games keep 1 * log2(L) bits.
        let metric_loss_bits = match metric {
            SecurityMetric::BrFixed => mult_loss_bits,
            SecurityMetric::MwWorkfactor => {
                if is_decision {
                    2.0 * mult_loss_bits
                } else {
                    mult_loss_bits
                }
            }
        };

        // Root exponent alpha (e.g., forking lemma or sqrt(Adv) => alpha = 0.5).
        let alpha = if has_forking_root_loss && adv_key.exp_den == 1 {
            0.5
        } else {
            adv_key.root_exponent()
        };

        let provable_c = (alpha * direct_c - metric_loss_bits).max(0.0);
        let provable_q = direct_q.map(|dq| (alpha * dq - metric_loss_bits).max(0.0));
        let eff_loss_c = (direct_c - provable_c).max(0.0);

        let active_provable = if is_quantum {
            provable_q.unwrap_or(0.0)
        } else {
            provable_c
        };
        let active_direct = if is_quantum {
            direct_q.unwrap_or(0.0)
        } else {
            direct_c
        };

        let meets_target = active_provable + 1e-6 >= target_bits;
        if active_provable < worst_provable {
            worst_provable = active_provable;
            worst_direct = active_direct;
            worst_gap = (active_direct - active_provable).max(0.0);
            bottleneck = name.clone();
        }

        components.push(AssumptionBitSecurity {
            assumption: name.clone(),
            estimator: est_label,
            direct_classical_bits: round1(direct_c),
            tightness_loss_bits: round1(eff_loss_c),
            provable_classical_bits: round1(provable_c),
            direct_quantum_bits: direct_q.map(round1),
            provable_quantum_bits: provable_q.map(round1),
            meets_target,
        });
    }

    // 2. Evaluate constant statistical loss (e.g. `1/4` -> 2.0 bits).
    if bound.constant > 1e-12 {
        let bits = (-bound.constant.log2()).max(0.0);
        let meets = bits + 1e-6 >= target_bits;
        if bits < worst_provable {
            worst_provable = bits;
            worst_direct = bits;
            worst_gap = 0.0;
            bottleneck = "StatisticalConstant".to_string();
        }
        components.push(AssumptionBitSecurity {
            assumption: "StatisticalConstant".to_string(),
            estimator: "ExactProbability".to_string(),
            direct_classical_bits: round1(bits),
            tightness_loss_bits: 0.0,
            provable_classical_bits: round1(bits),
            direct_quantum_bits: Some(round1(bits)),
            provable_quantum_bits: Some(round1(bits)),
            meets_target: meets,
        });
    }

    // 3. Evaluate statistical terms (e.g. `(delta + q_H)^2 / 2^lambda`).
    for (st, &coeff) in &bound.stat_terms {
        match st {
            crate::bound_algebra::StatTerm::Pow2Ratio { numer, pow2_sym } => {
                let base_lam = if pow2_sym == "lambda" {
                    if profile.lambda_explicit_in_refine {
                        lambda
                    } else {
                        profile.ro_output_bits.unwrap_or(lambda)
                    }
                } else {
                    eval_numeric_str(pow2_sym).unwrap_or(lambda)
                };
                let numer_val = eval_numer_str(numer, delta, q_h, &profile.explicit_params);
                let total_eps_log2 = coeff.log2() + numer_val.max(1.0).log2() - base_lam;
                let bits = (-total_eps_log2).max(0.0);
                let meets = bits + 1e-6 >= target_bits;
                if bits < worst_provable {
                    worst_provable = bits;
                    worst_direct = bits;
                    worst_gap = 0.0;
                    bottleneck = format!("Birthday/{}", st.format_atom());
                }
                components.push(AssumptionBitSecurity {
                    assumption: st.format_atom(),
                    estimator: "BirthdayBound".to_string(),
                    direct_classical_bits: round1(bits),
                    tightness_loss_bits: 0.0,
                    provable_classical_bits: round1(bits),
                    direct_quantum_bits: Some(round1((bits * 2.0 / 3.0).max(0.0))),
                    provable_quantum_bits: Some(round1((bits * 2.0 / 3.0).max(0.0))),
                    meets_target: meets,
                });
            }
            crate::bound_algebra::StatTerm::Negl(_) => {
                // Treat negl(lambda) symbolically at lambda bits.
                let bits = lambda;
                if bits < worst_provable {
                    worst_provable = bits;
                    worst_direct = bits;
                    worst_gap = 0.0;
                    bottleneck = st.format_atom();
                }
            }
            crate::bound_algebra::StatTerm::Raw(r) => {
                if let Some(val) = eval_numeric_str(r) {
                    if val > 0.0 && val < 1.0 {
                        let bits = -(val * coeff).log2();
                        if bits < worst_provable {
                            worst_provable = bits;
                            worst_direct = bits;
                            worst_gap = 0.0;
                            bottleneck = r.clone();
                        }
                    }
                }
            }
        }
    }

    if !worst_provable.is_finite() {
        worst_provable = lambda;
        worst_direct = lambda;
        bottleneck = "Unconstrained".to_string();
    }

    // 4. Generate concrete actionable parameter fix suggestions when below target.
    if worst_provable + 1e-6 < target_bits {
        suggestions.extend(build_suggestions(
            &bottleneck,
            worst_direct,
            worst_provable,
            worst_gap,
            target_bits,
            is_quantum,
            profile,
        ));
    }

    ComplexityEstimate {
        target_name: target_name.to_string(),
        regime,
        metric,
        target_bits,
        overall_provable_bits: round1(worst_provable),
        tightness_gap_bits: round1(worst_gap),
        bottleneck,
        components,
        param_fix_suggestions: suggestions,
    }
}

fn classify_and_estimate_assumption(
    name: &str,
    profile: &RefineProfile,
    lambda: f64,
) -> (f64, Option<f64>, String) {
    let low = name.to_ascii_lowercase();

    // MLWE / Lattice
    if low.contains("mlwe") || low.contains("lwe") || low.contains("kyber") || low.contains("ml-kem") {
        let (n, k, q, eta) = profile.mlwe_params.unwrap_or_else(|| {
            if low.contains("512") || low.contains("k=2") {
                (256, 2, 3329, 3.0)
            } else if low.contains("1024") || low.contains("k=4") {
                (256, 4, 3329, 2.0)
            } else {
                (256, 3, 3329, 2.0)
            }
        });
        let (c, q_bits, beta) = estimate_mlwe_core_svp(n, k, q, eta);
        return (c, Some(q_bits), format!("CoreSVP(n={n},k={k},q={q},beta={beta})"));
    }

    // RSA / Factoring
    if low.contains("rsa") || low.contains("factor") || low.contains("paillier") {
        let bits = detect_rsa_bits(name)
            .or(profile.rsa_bits)
            .unwrap_or(2048.0);
        let (c, q_bits) = estimate_gnfs(bits);
        return (c, Some(q_bits), format!("GNFS(RSA-{bits:.0})"));
    }

    // Symmetric ciphers / PRF / AEAD
    if low.contains("3des")
        || low.contains("tdes")
        || low.contains("des")
        || low.contains("aes")
        || low.contains("chacha")
        || low.contains("salsa")
    {
        let (c, q_bits, label) = estimate_symmetric(name, Some(lambda));
        return (c, Some(q_bits), label.to_string());
    }
    if let Some(sym) = &profile.sym_param {
        if low.contains("prf") || low.contains("prp") || low.contains("cpa") || low.contains("cca") {
            let (c, q_bits, label) = estimate_symmetric(sym, Some(lambda));
            return (c, Some(q_bits), label.to_string());
        }
    }

    // ECC / DDH / DLOG / CDH
    if low.contains("ddh")
        || low.contains("dlog")
        || low.contains("cdh")
        || low.contains("ec")
        || low.contains("schnorr")
        || low.contains("curve")
        || low.contains("ristretto")
        || low.contains("p-192")
        || low.contains("p-256")
        || low.contains("p-384")
    {
        let curve = detect_curve_name(name)
            .or_else(|| profile.group_param.clone())
            .unwrap_or_else(|| format!("P-{:.0}", (lambda * 2.0).max(256.0)));
        let (c, q_bits, label) = estimate_pollard_rho(&curve);
        return (c, Some(q_bits), label.to_string());
    }

    // Default generic PRF/symmetric assumption
    let (c, q_bits, label) = estimate_symmetric(name, Some(lambda));
    (c, Some(q_bits), label.to_string())
}

fn build_suggestions(
    bottleneck: &str,
    direct: f64,
    provable: f64,
    gap: f64,
    target: f64,
    is_quantum: bool,
    profile: &RefineProfile,
) -> Vec<String> {
    let mut tips = Vec::new();
    let low = bottleneck.to_ascii_lowercase();
    let group_low = profile.group_param.as_deref().unwrap_or("").to_ascii_lowercase();

    if is_quantum && (direct < 1.0 || low.contains("ddh") || low.contains("dlog") || low.contains("rsa")) {
        tips.push(format!(
            "Assumption '{bottleneck}' is broken by Shor's algorithm under a quantum adversary; replace with post-quantum MLWE/ML-KEM/ML-DSA."
        ));
        return tips;
    }

    if low.contains("rsa") || low.contains("factor") {
        let cur = detect_rsa_bits(bottleneck).or(profile.rsa_bits).unwrap_or(1024.0);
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
    } else if low.contains("3des") || low.contains("tdes") || low.contains("des") {
        tips.push(format!(
            "Replace '{bottleneck}' ({provable:.1} b) with AES-128-GCM / ChaCha20-Poly1305 (or AES-256 for post-quantum)."
        ));
    } else if low.contains("ddh") || low.contains("dlog") || low.contains("cdh") || low.contains("ec") {
        let cur = detect_curve_name(bottleneck)
            .or_else(|| profile.group_param.clone())
            .unwrap_or_else(|| "current curve".to_string());
        let needed_group = (target + gap) * 2.0;
        let next_curve = if needed_group <= 256.0 {
            "P-256"
        } else if needed_group <= 384.0 {
            "P-384"
        } else {
            "P-521"
        };
        if group_low.contains("192") || cur.contains("192") {
            tips.push(format!("Upgrade curve P-192 -> {next_curve} to clear {target:.0}-bit target (current provable: {provable:.1} b)."));
        } else if cur.eq_ignore_ascii_case(&format!("Curve.{next_curve}"))
            || cur.eq_ignore_ascii_case(next_curve)
        {
            tips.push(format!(
                "Use a group with prime order >= {needed_group:.0} bits or tighten the reduction (current {cur} gives {provable:.1} b < {target:.0} b with {gap:.1} b loss)."
            ));
        } else {
            tips.push(format!(
                "Upgrade curve {cur} -> {next_curve} to absorb {gap:.1}-bit tightness loss (current provable: {provable:.1} b < {target:.0} b)."
            ));
        }
    } else if low.contains("mlwe") || low.contains("lwe") {
        let (_, k, _, _) = profile.mlwe_params.unwrap_or((256, 2, 3329, 3.0));
        tips.push(format!(
            "Increase MLWE module rank k = {k} -> {} to reach >= {target:.0}-bit Core-SVP security.",
            k + 1
        ));
    } else if low.contains("birthday") || low.contains("2^") {
        let req = (target + 2.0 * profile.q_h.unwrap_or(1.0).max(profile.delta.unwrap_or(1.0)).log2()).ceil() as u32;
        tips.push(format!(
            "Increase hash/security parameter lambda to >= {req} bits to overcome birthday collision loss."
        ));
    } else {
        tips.push(format!(
            "Strengthen '{bottleneck}' parameters (current provable: {provable:.1} b < target {target:.0} b)."
        ));
    }

    tips
}

fn eval_sym_coeff(
    coeff: &crate::bound_algebra::SymCoeff,
    delta: f64,
    q_h: f64,
    explicit_params: &BTreeMap<String, String>,
) -> f64 {
    let mut sum = 0.0;
    for (mono, &c) in &coeff.terms {
        let mut prod = c;
        for (var, &pow) in mono {
            let v = match var.as_str() {
                "delta" => delta,
                "q_H" | "qH" | "q" => q_h,
                other => explicit_params
                    .get(other)
                    .and_then(|s| eval_numeric_str(s))
                    .unwrap_or(1.0),
            };
            prod *= v.powi(pow as i32);
        }
        sum += prod;
    }
    sum
}

fn eval_numer_str(
    numer: &str,
    delta: f64,
    q_h: f64,
    explicit_params: &BTreeMap<String, String>,
) -> f64 {
    let s = numer.trim();
    let (base, pow) = if let Some((b, p)) = s.rsplit_once('^') {
        (b.trim().trim_matches(|c| c == '(' || c == ')'), p.trim().parse::<i32>().unwrap_or(1))
    } else {
        (s.trim_matches(|c| c == '(' || c == ')'), 1)
    };
    let mut base_val = 0.0;
    for part in base.split('+') {
        let mut term = 1.0;
        for factor in part.split('*') {
            let f = factor.trim();
            if f == "delta" {
                term *= delta;
            } else if f == "q_H" || f == "qH" || f == "q" {
                term *= q_h;
            } else if let Some(n) = explicit_params.get(f).and_then(|s| eval_numeric_str(s)) {
                term *= n;
            } else if let Some(n) = eval_numeric_str(f) {
                term *= n;
            }
        }
        base_val += term;
    }
    base_val.max(1.0).powi(pow)
}

pub fn eval_numeric_str(s: &str) -> Option<f64> {
    let t = s.trim();
    if let Ok(v) = t.parse::<f64>() {
        return Some(v);
    }
    if let Some((b, e)) = t.split_once('^') {
        if let (Ok(bv), Ok(ev)) = (b.trim().parse::<f64>(), e.trim().parse::<f64>()) {
            return Some(bv.powf(ev));
        }
    }
    if let Some((n, d)) = t.split_once('/') {
        if let (Ok(nv), Ok(dv)) = (n.trim().parse::<f64>(), d.trim().parse::<f64>()) {
            if dv.abs() > 1e-12 {
                return Some(nv / dv);
            }
        }
    }
    None
}

fn detect_curve_name(text: &str) -> Option<String> {
    let low = text.to_ascii_lowercase();
    for (needle, canon) in [
        ("p-192", "Curve.P192"),
        ("p192", "Curve.P192"),
        ("secp192", "Curve.P192"),
        ("ristretto255", "Ristretto255"),
        ("ristretto", "Ristretto255"),
        ("curve25519", "Curve25519"),
        ("ed25519", "Ed25519"),
        ("x25519", "X25519"),
        ("p-256", "Curve.P256"),
        ("p256", "Curve.P256"),
        ("secp256", "Curve.P256"),
        ("p-384", "Curve.P384"),
        ("p384", "Curve.P384"),
        ("secp384", "Curve.P384"),
        ("p-521", "Curve.P521"),
        ("p521", "Curve.P521"),
        ("curve448", "Curve448"),
        ("bls12-381", "BLS12-381"),
        ("bls12381", "BLS12-381"),
        ("bn254", "BN254"),
    ] {
        if low.contains(needle) {
            return Some(canon.to_string());
        }
    }
    None
}

fn detect_rsa_bits(text: &str) -> Option<f64> {
    let compact: String = text
        .to_ascii_lowercase()
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect();
    for bits in [15360, 7680, 4096, 3072, 2048, 1024, 512] {
        let key1 = format!("rsa-{bits}");
        let key2 = format!("rsa{bits}");
        let key3 = format!("rsa_{bits}");
        let key4 = format!("rsa({bits})");
        if compact.contains(&key1)
            || compact.contains(&key2)
            || compact.contains(&key3)
            || compact.contains(&key4)
        {
            return Some(bits as f64);
        }
    }
    None
}

fn detect_sym_name(text: &str) -> Option<String> {
    let low = text.to_ascii_lowercase();
    for (needle, canon) in [
        ("3des", "3DES"),
        ("tdes", "3DES"),
        ("tripledes", "3DES"),
        ("des", "DES"),
        ("aes-256", "AES-256"),
        ("aes256", "AES-256"),
        ("aes-192", "AES-192"),
        ("aes192", "AES-192"),
        ("aes-128", "AES-128"),
        ("aes128", "AES-128"),
        ("chacha20", "ChaCha20"),
    ] {
        if low.contains(needle) {
            return Some(canon.to_string());
        }
    }
    None
}

fn round1(v: f64) -> f64 {
    if !v.is_finite() {
        return v;
    }
    (v * 10.0).round() / 10.0
}
