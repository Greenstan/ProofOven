use std::collections::{BTreeMap, BTreeSet};
use std::f64::consts::LN_2;

use proofoven_syntax::{Expr, Span, Stmt, TopDecl};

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
    pub algebra_order_bits: Option<f64>,
    pub algebra_secparam: Option<f64>,
    pub algebra_ambiguous_bare_ints: Vec<(String, f64, Span)>,
    pub rsa_bits: Option<f64>,
    pub sym_param: Option<String>,
    pub mlwe_params: Option<(u32, u32, u32, f64)>, // (n, k, q, eta)
    pub param_n: Option<u32>,
    pub param_k: Option<u32>,
    pub param_q: Option<u64>,
    pub param_eta: Option<f64>,
    pub param_sigma: Option<f64>,
    pub param_beta_sis: Option<f64>,
    pub explicit_params: BTreeMap<String, String>,
    pub estimators: BTreeMap<String, String>,
    pub declared_assumptions: BTreeSet<String>,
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
                    if let Expr::Map(entries) = &value.node {
                        for (k, v) in entries {
                            let lhs = format_expr_compact(&k.node).trim().trim_matches('"').to_string();
                            let rhs = format_expr_compact(&v.node).trim().trim_matches('"').to_string();
                            if !lhs.is_empty() && !rhs.is_empty() {
                                prof.estimators.insert(lhs, rhs);
                            }
                        }
                    } else if text.starts_with("estimators:") {
                        // Parser stores `"estimators:<count>"` for block syntax; recover exact lines from source slice.
                        if s.span.start < s.span.end && s.span.end <= source.len() {
                            let slice = &source[s.span.start..s.span.end];
                            for line in slice.lines().skip(1) {
                                prof.parse_estimator_entry(line);
                            }
                        }
                    } else {
                        // Inline form: e.g. `estimators: SIS = CoreSVP(n=256, k=6, q=8380417), NTCF = ML-KEM-768`
                        prof.parse_estimators_inline(&text);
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
        // Pass 1: extract module/secparam defaults so `lambda` is resolved before inspecting `algebra`.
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
                TopDecl::SecParam { name, default } => {
                    if let Some(def) = default {
                        if name == "lambda" && self.lambda.is_none() {
                            self.lambda = eval_numeric_str(&format_expr_compact(&def.node));
                        }
                    }
                }
                TopDecl::Assumption { name, .. } => {
                    let base = name
                        .split('(')
                        .next()
                        .unwrap_or(name)
                        .trim()
                        .to_ascii_lowercase();
                    if !base.is_empty() {
                        self.declared_assumptions.insert(base);
                    }
                }
                _ => {}
            }
        }

        // Pass 2: extract stub RO output width and algebra group/order parameters.
        for decl in decls {
            match &decl.node {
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
                TopDecl::Algebra {
                    name,
                    params,
                    bounds,
                    alias,
                    ..
                } => {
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
                    self.parse_prime_order_group_bounds(name, bounds, decl.span);
                }
                _ => {}
            }
        }
    }

    fn parse_prime_order_group_bounds(&mut self, alg_name: &str, bounds: &[String], span: Span) {
        for bound in bounds {
            let trimmed = bound.trim();
            let Some(pos) = trimmed.find("PrimeOrderGroup") else {
                continue;
            };
            let rest = &trimmed[pos + "PrimeOrderGroup".len()..];
            let Some(lp) = rest.find('(') else {
                continue;
            };
            let Some(rp) = rest.rfind(')') else {
                continue;
            };
            if rp <= lp {
                continue;
            }
            let inner = rest[lp + 1..rp].trim();
            if inner.is_empty() {
                continue;
            }
            for item in inner.split(',') {
                let arg = item.trim();
                if arg.is_empty() {
                    continue;
                }
                if let Some((k, v)) = arg.split_once('=') {
                    let key = k.trim();
                    let val = v.trim();
                    match key {
                        "order_bits" => {
                            if let Some(num) = eval_numeric_str(val) {
                                self.algebra_order_bits = Some(num);
                            }
                        }
                        "secparam" => {
                            if val == "lambda" {
                                self.algebra_secparam = Some(self.lambda.unwrap_or(128.0));
                            } else if let Some(num) = eval_numeric_str(val) {
                                self.algebra_secparam = Some(num);
                            }
                        }
                        _ => {}
                    }
                } else if let Some(num) = eval_numeric_str(arg) {
                    // Bare integer literal like `PrimeOrderGroup(192)` is ambiguous between
                    // security parameter and subgroup order bits (`PrimeOrderGroup(lambda)` is NOT!).
                    let already = self
                        .algebra_ambiguous_bare_ints
                        .iter()
                        .any(|(n, v, s)| n == alg_name && (*v - num).abs() < 1e-9 && *s == span);
                    if !already {
                        self.algebra_ambiguous_bare_ints
                            .push((alg_name.to_string(), num, span));
                    }
                    if num >= 160.0 && self.algebra_order_bits.is_none() {
                        self.algebra_order_bits = Some(num);
                    }
                }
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
                    "n" => {
                        if let Some(nv) = eval_numeric_str(val) {
                            let n_u32 = nv.round().max(1.0) as u32;
                            self.param_n = Some(n_u32);
                            self.update_mlwe(Some(n_u32), None, None, None);
                        }
                    }
                    "k" => {
                        if let Some(kv) = eval_numeric_str(val) {
                            let k_u32 = kv.round().max(1.0) as u32;
                            self.param_k = Some(k_u32);
                            self.update_mlwe(None, Some(k_u32), None, None);
                        }
                    }
                    "q" => {
                        if let Some(qv) = eval_numeric_str(val) {
                            let q_u64 = qv.round().max(2.0) as u64;
                            self.param_q = Some(q_u64);
                            self.update_mlwe(None, None, Some(q_u64.min(u32::MAX as u64) as u32), None);
                        }
                    }
                    "eta" => {
                        if let Some(ev) = eval_numeric_str(val) {
                            self.param_eta = Some(ev);
                            self.update_mlwe(None, None, None, Some(ev));
                        }
                    }
                    "sigma" => {
                        if let Some(sv) = eval_numeric_str(val) {
                            self.param_sigma = Some(sv);
                        }
                    }
                    "beta" | "beta_sis" => {
                        if let Some(bv) = eval_numeric_str(val) {
                            self.param_beta_sis = Some(bv);
                        }
                    }
                    "modulus" | "rsa_bits" | "n_bits" => {
                        if self.rsa_bits.is_none() {
                            if let Some(bits) = eval_numeric_str(val) {
                                self.rsa_bits = Some(bits);
                            }
                        }
                    }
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

    fn parse_estimators_inline(&mut self, raw: &str) {
        let mut s = raw.trim();
        if let Some(stripped) = s.strip_prefix('{') {
            s = stripped.trim();
            if let Some(stripped2) = s.strip_suffix('}') {
                s = stripped2.trim();
            }
        } else if s.ends_with('}') && !s.contains('{') {
            s = s.trim_end_matches('}').trim();
        }
        let mut depth = 0i32;
        let mut start = 0usize;
        for (idx, ch) in s.char_indices() {
            match ch {
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                ',' | ';' if depth <= 0 => {
                    self.parse_estimator_entry(&s[start..idx]);
                    start = idx + ch.len_utf8();
                }
                _ => {}
            }
        }
        if start < s.len() {
            self.parse_estimator_entry(&s[start..]);
        }
    }

    fn parse_estimator_entry(&mut self, raw_line: &str) {
        let without_comment = raw_line.split("//").next().unwrap_or(raw_line).trim();
        let cleaned = without_comment
            .trim_end_matches([',', ';'])
            .trim();
        if cleaned.is_empty() {
            return;
        }
        let pair = split_top_level_kv(cleaned, '=')
            .or_else(|| split_top_level_kv(cleaned, ':'));
        if let Some((lhs, rhs)) = pair {
            let k = lhs.trim().trim_matches('"').to_string();
            let v = rhs.trim().trim_matches('"').to_string();
            if !k.is_empty() && !v.is_empty() {
                self.estimators.insert(k, v);
            }
        }
    }
}

fn split_top_level_kv(s: &str, sep: char) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            c if c == sep && depth == 0 => {
                return Some((&s[..idx], &s[idx + ch.len_utf8()..]));
            }
            _ => {}
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Assumption Tokenization & Shor-Broken Family Classification
// ---------------------------------------------------------------------------

/// Split an assumption identifier into lowercase alphanumeric tokens, respecting
/// both punctuation boundaries (`_`, `-`, `(`, `)`, ...) and CamelCase transitions
/// (e.g. `LatticeTLP` -> `["lattice", "tlp"]`, `SecretPRF` -> `["secret", "prf"]`).
fn assumption_tokens(name: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    for segment in name.split(|c: char| !c.is_ascii_alphanumeric()) {
        if segment.is_empty() {
            continue;
        }
        let chars: Vec<char> = segment.chars().collect();
        let mut start = 0usize;
        for i in 1..chars.len() {
            let prev = chars[i - 1];
            let curr = chars[i];
            let next_is_lower = chars.get(i + 1).is_some_and(|c| c.is_ascii_lowercase());
            let boundary = ((prev.is_ascii_lowercase() || prev.is_ascii_digit())
                && curr.is_ascii_uppercase())
                || (prev.is_ascii_uppercase() && curr.is_ascii_uppercase() && next_is_lower);
            if boundary {
                tokens.push(chars[start..i].iter().collect::<String>().to_ascii_lowercase());
                start = i;
            }
        }
        if start < chars.len() {
            tokens.push(chars[start..].iter().collect::<String>().to_ascii_lowercase());
        }
    }
    tokens
}

fn has_token(tokens: &[String], kw: &str) -> bool {
    tokens.iter().any(|t| t == kw)
}

fn has_token_or_digits(tokens: &[String], kw: &str) -> bool {
    tokens.iter().any(|t| {
        t == kw
            || (t.starts_with(kw)
                && t.len() > kw.len()
                && t[kw.len()..].chars().all(|c| c.is_ascii_digit()))
    })
}

fn has_pq_tlp_qualifier(low: &str, tokens: &[String]) -> bool {
    has_token(tokens, "pq")
        || low.starts_with("pq")
        || low.contains("_pq")
        || low.contains("-pq")
        || low.contains("pq_")
        || low.contains("pq-")
        || low.contains("pqtlp")
        || low.contains("pqvdf")
        || low.contains("lattice")
        || low.contains("lwe")
        || low.contains("mlwe")
        || low.contains("hash")
        || low.contains("post_quantum")
        || low.contains("post-quantum")
        || low.contains("postquantum")
}

fn has_pq_vdf_qualifier(low: &str, tokens: &[String]) -> bool {
    has_pq_tlp_qualifier(low, tokens) || low.contains("stark")
}

/// Returns `true` if `name` belongs to the classical Factoring / RSA / Hidden-Order
/// family broken in polynomial time by Shor's algorithm (`quantum_bits = 0.0`).
fn is_shor_factoring_family(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    let tokens = assumption_tokens(name);

    if low.contains("rsa")
        || low.contains("factor")
        || has_token_or_digits(&tokens, "fact")
        || has_token_or_digits(&tokens, "rsw")
        || low.contains("wesolowski")
        || low.contains("adaptive_root")
        || low.contains("adaptiveroot")
        || low.contains("adaptive-root")
        || low.contains("rabin")
        || low.contains("paillier")
        || has_token_or_digits(&tokens, "qr")
        || low.contains("quadratic_residuosity")
        || low.contains("quadraticresiduosity")
        || low.contains("quadratic-residuosity")
        || has_token_or_digits(&tokens, "dcr")
        || low.contains("composite_residuosity")
        || low.contains("compositeresiduosity")
        || low.contains("composite-residuosity")
        || low.contains("class_group")
        || low.contains("classgroup")
        || low.contains("class-group")
        || low.contains("group_order")
        || low.contains("grouporder")
        || low.contains("group-order")
        || low.contains("hidden_order")
        || low.contains("hiddenorder")
        || low.contains("hidden-order")
    {
        return true;
    }

    if (has_token_or_digits(&tokens, "tlp")
        || low.contains("timelock")
        || low.contains("time_lock")
        || low.contains("time-lock"))
        && !has_pq_tlp_qualifier(&low, &tokens)
    {
        return true;
    }

    if has_token_or_digits(&tokens, "vdf") && !has_pq_vdf_qualifier(&low, &tokens) {
        return true;
    }

    false
}

/// Returns `true` if `name` belongs to the classical Discrete-Log / ECC / Pairing
/// family broken in polynomial time by Shor's algorithm (`quantum_bits = 0.0`).
fn is_shor_dlog_family(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    let tokens = assumption_tokens(name);

    low.contains("ddh")
        || low.contains("dlog")
        || low.contains("cdh")
        || low.contains("ecdh")
        || low.contains("ecdsa")
        || low.contains("ecdlp")
        || has_token_or_digits(&tokens, "ecc")
        || low.contains("elgamal")
        || low.contains("el_gamal")
        || low.contains("schnorr")
        || has_token_or_digits(&tokens, "bls")
        || low.contains("bls12")
        || low.contains("sxdh")
        || low.contains("pairing")
        || low.contains("bilinear")
        || low.contains("gap_dh")
        || low.contains("gapdh")
        || low.contains("gap-dh")
        || low.contains("curve")
        || low.contains("ristretto")
        || low.contains("ed25519")
        || low.contains("x25519")
        || low.contains("secp256")
        || low.contains("secp384")
        || low.contains("secp192")
        || low.contains("p-192")
        || low.contains("p192")
        || low.contains("p-256")
        || low.contains("p256")
        || low.contains("p-384")
        || low.contains("p384")
        || low.contains("p-521")
        || low.contains("p521")
        || low.contains("bn254")
}

/// Returns `true` if the named cryptographic assumption is broken in polynomial time
/// by Shor's quantum algorithm (Factoring / RSA / Hidden-Order OR Discrete-Log / ECC / Pairing).
pub fn is_shor_broken_assumption(name: &str) -> bool {
    is_shor_factoring_family(name) || is_shor_dlog_family(name)
}

fn is_lwe_or_ntcf_family(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    let tokens = assumption_tokens(name);
    low.contains("mlwe")
        || low.contains("rlwe")
        || low.contains("lwe")
        || low.contains("circsmallsecretlwe")
        || low.contains("smallsecretlwe")
        || low.contains("ntcf")
        || has_token_or_digits(&tokens, "tcf")
        || low.contains("clawfree")
        || low.contains("claw_free")
        || low.contains("claw-free")
        || low.contains("kyber")
        || low.contains("ml-kem")
        || low.contains("ml_kem")
        || low.contains("mlkem")
        || low.contains("ntru")
        || low.contains("lattice_tlp")
        || low.contains("latticetlp")
        || low.contains("lattice-tlp")
        || low.contains("pq_tlp")
        || low.contains("pqtlp")
        || low.contains("pq-tlp")
        || low.contains("lwe_tlp")
        || low.contains("lwetlp")
}

fn is_sis_family(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    let tokens = assumption_tokens(name);
    low.contains("msis")
        || low.contains("ringsis")
        || low.contains("ring_sis")
        || low.contains("ring-sis")
        || has_token_or_digits(&tokens, "sis")
        || low.contains("ml-dsa")
        || low.contains("ml_dsa")
        || low.contains("mldsa")
        || low.contains("dilithium")
        || low.contains("falcon")
        || low.contains("fn-dsa")
        || low.contains("fn_dsa")
        || low.contains("fndsa")
}

// ---------------------------------------------------------------------------
// Textbook Cryptanalytic Estimators
// ---------------------------------------------------------------------------

/// Return the prime subgroup order bit-length for a named elliptic curve / group.
pub fn curve_order_bits(curve: &str) -> Option<f64> {
    let low = curve.to_ascii_lowercase();
    if low.contains("p-192") || low.contains("p192") || low.contains("secp192") {
        Some(192.0)
    } else if low.contains("ristretto")
        || low.contains("25519")
        || low.contains("ed25519")
        || low.contains("x25519")
    {
        Some(252.8)
    } else if low.contains("p-256") || low.contains("p256") || low.contains("secp256") {
        Some(256.0)
    } else if low.contains("p-384") || low.contains("p384") || low.contains("secp384") {
        Some(384.0)
    } else if low.contains("p-521") || low.contains("p521") {
        Some(521.0)
    } else if low.contains("448") {
        Some(446.0)
    } else if low.contains("bls12-381") || low.contains("bls12381") {
        Some(255.0)
    } else if low.contains("bn254") {
        Some(254.0)
    } else {
        None
    }
}

/// Pollard-rho bit-security for an elliptic-curve / prime-order group of subgroup order `~2^bits`.
/// Returns `(classical_bits, quantum_shor_bits, label)` making the generic-group model explicit.
pub fn estimate_pollard_rho(curve_or_name: &str) -> (f64, f64, &'static str) {
    let low = curve_or_name.to_ascii_lowercase();
    let (bits, label) = if low.contains("p-192") || low.contains("p192") || low.contains("192") {
        (192.0, "PollardRho/GGM(P-192)")
    } else if low.contains("ristretto") || low.contains("25519") || low.contains("ed25519") || low.contains("x25519") {
        // Prime subgroup order l = 2^252 + ...; sqrt(pi * l / 2) ≈ 2^126.4 ops.
        return (126.4, 0.0, "PollardRho/GGM(Ristretto255)");
    } else if low.contains("p-256") || low.contains("p256") || low.contains("secp256") {
        (256.0, "PollardRho/GGM(P-256)")
    } else if low.contains("p-384") || low.contains("p384") || low.contains("secp384") {
        (384.0, "PollardRho/GGM(P-384)")
    } else if low.contains("p-521") || low.contains("p521") {
        (521.0, "PollardRho/GGM(P-521)")
    } else if low.contains("448") {
        (446.0, "PollardRho/GGM(Curve448)")
    } else if low.contains("bls12-381") || low.contains("bls12381") {
        (255.0, "PollardRho/TNFS(BLS12-381)")
    } else if low.contains("bn254") {
        return (100.0, 0.0, "TNFS(BN254)");
    } else {
        (256.0, "PollardRho/GGM(256-bit)")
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

/// Core-SVP screening estimator for SIS / Module-SIS `(n, k, q, beta_sis)`.
///
/// Uses the Micciancio-Regev / Gama-Nguyen BKZ attack model with Chen-Nguyen root Hermite
/// factor `ln_delta_beta(beta)`: an attack with BKZ blocksize `beta` finds a short nonzero
/// vector of Euclidean norm `<= beta_sis` when
/// `2 * sqrt((n * k) * ln(q) * ln_delta_beta(beta)) <= ln(beta_sis)`.
///
/// Costs are scored with BDGL16 classical (`0.292 * beta`) and Laarhoven quantum
/// (`0.265 * beta`) Core-SVP models. Returns `(classical_bits, quantum_bits, bkz_beta)`.
pub fn estimate_sis_core_svp(n: u32, k: u32, q: u64, beta_sis: f64) -> (f64, f64, u32) {
    if q <= 2 || n == 0 || k == 0 || beta_sis >= q as f64 {
        // Trivial vector `(q, 0, ..., 0)` solves SIS in polynomial time when `beta_sis >= q`.
        return (0.0, 0.0, 2);
    }
    let d_row = (n as f64) * (k as f64);
    let ln_q = (q as f64).ln();
    let ln_target = beta_sis.max(2.0).ln();

    // Find the smallest BKZ block size `beta` in `[2, 4096]` where the attack succeeds.
    let succeeds = |beta: usize| -> bool {
        let ln_delta = proofoven_estimators::lwe::ln_delta_beta(beta);
        let lhs = 2.0 * (d_row * ln_q * ln_delta).sqrt();
        lhs <= ln_target
    };

    let mut lo = 2usize;
    let mut hi = 4096usize;
    if !succeeds(hi) {
        let classical = 0.292 * (hi as f64);
        let quantum = 0.265 * (hi as f64);
        return (classical, quantum, hi as u32);
    }
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if succeeds(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let best_beta = lo as u32;
    let classical = 0.292 * (best_beta as f64);
    let quantum = 0.265 * (best_beta as f64);
    (classical, quantum, best_beta)
}

/// Estimate custom LWE parameters `(n_total, q, sigma)` via `proofoven-estimators` Core-SVP.
fn estimate_lwe_params_core_svp(n_total: usize, q: u64, sigma: f64) -> (f64, f64, u32) {
    let params = proofoven_estimators::lwe::LweParams {
        n: n_total.max(16),
        q: q.max(3),
        sigma: sigma.max(0.5),
        m: n_total.max(16),
        secret_sigma: sigma.max(0.5),
        name: format!("LWE(n={n_total},q={q})"),
    };
    let est = proofoven_estimators::lwe::estimate_lwe(
        &params,
        128.0,
        proofoven_estimators::SecurityMetric::BrFixed,
        false,
    );
    let bkz = est
        .attacks
        .iter()
        .filter_map(|a| a.block_size_beta)
        .min()
        .unwrap_or_else(|| (est.classical_bits / 0.292).round() as usize) as u32;
    (est.classical_bits, est.quantum_bits, bkz)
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
            quantum_mode: is_quantum,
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
            || low.contains("rlwe")
            || low.contains("ntcf");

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
                let q_bits = (bits * 2.0 / 3.0).max(0.0);
                let active_bits = if is_quantum { q_bits } else { bits };
                let meets = active_bits + 1e-6 >= target_bits;
                if active_bits < worst_provable {
                    worst_provable = active_bits;
                    worst_direct = active_bits;
                    worst_gap = 0.0;
                    bottleneck = format!("Birthday/{}", st.format_atom());
                }
                components.push(AssumptionBitSecurity {
                    assumption: st.format_atom(),
                    estimator: "BirthdayBound".to_string(),
                    direct_classical_bits: round1(bits),
                    tightness_loss_bits: 0.0,
                    provable_classical_bits: round1(bits),
                    direct_quantum_bits: Some(round1(q_bits)),
                    provable_quantum_bits: Some(round1(q_bits)),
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
        quantum_mode: is_quantum,
        overall_provable_bits: round1(worst_provable),
        tightness_gap_bits: round1(worst_gap),
        bottleneck,
        components,
        param_fix_suggestions: suggestions,
    }
}

fn lookup_estimator_override<'a>(
    name: &str,
    estimators: &'a BTreeMap<String, String>,
) -> Option<&'a str> {
    if estimators.is_empty() {
        return None;
    }
    if let Some(v) = estimators.get(name) {
        return Some(v.as_str());
    }
    let name_low = name.to_ascii_lowercase();
    let name_base = name_low.split('(').next().unwrap_or(&name_low).trim();
    // 1. Exact case-insensitive match
    for (k, v) in estimators {
        if k.trim().eq_ignore_ascii_case(name) {
            return Some(v.as_str());
        }
    }
    // 2. Base-name match (e.g. `SIS` matches `SIS(n, q)`, `DDH(G)` matches `DDH`)
    for (k, v) in estimators {
        let k_low = k.trim().to_ascii_lowercase();
        let k_base = k_low.split('(').next().unwrap_or(&k_low).trim();
        if k_base == name_base {
            return Some(v.as_str());
        }
    }
    // 3. Prefix token match (e.g. `NTCF` matches `NTCF_HardcoreBit`)
    for (k, v) in estimators {
        let k_low = k.trim().to_ascii_lowercase();
        let k_base = k_low.split('(').next().unwrap_or(&k_low).trim();
        if !k_base.is_empty() && name_base.starts_with(k_base) {
            let rest = &name_base[k_base.len()..];
            if rest.is_empty() || rest.starts_with('_') || rest.starts_with('-') {
                return Some(v.as_str());
            }
        }
    }
    None
}

fn parse_directive_args(raw_args: &str) -> (BTreeMap<String, String>, Vec<String>) {
    let mut kv = BTreeMap::new();
    let mut pos = Vec::new();
    for item in raw_args.split(',') {
        let trimmed = item.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some((k, v)) = trimmed.split_once('=').or_else(|| trimmed.split_once(':')) {
            kv.insert(k.trim().to_ascii_lowercase(), v.trim().to_string());
        } else {
            pos.push(trimmed.to_string());
        }
    }
    (kv, pos)
}

fn eval_estimator_override(
    spec: &str,
    name: &str,
    profile: &RefineProfile,
    lambda: f64,
) -> Option<(f64, Option<f64>, String)> {
    let trimmed = spec.trim();
    if trimmed.is_empty() {
        return None;
    }

    // Parse optional `FuncName(args...)` form.
    let (head_raw, args_raw) = if let Some(lp) = trimmed.find('(') {
        let rp = trimmed.rfind(')').unwrap_or(trimmed.len());
        (&trimmed[..lp], Some(&trimmed[lp + 1..rp]))
    } else {
        (trimmed, None)
    };
    let head_norm = head_raw
        .trim()
        .to_ascii_lowercase()
        .replace(['_', ' '], "-");

    // 1. Named presets (ML-KEM-*, ML-DSA-*, LWE-128/192/256, SLH-DSA-*, McEliece, MQ, LPN, etc.)
    if args_raw.is_none() {
        match head_norm.as_str() {
            "ml-kem-512" | "kyber-512" | "kyber512" => {
                let (c, q, b) = estimate_mlwe_core_svp(256, 2, 3329, 3.0);
                return Some((c, Some(q), format!("CoreSVP(ML-KEM-512,beta={b})")));
            }
            "ml-kem-768" | "kyber-768" | "kyber768" => {
                let (c, q, b) = estimate_mlwe_core_svp(256, 3, 3329, 2.0);
                return Some((c, Some(q), format!("CoreSVP(ML-KEM-768,beta={b})")));
            }
            "ml-kem-1024" | "kyber-1024" | "kyber1024" => {
                let (c, q, b) = estimate_mlwe_core_svp(256, 4, 3329, 2.0);
                return Some((c, Some(q), format!("CoreSVP(ML-KEM-1024,beta={b})")));
            }
            "ml-dsa-44" | "dilithium-2" | "dilithium2" => {
                let est = proofoven_estimators::estimate_by_name(
                    "ml-dsa-44",
                    128.0,
                    proofoven_estimators::SecurityMetric::BrFixed,
                    false,
                )?;
                return Some((est.classical_bits, Some(est.quantum_bits), "CoreSVP(ML-DSA-44)".to_string()));
            }
            "ml-dsa-65" | "dilithium-3" | "dilithium3" => {
                let est = proofoven_estimators::estimate_by_name(
                    "ml-dsa-65",
                    128.0,
                    proofoven_estimators::SecurityMetric::BrFixed,
                    false,
                )?;
                return Some((est.classical_bits, Some(est.quantum_bits), "CoreSVP(ML-DSA-65)".to_string()));
            }
            "ml-dsa-87" | "dilithium-5" | "dilithium5" => {
                let est = proofoven_estimators::estimate_by_name(
                    "ml-dsa-87",
                    128.0,
                    proofoven_estimators::SecurityMetric::BrFixed,
                    false,
                )?;
                return Some((est.classical_bits, Some(est.quantum_bits), "CoreSVP(ML-DSA-87)".to_string()));
            }
            "lwe-128" => {
                let (c, q, b) = estimate_lwe_params_core_svp(512, 3329, 3.2);
                return Some((c, Some(q), format!("LWE-CoreSVP(LWE-128,beta={b})")));
            }
            "lwe-192" => {
                let (c, q, b) = estimate_lwe_params_core_svp(768, 3329, 3.2);
                return Some((c, Some(q), format!("LWE-CoreSVP(LWE-192,beta={b})")));
            }
            "lwe-256" => {
                let (c, q, b) = estimate_lwe_params_core_svp(1024, 3329, 3.2);
                return Some((c, Some(q), format!("LWE-CoreSVP(LWE-256,beta={b})")));
            }
            "pollardrho" | "pollard-rho" => {
                if let Some(curve) = detect_curve_name(name).or_else(|| profile.group_param.clone()) {
                    let (c, q, lbl) = estimate_pollard_rho(&curve);
                    return Some((c, Some(q), lbl.to_string()));
                }
                if let Some(order_bits) = profile.algebra_order_bits {
                    return Some((
                        0.5 * order_bits,
                        Some(0.0),
                        format!("PollardRho/GGM({order_bits:.0}-bit)"),
                    ));
                }
                let curve = format!("P-{:.0}", (lambda * 2.0).max(256.0));
                let (c, q, lbl) = estimate_pollard_rho(&curve);
                return Some((c, Some(q), lbl.to_string()));
            }
            "gnfs" => {
                let bits = detect_rsa_bits(name).or(profile.rsa_bits).unwrap_or(2048.0);
                let (c, q) = estimate_gnfs(bits);
                return Some((c, Some(q), format!("GNFS({bits:.0})")));
            }
            "aes-256" | "aes256" | "aes-192" | "aes192" | "aes-128" | "aes128" | "chacha20"
            | "3des" | "tdes" | "des" => {
                let (c, q, lbl) = estimate_symmetric(&head_norm, Some(lambda));
                return Some((c, Some(q), lbl.to_string()));
            }
            _ => {
                if let Some(est) = proofoven_estimators::estimate_by_name(
                    &head_norm,
                    128.0,
                    proofoven_estimators::SecurityMetric::BrFixed,
                    false,
                ) {
                    return Some((
                        est.classical_bits,
                        Some(est.quantum_bits),
                        format!("Estimator({})", est.scheme),
                    ));
                }
            }
        }
    }

    // 2. Parameterized directives
    let (kv, pos) = args_raw.map(parse_directive_args).unwrap_or_default();
    let get_num = |keys: &[&str], pos_idx: usize| -> Option<f64> {
        for k in keys {
            if let Some(v) = kv.get(*k) {
                if let Some(n) = eval_numeric_str(v) {
                    return Some(n);
                }
            }
        }
        pos.get(pos_idx).and_then(|s| eval_numeric_str(s))
    };

    match head_norm.as_str() {
        "coresvp" | "core-svp" | "mlwe" | "rlwe" | "lwe" | "lattice" => {
            let has_sigma = kv.contains_key("sigma")
                || (head_norm == "lwe" && !kv.contains_key("k") && !kv.contains_key("eta"));
            if has_sigma && !kv.contains_key("k") {
                let n_dim = get_num(&["n", "dim"], 0)
                    .map(|v| v.round().max(16.0) as usize)
                    .unwrap_or(768);
                let q = get_num(&["q", "modulus"], 1)
                    .map(|v| v.round().max(3.0) as u64)
                    .unwrap_or(3329);
                let sigma = get_num(&["sigma", "s", "noise"], 2).unwrap_or(2.0);
                let (c, q_bits, beta) = estimate_lwe_params_core_svp(n_dim, q, sigma);
                return Some((
                    c,
                    Some(q_bits),
                    format!("LWE-CoreSVP(n={n_dim},q={q},sigma={sigma:.2},beta={beta})"),
                ));
            }
            let n = get_num(&["n", "ring"], 0)
                .map(|v| v.round().max(16.0) as u32)
                .unwrap_or(256);
            let k = get_num(&["k", "rank"], 1)
                .map(|v| v.round().max(1.0) as u32)
                .unwrap_or(if n >= 512 { 1 } else { 3 });
            let q = get_num(&["q", "modulus"], 2)
                .map(|v| v.round().max(3.0) as u64)
                .unwrap_or(3329);
            let eta = get_num(&["eta", "noise"], 3).unwrap_or(2.0);
            if n == 256 && q == 3329 && (2..=4).contains(&k) {
                let (c, q_bits, beta) = estimate_mlwe_core_svp(n, k, q as u32, eta);
                return Some((
                    c,
                    Some(q_bits),
                    format!("CoreSVP(n={n},k={k},q={q},eta={eta:.1},beta={beta})"),
                ));
            }
            let sigma = kv
                .get("sigma")
                .and_then(|s| eval_numeric_str(s))
                .unwrap_or_else(|| (eta / 2.0).max(0.5).sqrt());
            let (c, q_bits, beta) = estimate_lwe_params_core_svp((n * k) as usize, q, sigma);
            Some((
                c,
                Some(q_bits),
                format!("CoreSVP(n={n},k={k},q={q},beta={beta})"),
            ))
        }
        "sis" | "msis" | "ring-sis" | "ringsis" => {
            let n = get_num(&["n", "ring"], 0)
                .map(|v| v.round().max(16.0) as u32)
                .unwrap_or(256);
            let k = get_num(&["k", "rank"], 1)
                .map(|v| v.round().max(1.0) as u32)
                .unwrap_or(if kv.contains_key("k") { 6 } else if n >= 512 { 1 } else { 6 });
            let q = get_num(&["q", "modulus"], 2)
                .map(|v| v.round().max(3.0) as u64)
                .unwrap_or(8_380_417);
            let beta_sis = get_num(&["beta", "beta_sis", "bound", "norm"], 3).unwrap_or(262_144.0);
            let (c, q_bits, bkz) = estimate_sis_core_svp(n, k, q, beta_sis);
            Some((
                c,
                Some(q_bits),
                format!("SIS-CoreSVP(n={n},k={k},q={q},beta_sis={beta_sis:.0},bkz={bkz})"),
            ))
        }
        "gnfs" | "rsa" | "factoring" => {
            let bits = get_num(&["bits", "n", "modulus"], 0)
                .or_else(|| args_raw.and_then(detect_rsa_bits))
                .or(profile.rsa_bits)
                .unwrap_or(2048.0);
            let (c, q_bits) = estimate_gnfs(bits);
            Some((c, Some(q_bits), format!("GNFS({bits:.0})")))
        }
        "pollardrho" | "pollard-rho" | "ecdlp" | "dlog" => {
            if let Some(curve) = kv
                .get("curve")
                .or_else(|| kv.get("g"))
                .or_else(|| pos.first())
                .cloned()
                .or_else(|| detect_curve_name(name))
                .or_else(|| profile.group_param.clone())
            {
                let (c, q_bits, lbl) = estimate_pollard_rho(&curve);
                return Some((c, Some(q_bits), lbl.to_string()));
            }
            if let Some(order_bits) = profile.algebra_order_bits {
                return Some((
                    0.5 * order_bits,
                    Some(0.0),
                    format!("PollardRho/GGM({order_bits:.0}-bit)"),
                ));
            }
            let curve = format!("P-{:.0}", (lambda * 2.0).max(256.0));
            let (c, q_bits, lbl) = estimate_pollard_rho(&curve);
            Some((c, Some(q_bits), lbl.to_string()))
        }
        "grover" | "symmetric" | "sym" => {
            if let Some(bits) = get_num(&["bits", "lambda", "k", "key"], 0) {
                return Some((
                    bits,
                    Some(0.5 * bits),
                    format!("Grover/Symmetric({bits:.0}-bit)"),
                ));
            }
            if let Some(arg) = args_raw {
                let (c, q_bits, lbl) = estimate_symmetric(arg, Some(lambda));
                return Some((c, Some(q_bits), lbl.to_string()));
            }
            let (c, q_bits, lbl) = estimate_symmetric(name, Some(lambda));
            Some((c, Some(q_bits), lbl.to_string()))
        }
        _ => None,
    }
}

fn is_quantum_physical_assumption(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    let tokens = assumption_tokens(name);
    low.contains("nocloning")
        || low.contains("no_cloning")
        || low.contains("tsirelson")
        || low.contains("hiddensubspace")
        || low.contains("hidden_subspace")
        || low.contains("cosetmonogamy")
        || low.contains("coset_monogamy")
        || low.contains("unclonable")
        || low.contains("copy_protection")
        || low.contains("copyprotection")
        || low.contains("entanglement")
        || has_token(&tokens, "chsh")
        || has_token(&tokens, "bell")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EstimatorDirectiveFamily {
    Lattice,
    GroupDlog,
    FactoringRsa,
    Symmetric,
    Other,
}

fn classify_estimator_directive_family(est_spec: &str) -> EstimatorDirectiveFamily {
    let trimmed = est_spec.trim();
    if trimmed.is_empty() {
        return EstimatorDirectiveFamily::Other;
    }
    let head_raw = trimmed.split('(').next().unwrap_or(trimmed);
    let head_norm = head_raw
        .trim()
        .to_ascii_lowercase()
        .replace(['_', ' '], "-");

    if matches!(
        head_norm.as_str(),
        "coresvp"
            | "core-svp"
            | "bkz"
            | "lattice"
            | "lwe"
            | "mlwe"
            | "rlwe"
            | "sis"
            | "msis"
            | "ring-sis"
            | "ringsis"
            | "ml-kem-512"
            | "ml-kem-768"
            | "ml-kem-1024"
            | "kyber-512"
            | "kyber-768"
            | "kyber-1024"
            | "kyber512"
            | "kyber768"
            | "kyber1024"
            | "ml-dsa-44"
            | "ml-dsa-65"
            | "ml-dsa-87"
            | "dilithium-2"
            | "dilithium-3"
            | "dilithium-5"
            | "dilithium2"
            | "dilithium3"
            | "dilithium5"
            | "lwe-128"
            | "lwe-192"
            | "lwe-256"
            | "falcon"
            | "ntru"
    ) || head_norm.starts_with("bkz")
        || head_norm.starts_with("coresvp")
        || head_norm.starts_with("core-svp")
        || head_norm.starts_with("ml-kem")
        || head_norm.starts_with("ml-dsa")
        || head_norm.starts_with("kyber")
        || head_norm.starts_with("dilithium")
        || head_norm.starts_with("lwe-")
    {
        EstimatorDirectiveFamily::Lattice
    } else if matches!(
        head_norm.as_str(),
        "pollardrho" | "pollard-rho" | "ecdlp" | "dlog" | "ggm" | "tnfs"
    ) {
        EstimatorDirectiveFamily::GroupDlog
    } else if matches!(head_norm.as_str(), "gnfs" | "rsa" | "factoring") {
        EstimatorDirectiveFamily::FactoringRsa
    } else if matches!(
        head_norm.as_str(),
        "grover"
            | "symmetric"
            | "sym"
            | "aes-256"
            | "aes256"
            | "aes-192"
            | "aes192"
            | "aes-128"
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
/// compatibility. Returns `Some(reason)` when a known cryptographic assumption is paired
/// with an estimator from an incompatible mathematical family (e.g., `DDH(G) = CoreSVP`,
/// `RSA = CoreSVP`, or `MLWE = PollardRho`).
pub fn check_estimator_family_mismatch(assump_name: &str, est_spec: &str) -> Option<String> {
    let est_fam = classify_estimator_directive_family(est_spec);
    if matches!(
        est_fam,
        EstimatorDirectiveFamily::Other | EstimatorDirectiveFamily::Symmetric
    ) {
        return None;
    }

    if is_lwe_or_ntcf_family(assump_name) || is_sis_family(assump_name) {
        if matches!(
            est_fam,
            EstimatorDirectiveFamily::GroupDlog | EstimatorDirectiveFamily::FactoringRsa
        ) {
            return Some(format!(
                "lattice assumption '{assump_name}' cannot use incompatible estimator '{est_spec}' (expected CoreSVP / LWE / SIS / BKZ)"
            ));
        }
        return None;
    }

    if is_shor_dlog_family(assump_name) {
        if matches!(
            est_fam,
            EstimatorDirectiveFamily::Lattice | EstimatorDirectiveFamily::FactoringRsa
        ) {
            return Some(format!(
                "group/discrete-log assumption '{assump_name}' cannot use incompatible estimator '{est_spec}' (expected PollardRho / ECDLP)"
            ));
        }
        return None;
    }

    if is_shor_factoring_family(assump_name) {
        if matches!(
            est_fam,
            EstimatorDirectiveFamily::Lattice | EstimatorDirectiveFamily::GroupDlog
        ) {
            return Some(format!(
                "factoring/RSA assumption '{assump_name}' cannot use incompatible estimator '{est_spec}' (expected GNFS)"
            ));
        }
        return None;
    }

    None
}

fn is_known_symmetric_or_generic_family(name: &str) -> bool {
    let low = name.to_ascii_lowercase();
    let base = low.split('(').next().unwrap_or(&low).trim();
    if base.starts_with("zkp.")
        || base.starts_with("std.assump.")
        || base.starts_with("pke.")
        || base.starts_with("kem.")
        || base.starts_with("sig.")
        || base.starts_with("aead.")
        || base.starts_with("mac.")
    {
        return true;
    }
    if matches!(
        base,
        "prf"
            | "weakprf"
            | "prp"
            | "sprp"
            | "pprf"
            | "puncture"
            | "puncturedprf"
            | "puncturedprf_sec"
            | "prg"
            | "prg_sec"
            | "owf"
            | "owp"
            | "tdp"
            | "crhf"
            | "collisionresistance"
            | "preimageresistance"
            | "secondpreimageresistance"
            | "indifferentiability"
            | "idealcipher"
            | "icm"
            | "ind_cpa"
            | "ind_cca"
            | "ind_cca1"
            | "ind_cca2"
            | "int_ctxt"
            | "int_ptxt"
            | "ae"
            | "aead"
            | "euf_cma"
            | "suf_cma"
            | "uf_cma"
            | "knowledgesoundness"
            | "hvzk"
            | "zeroknowledge"
            | "zk"
            | "soundness"
            | "specialsoundness"
            | "completeness"
            | "binding"
            | "hiding"
            | "extractability"
            | "unforgeability"
            | "correctness"
            | "privacy"
            | "anonymity"
            | "unlinkability"
            | "rom"
            | "qrom"
            | "agm"
            | "ggm"
            | "otp"
            | "shamir"
            | "it_uniform"
            | "perfect"
            | "uniform"
            | "io"
            | "io_ind"
            | "io_security"
            | "slh_dsa"
            | "slh-dsa"
            | "monogamy"
    ) {
        return true;
    }
    let tokens = assumption_tokens(name);
    low.contains("3des")
        || low.contains("tdes")
        || low.contains("tripledes")
        || low.contains("triple_des")
        || has_token_or_digits(&tokens, "des")
        || low.contains("aes")
        || low.contains("chacha")
        || low.contains("salsa")
        || low.contains("sha")
        || low.contains("blake")
        || low.contains("keccak")
        || low.contains("poseidon")
        || low.contains("ascon")
        || low.contains("sphincs")
        || has_token_or_digits(&tokens, "prf")
        || has_token_or_digits(&tokens, "prp")
        || has_token_or_digits(&tokens, "sprp")
        || has_token_or_digits(&tokens, "prg")
        || has_token_or_digits(&tokens, "owf")
        || has_token_or_digits(&tokens, "crhf")
        || has_token_or_digits(&tokens, "aead")
        || has_token_or_digits(&tokens, "mac")
        || has_token_or_digits(&tokens, "hmac")
}

fn classify_and_estimate_assumption(
    name: &str,
    profile: &RefineProfile,
    lambda: f64,
) -> (f64, Option<f64>, String) {
    let shor_broken = is_shor_broken_assumption(name);
    let base_low = name
        .split('(')
        .next()
        .unwrap_or(name)
        .trim()
        .to_ascii_lowercase();
    let is_declared = profile.declared_assumptions.contains(&base_low);
    let is_known_family = is_lwe_or_ntcf_family(name)
        || is_sis_family(name)
        || is_shor_factoring_family(name)
        || is_quantum_physical_assumption(name)
        || is_shor_dlog_family(name)
        || is_known_symmetric_or_generic_family(name);

    // 0. Check explicit `refine { estimators: ... }` override first — ONLY for known
    //    cryptographic families or explicitly declared `assumption` items. Never let an
    //    undeclared assumption fabricate bit-security via `estimators:`.
    if is_known_family || is_declared {
        if let Some(spec) = lookup_estimator_override(name, &profile.estimators) {
            if let Some((c, q_bits, mut label)) = eval_estimator_override(spec, name, profile, lambda) {
                // CRITICAL SOUNDNESS GUARD: an `estimators:` override MUST NEVER raise
                // `direct_quantum_bits` above 0.0 for a Shor-broken assumption!
                if shor_broken {
                    if q_bits.unwrap_or(0.0) > 0.0 && !label.contains("[Shor-broken]") {
                        label.push_str(" [Shor-broken]");
                    }
                    return (c, Some(0.0), label);
                }
                return (c, q_bits, label);
            }
        }
    }

    let low = name.to_ascii_lowercase();
    let tokens = assumption_tokens(name);

    // 1. LWE / Lattice-Trapdoor / NTCF / PQ-TLP family (Core-SVP) — checked BEFORE `tlp` / `ec`!
    if is_lwe_or_ntcf_family(name) {
        if let Some(sigma) = profile.param_sigma {
            if profile.param_k.is_none() {
                let n_dim = profile.param_n.unwrap_or(768) as usize;
                let q = profile.param_q.unwrap_or(3329);
                let (c, q_bits, beta) = estimate_lwe_params_core_svp(n_dim, q, sigma);
                return (
                    c,
                    Some(q_bits),
                    format!("LWE-CoreSVP(n={n_dim},q={q},sigma={sigma:.2},beta={beta})"),
                );
            }
        }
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

    // 2. SIS / MSIS / Ring-SIS / Lattice-Signature family (SIS Core-SVP)
    if is_sis_family(name) {
        if low.contains("ml-dsa-44") || low.contains("ml_dsa_44") || low.contains("dilithium2") || low.contains("dilithium-2") {
            if let Some(est) = proofoven_estimators::estimate_by_name(
                "ml-dsa-44",
                128.0,
                proofoven_estimators::SecurityMetric::BrFixed,
                false,
            ) {
                return (est.classical_bits, Some(est.quantum_bits), "SIS-CoreSVP(ML-DSA-44)".to_string());
            }
        } else if low.contains("ml-dsa-87") || low.contains("ml_dsa_87") || low.contains("dilithium5") || low.contains("dilithium-5") {
            if let Some(est) = proofoven_estimators::estimate_by_name(
                "ml-dsa-87",
                128.0,
                proofoven_estimators::SecurityMetric::BrFixed,
                false,
            ) {
                return (est.classical_bits, Some(est.quantum_bits), "SIS-CoreSVP(ML-DSA-87)".to_string());
            }
        }
        let n = profile.param_n.unwrap_or(256);
        let k = profile
            .param_k
            .unwrap_or(if profile.param_n.is_some() && n >= 512 { 1 } else { 6 });
        let q = profile.param_q.unwrap_or(8_380_417);
        let beta_sis = profile.param_beta_sis.unwrap_or(262_144.0); // 2^18
        let (c, q_bits, bkz) = estimate_sis_core_svp(n, k, q, beta_sis);
        return (
            c,
            Some(q_bits),
            format!("SIS-CoreSVP(n={n},k={k},q={q},beta_sis={beta_sis:.0},bkz={bkz})"),
        );
    }

    // 3. Shor-broken Factoring / RSA / Hidden-Order family (GNFS, quantum_bits = 0.0)
    if is_shor_factoring_family(name) {
        let default_bits = if lambda >= 128.0 { 3072.0 } else { 2048.0 };
        let bits = detect_rsa_bits(name)
            .or(profile.rsa_bits)
            .unwrap_or(default_bits);
        let (c, q_bits) = estimate_gnfs(bits);
        let label = if low.contains("rsa") {
            format!("GNFS(RSA-{bits:.0})")
        } else {
            format!("GNFS(N={bits:.0})")
        };
        return (c, Some(q_bits), label);
    }

    // 3b. Quantum-native physical & unclonable assumptions (NoCloning, CHSH, HiddenSubspace, CosetMonogamy).
    // These are laws of quantum mechanics / quantum-native oracle bounds, NOT classical symmetric ciphers
    // subject to Grover halving.
    if is_quantum_physical_assumption(name) {
        return (lambda, Some(lambda), "QuantumPhysical/QPT".to_string());
    }

    // 4. Symmetric ciphers / PRF / AEAD
    if low.contains("3des")
        || low.contains("tdes")
        || low.contains("tripledes")
        || low.contains("triple_des")
        || has_token_or_digits(&tokens, "des")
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

    // 5. Shor-broken Discrete-Log / ECC / Pairing family (Pollard-rho, quantum_bits = 0.0)
    if is_shor_dlog_family(name) {
        if let Some(curve) = detect_curve_name(name).or_else(|| profile.group_param.clone()) {
            let (c, q_bits, label) = estimate_pollard_rho(&curve);
            return (c, Some(q_bits), label.to_string());
        }
        if let Some(order_bits) = profile.algebra_order_bits {
            return (
                0.5 * order_bits,
                Some(0.0),
                format!("PollardRho/GGM({order_bits:.0}-bit)"),
            );
        }
        let curve = format!("P-{:.0}", (lambda * 2.0).max(256.0));
        let (c, q_bits, label) = estimate_pollard_rho(&curve);
        return (c, Some(q_bits), label.to_string());
    }

    // 6. Known symmetric/generic standard assumption or explicitly declared custom assumption
    if is_known_symmetric_or_generic_family(name) {
        let (c, q_bits, label) = estimate_symmetric(name, Some(lambda));
        return (c, Some(q_bits), label.to_string());
    }
    if is_declared {
        let (c, q_bits, _) = estimate_symmetric(name, Some(lambda));
        return (c, Some(q_bits), "CustomAssumption/Grover".to_string());
    }

    // 7. Unknown, undeclared assumption: fail closed instead of silently fabricating 128b!
    (0.0, Some(0.0), "UnknownAssumption(unmodeled)".to_string())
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
    let tokens = assumption_tokens(bottleneck);
    let group_low = profile.group_param.as_deref().unwrap_or("").to_ascii_lowercase();

    if is_quantum && (direct < 1.0 || is_shor_broken_assumption(bottleneck)) {
        tips.push(format!(
            "Assumption '{bottleneck}' is broken by Shor's algorithm under a quantum adversary; replace with post-quantum lattice/hash primitives (MLWE / LatticeTLP / ML-KEM / ML-DSA)."
        ));
        return tips;
    }

    if is_shor_factoring_family(bottleneck) {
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
    } else if low.contains("3des")
        || low.contains("tdes")
        || low.contains("tripledes")
        || low.contains("triple_des")
        || has_token_or_digits(&tokens, "des")
    {
        tips.push(format!(
            "Replace '{bottleneck}' ({provable:.1} b) with AES-128-GCM / ChaCha20-Poly1305 (or AES-256 for post-quantum)."
        ));
    } else if is_shor_dlog_family(bottleneck) {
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
    } else if is_lwe_or_ntcf_family(bottleneck) {
        let (_, k, _, _) = profile.mlwe_params.unwrap_or((256, 2, 3329, 3.0));
        tips.push(format!(
            "Increase MLWE/LWE module rank k = {k} -> {} (or lattice dimension n) to reach >= {target:.0}-bit Core-SVP security.",
            k + 1
        ));
    } else if is_sis_family(bottleneck) {
        let k = profile.param_k.unwrap_or(4);
        tips.push(format!(
            "Increase SIS/MSIS module rank k = {k} -> {} (or tighten norm bound beta_sis) to reach >= {target:.0}-bit Core-SVP security.",
            k + 2
        ));
    } else if low.contains("birthday") || low.contains("2^") {
        let req = (target + 2.0 * profile.q_h.unwrap_or(1.0).max(profile.delta.unwrap_or(1.0)).log2()).ceil() as u32;
        tips.push(format!(
            "Increase hash/security parameter lambda to >= {req} bits to overcome birthday collision loss."
        ));
    } else if direct < 1e-6 && !is_known_symmetric_or_generic_family(bottleneck) {
        let base = bottleneck.split('(').next().unwrap_or(bottleneck).trim();
        tips.push(format!(
            "Assumption '{bottleneck}' is unmodeled; declare `assumption {base}:` with a concrete estimator or use a standard assumption from `std.assump.*`."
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
        for prefix in ["rsa", "rsw", "tlp", "factor", "paillier", "gnfs", "rabin", "vdf"] {
            let key1 = format!("{prefix}-{bits}");
            let key2 = format!("{prefix}{bits}");
            let key3 = format!("{prefix}_{bits}");
            let key4 = format!("{prefix}({bits})");
            if compact.contains(&key1)
                || compact.contains(&key2)
                || compact.contains(&key3)
                || compact.contains(&key4)
            {
                return Some(bits as f64);
            }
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
