use std::collections::{BTreeMap, BTreeSet};
use std::f64::consts::LN_2;

use proofoven_ir::primitives::{all_primitives, PrimitiveInfo, PrimitiveKind, PrimitiveStatus};
use proofoven_syntax::{Expr, Span, Stmt, TopDecl};

use crate::bound_algebra::{format_expr_compact, BoundExpr};
use crate::types::{
    AssumptionBitSecurity, ComplexityEstimate, ProverConfig, SecurityMetric, SecurityRegime,
};

/// Resolution of an assumption argument `X` in `Family(X)` against the stdlib
/// primitive registry, declared algebras/curves, and in-scope user declarations.
#[derive(Debug, Clone, Default)]
pub struct ResolvedAssumptionArg {
    /// Canonical assumption family identifier (e.g. `PRP`, `DDH`).
    pub family_id: String,
    /// Primary argument text as written (e.g. `AES128`).
    pub arg_name: Option<String>,
    /// Catalogued stdlib primitive id when the argument resolves exactly to one.
    pub primitive_id: Option<&'static str>,
    /// True when the argument names a user-defined `fn` or `scheme`.
    pub user_defined: bool,
    pub user_defined_name: Option<String>,
    /// Stdlib primitives transitively referenced by a user-defined argument.
    pub transitive_stdlib_deps: Vec<&'static str>,
    /// Key-space bit length derived from a scheme key type (if known).
    pub key_bits: Option<f64>,
    /// RSA modulus bit length for factoring/RSA assumptions (if known).
    pub modulus_bits: Option<f64>,
    /// Canonical curve/group identifier when the argument is a curve/group.
    pub known_curve: Option<String>,
    /// False when the argument did not resolve to any catalogued/declared symbol.
    pub resolved: bool,
    pub is_group_or_curve: bool,
    pub is_generic_symbol: bool,
}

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
    /// Resolved argument descriptors keyed by canonical assumption name (`PRP(X)`).
    pub resolved_assumptions: BTreeMap<String, ResolvedAssumptionArg>,
    /// Effective symmetric/scheme key-space bit length `log2|K|` for the theorem.
    pub scheme_key_bits: Option<f64>,
}

fn map_expr_text(expr: &Expr) -> String {
    match expr {
        Expr::Str(s) => s.clone(),
        Expr::Int(n) => n.to_string(),
        other => format_expr_compact(other),
    }
}

impl RefineProfile {
    /// Parse structured key/value entries from a `refine` block's `Stmt` list.
    /// The parser emits `Expr::Map` entries for `profile:`, `params:`, `target:`,
    /// and `estimators:`; no source-text re-reading is performed here.
    pub fn from_refine_stmts(stmts: &[proofoven_syntax::Spanned<Stmt>], _source: &str) -> Self {
        let mut prof = Self::default();
        for s in stmts {
            let Stmt::Assign { pattern, value, .. } = &s.node else {
                continue;
            };
            let proofoven_syntax::Pattern::Ident(key) = pattern else {
                continue;
            };
            match key.as_str() {
                "profile" => match &value.node {
                    Expr::Map(entries) => {
                        for (k, v) in entries {
                            let key = map_expr_text(&k.node);
                            let val = map_expr_text(&v.node);
                            prof.apply_profile_pair(&key, &val);
                        }
                    }
                    other => prof.parse_profile_kv(&map_expr_text(other)),
                },
                "target" => match &value.node {
                    Expr::Map(entries) => {
                        let mut mode = None;
                        let mut bits = None;
                        for (k, v) in entries {
                            match map_expr_text(&k.node).to_ascii_lowercase().as_str() {
                                "mode" => mode = Some(map_expr_text(&v.node)),
                                "bits" => bits = Some(map_expr_text(&v.node)),
                                _ => {}
                            }
                        }
                        if let Some(m) = mode {
                            prof.quantum_target = m.eq_ignore_ascii_case("quantum");
                        }
                        if let Some(b) = bits
                            && let Some(v) = eval_numeric_str(&b).or_else(|| b.parse::<f64>().ok())
                        {
                            prof.target_bits = Some(v);
                        }
                    }
                    other => prof.parse_target(&map_expr_text(other)),
                },
                "params" => match &value.node {
                    Expr::Map(entries) => {
                        for (k, v) in entries {
                            let key = map_expr_text(&k.node);
                            let val = map_expr_text(&v.node);
                            prof.apply_param_pair(&key, &val);
                        }
                    }
                    other => prof.parse_params_kv(&map_expr_text(other)),
                },
                "estimators" => match &value.node {
                    Expr::Map(entries) => {
                        for (k, v) in entries {
                            let lhs = map_expr_text(&k.node);
                            let rhs = map_expr_text(&v.node);
                            if !lhs.is_empty() && !rhs.is_empty() {
                                prof.estimators.insert(lhs, rhs);
                            }
                        }
                    }
                    other => prof.parse_estimators_inline(&map_expr_text(other)),
                },
                _ => {}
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
                        if ideal.node.is_random_oracle() {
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

    fn apply_profile_pair(&mut self, key: &str, val: &str) {
        match key.to_ascii_lowercase().as_str() {
            "delta" => self.delta = eval_numeric_str(val),
            "q_h" | "q" => self.q_h = eval_numeric_str(val),
            "lambda" => {
                self.lambda = eval_numeric_str(val);
                self.lambda_explicit_in_refine = true;
            }
            "metric" => {
                // Invalid values are rejected by the parser; never coerce silently.
                self.metric = match val.to_ascii_lowercase().as_str() {
                    "br-fixed" | "br" | "brfixed" => Some(SecurityMetric::BrFixed),
                    "mw-workfactor" | "mw" | "mwworkfactor" => {
                        Some(SecurityMetric::MwWorkfactor)
                    }
                    _ => self.metric,
                };
            }
            _ => {
                self.explicit_params
                    .insert(key.to_string(), val.to_string());
            }
        }
    }

    fn parse_profile_kv(&mut self, text: &str) {
        for item in text.split(',') {
            let Some((k, v)) = item.split_once('=') else {
                continue;
            };
            self.apply_profile_pair(k.trim(), v.trim());
        }
    }

    fn parse_target(&mut self, text: &str) {
        let words: Vec<String> = assumption_tokens(text);
        if words
            .iter()
            .any(|w| matches!(w.as_str(), "quantum" | "pq" | "qrom" | "postquantum"))
        {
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
                self.apply_param_pair(k.trim(), v.trim());
            } else if let Some(curve) = detect_curve_name(trimmed) {
                self.group_param = Some(curve);
            } else if let Some(bits) = detect_rsa_bits(trimmed) {
                self.rsa_bits = Some(bits);
            } else if let Some(sym) = detect_sym_name(trimmed) {
                self.sym_param = Some(sym);
            }
        }
    }

    fn apply_param_pair(&mut self, key: &str, val: &str) {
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
                    self.update_mlwe(
                        None,
                        None,
                        Some(q_u64.min(u32::MAX as u64) as u32),
                        None,
                    );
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
                if self.rsa_bits.is_none()
                    && let Some(bits) = eval_numeric_str(val)
                {
                    self.rsa_bits = Some(bits);
                }
            }
            "G" => {
                if self.group_param.is_none() {
                    self.group_param = Some(val.to_string());
                }
            }
            _ => {}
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
        } else if s.ends_with('}') && s.find('{').is_none() {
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
// Assumption Parsing, Exact Registry Lookup & Family Classification
// ---------------------------------------------------------------------------

/// Split an assumption expression into its base family name and top-level
/// comma-separated arguments, preserving the original argument spelling.
pub(crate) fn parse_assumption_parts(raw: &str) -> (String, Vec<String>) {
    let trimmed = raw.trim();
    let Some(open) = trimmed.find('(') else {
        return (trimmed.to_string(), Vec::new());
    };
    let Some(close) = trimmed.rfind(')') else {
        return (trimmed.to_string(), Vec::new());
    };
    if close <= open {
        return (trimmed.to_string(), Vec::new());
    }
    let base = trimmed[..open].trim().to_string();
    let inner = &trimmed[open + 1..close];
    let mut args = Vec::new();
    let mut depth = 0usize;
    let mut cur = String::new();
    for ch in inner.chars() {
        match ch {
            '(' | '[' | '{' => {
                depth += 1;
                cur.push(ch);
            }
            ')' | ']' | '}' => {
                depth = depth.saturating_sub(1);
                cur.push(ch);
            }
            ',' if depth == 0 => {
                let a = cur.trim();
                if !a.is_empty() {
                    args.push(a.to_string());
                }
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    let last = cur.trim();
    if !last.is_empty() {
        args.push(last.to_string());
    }
    (base, args)
}

/// Split an assumption identifier into lowercase alphanumeric tokens, respecting
/// both punctuation boundaries (`_`, `-`, `(`, `)`, ...) and CamelCase transitions
/// (e.g. `LatticeTLP` -> `["lattice", "tlp"]`, `SecretPRF` -> `["secret", "prf"]`).
pub(crate) fn assumption_tokens(name: &str) -> Vec<String> {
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

fn base_compact(base: &str) -> String {
    base.chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .map(|c| c.to_ascii_lowercase())
        .collect()
}

/// Normalize an identifier for exact alias matching (strip separators, lowercase).
pub(crate) fn normalize_ident_key(s: &str) -> String {
    s.chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .map(|c| c.to_ascii_lowercase())
        .collect()
}

/// Exact stdlib primitive lookup: registered canonical id, registered alias,
/// qualified `std.<ns>.<id>`, or separator/case-insensitive exact id match.
/// Never performs substring matching.
pub(crate) fn lookup_stdlib_primitive(name: &str) -> Option<&'static PrimitiveInfo> {
    let trimmed = name.trim();
    if trimmed.is_empty() {
        return None;
    }
    if let Some(p) = proofoven_ir::primitives::lookup_primitive_or_alias(trimmed) {
        return Some(p);
    }
    if let Some((_, short)) = trimmed.rsplit_once('.')
        && let Some(p) = proofoven_ir::primitives::lookup_primitive_or_alias(short)
    {
        return Some(p);
    }
    let key = normalize_ident_key(trimmed);
    let alias = match key.as_str() {
        "aes" | "aes128gcm" => "aes128",
        "aes256gcm" => "aes256",
        "aes192gcm" => "aes192",
        "3des" | "tdes" | "des3" | "tripledes" => "tripledes",
        "2des" | "des2" | "doubledes" => "doubledes",
        "salsa20" => "chacha20",
        _ => key.as_str(),
    };
    if let Some(p) = all_primitives()
        .iter()
        .find(|p| normalize_ident_key(p.name) == alias)
    {
        return Some(p);
    }
    if let Some(short) = trimmed.rsplit_once('.').map(|(_, s)| s) {
        let short_key = normalize_ident_key(short);
        return all_primitives()
            .iter()
            .find(|p| normalize_ident_key(p.name) == short_key);
    }
    None
}

/// Exact catalogue id for symmetric/PRF/PRP estimation, including legacy
/// aliases that are not separate `PrimitiveInfo` entries (e.g. `AES-192`).
pub(crate) fn lookup_symmetric_catalog_id(name: &str) -> Option<&'static str> {
    if let Some(p) = lookup_stdlib_primitive(name) {
        return Some(p.name);
    }
    let key = normalize_ident_key(name);
    match key.as_str() {
        "aes192" => Some("AES192"),
        "aes" => Some("AES128"),
        _ => None,
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct CurveInfo {
    pub canonical: &'static str,
    pub order_bits: f64,
}

/// Exact curve/group lookup by canonical or common alias. Never substring-based.
pub(crate) fn lookup_curve_exact(name: &str) -> Option<CurveInfo> {
    let key = normalize_ident_key(name);
    if key.is_empty() {
        return None;
    }
    let stripped = key.strip_prefix("curve").unwrap_or(&key);
    let curve = |canonical: &'static str, order_bits: f64| {
        Some(CurveInfo {
            canonical,
            order_bits,
        })
    };
    match stripped {
        "p192" | "secp192" | "secp192r1" => curve("Curve.P192", 192.0),
        "ristretto255" | "ristretto" => curve("Ristretto255", 252.8),
        "curve25519" | "25519" => curve("Curve25519", 252.8),
        "ed25519" => curve("Ed25519", 252.8),
        "x25519" => curve("X25519", 252.8),
        "p256" | "secp256" | "secp256r1" | "secp256k1" => curve("Curve.P256", 256.0),
        "p384" | "secp384" | "secp384r1" => curve("Curve.P384", 384.0),
        "p521" | "secp521" | "secp521r1" => curve("Curve.P521", 521.0),
        "448" | "curve448" => curve("Curve448", 446.0),
        "bls12381" => curve("BLS12-381", 255.0),
        "bn254" => curve("BN254", 254.0),
        _ => None,
    }
}

fn has_pq_tlp_qualifier(base: &str, tokens: &[String]) -> bool {
    let compact = base_compact(base);
    has_token(tokens, "pq")
        || compact.starts_with("pq")
        || has_token(tokens, "post")
        || has_token(tokens, "quantum")
        || has_token(tokens, "lattice")
        || has_token(tokens, "lwe")
        || has_token(tokens, "mlwe")
        || has_token(tokens, "hash")
        || has_token(tokens, "stark")
}

/// Returns `true` if `name` belongs to the classical Factoring / RSA / Hidden-Order
/// family broken in polynomial time by Shor's algorithm (`quantum_bits = 0.0`).
/// Classification uses exact token/compact equality on the family base only.
fn is_shor_factoring_family(name: &str) -> bool {
    let (base, _) = parse_assumption_parts(name);
    let tokens = assumption_tokens(&base);
    let compact = base_compact(&base);

    let factoring = has_token(&tokens, "rsa")
        || has_token(&tokens, "factor")
        || has_token(&tokens, "factoring")
        || has_token(&tokens, "fact")
        || has_token_or_digits(&tokens, "rsw")
        || has_token(&tokens, "wesolowski")
        || (has_token(&tokens, "adaptive") && has_token(&tokens, "root"))
        || has_token(&tokens, "rabin")
        || has_token(&tokens, "paillier")
        || has_token_or_digits(&tokens, "qr")
        || (has_token(&tokens, "quadratic") && has_token(&tokens, "residuosity"))
        || has_token_or_digits(&tokens, "dcr")
        || (has_token(&tokens, "composite") && has_token(&tokens, "residuosity"))
        || compact == "classgroup"
        || (has_token(&tokens, "class") && has_token(&tokens, "group"))
        || compact == "grouporder"
        || (has_token(&tokens, "group") && has_token(&tokens, "order"))
        || compact == "hiddenorder"
        || (has_token(&tokens, "hidden") && has_token(&tokens, "order"));
    if factoring {
        return true;
    }

    let is_tlp = has_token_or_digits(&tokens, "tlp")
        || compact == "timelockpuzzle"
        || compact == "timelock"
        || (has_token(&tokens, "time") && has_token(&tokens, "lock"));
    if is_tlp && !has_pq_tlp_qualifier(&base, &tokens) {
        return true;
    }

    if has_token_or_digits(&tokens, "vdf") && !has_pq_tlp_qualifier(&base, &tokens) {
        return true;
    }

    false
}

/// Returns `true` if `name` belongs to the classical Discrete-Log / ECC / Pairing
/// family broken in polynomial time by Shor's algorithm (`quantum_bits = 0.0`).
fn is_shor_dlog_family(name: &str) -> bool {
    let (base, _) = parse_assumption_parts(name);
    let tokens = assumption_tokens(&base);
    let compact = base_compact(&base);

    if [
        "ddh", "dbdh", "cdh", "bdh", "dlog", "sdh", "qsdh", "ecdh", "ecdsa", "ecdlp", "ecc",
        "schnorr", "sxdh", "pairing", "bilinear", "omdl", "onemoredl",
    ]
    .iter()
    .any(|kw| has_token(&tokens, kw))
    {
        return true;
    }
    if has_token_or_digits(&tokens, "bls") {
        return true;
    }
    if (has_token(&tokens, "el") && has_token(&tokens, "gamal")) || compact == "elgamal" {
        return true;
    }
    if (has_token(&tokens, "gap") && has_token(&tokens, "dh")) || compact == "gapdh" {
        return true;
    }
    if has_token(&tokens, "curve") {
        return true;
    }
    if compact.starts_with("secp") {
        return true;
    }
    let stripped = compact.strip_prefix("curve").unwrap_or(&compact);
    matches!(
        stripped,
        "p192" | "p256" | "p384" | "p521" | "448" | "bn254" | "bls12381" | "25519"
    ) || matches!(
        compact.as_str(),
        "ristretto" | "ristretto255" | "ed25519" | "x25519" | "curve25519"
    )
}

/// Returns `true` if the named cryptographic assumption is broken in polynomial time
/// by Shor's quantum algorithm (Factoring / RSA / Hidden-Order OR Discrete-Log / ECC / Pairing).
pub fn is_shor_broken_assumption(name: &str) -> bool {
    is_shor_factoring_family(name) || is_shor_dlog_family(name)
}

fn is_lwe_or_ntcf_family(name: &str) -> bool {
    let (base, _) = parse_assumption_parts(name);
    let tokens = assumption_tokens(&base);
    let compact = base_compact(&base);
    [
        "mlwe", "rlwe", "lwe", "ntcf", "kyber", "ntru", "clawfree", "smallsecretlwe",
        "circsmallsecretlwe", "mlkem",
    ]
    .iter()
    .any(|kw| has_token(&tokens, kw) || compact == *kw || compact.starts_with(kw))
        || has_token_or_digits(&tokens, "tcf")
        || (has_token(&tokens, "ml") && has_token(&tokens, "kem"))
        || (has_token(&tokens, "claw") && has_token(&tokens, "free"))
        || (has_token(&tokens, "lattice") && has_token(&tokens, "tlp"))
        || (has_token(&tokens, "pq") && has_token(&tokens, "tlp"))
        || (has_token(&tokens, "lwe") && has_token(&tokens, "tlp"))
        || (has_token(&tokens, "mlwe") && has_token(&tokens, "tlp"))
}

fn is_sis_family(name: &str) -> bool {
    let (base, _) = parse_assumption_parts(name);
    let tokens = assumption_tokens(&base);
    let compact = base_compact(&base);
    ["msis", "sis", "dilithium", "falcon"]
        .iter()
        .any(|kw| has_token_or_digits(&tokens, kw))
        || compact == "ringsis"
        || (has_token(&tokens, "ring") && has_token(&tokens, "sis"))
        || compact.starts_with("mldsa")
        || (has_token(&tokens, "ml") && has_token(&tokens, "dsa"))
        || compact.starts_with("fndsa")
        || (has_token(&tokens, "fn") && has_token(&tokens, "dsa"))
}

fn is_quantum_physical_assumption(name: &str) -> bool {
    let (base, _) = parse_assumption_parts(name);
    let tokens = assumption_tokens(&base);
    let compact = base_compact(&base);
    [
        "nocloning",
        "tsirelson",
        "hiddensubspace",
        "cosetmonogamy",
        "unclonable",
        "copyprotection",
        "entanglement",
        "chsh",
        "bell",
        "monogamy",
    ]
    .iter()
    .any(|kw| has_token_or_digits(&tokens, kw) || compact == *kw)
        || (has_token(&tokens, "no") && has_token(&tokens, "cloning"))
        || (has_token(&tokens, "hidden") && has_token(&tokens, "subspace"))
        || (has_token(&tokens, "coset") && has_token(&tokens, "monogamy"))
        || (has_token(&tokens, "copy") && has_token(&tokens, "protection"))
}

// ---------------------------------------------------------------------------
// Textbook Cryptanalytic Estimators
// ---------------------------------------------------------------------------

/// Return the prime subgroup order bit-length for a named elliptic curve / group.
pub fn curve_order_bits(curve: &str) -> Option<f64> {
    lookup_curve_exact(curve).map(|c| c.order_bits)
}

/// Pollard-rho bit-security for an elliptic-curve / prime-order group of subgroup order `~2^bits`.
/// Returns `(classical_bits, quantum_shor_bits, label)` making the generic-group model explicit.
pub fn estimate_pollard_rho(curve_or_name: &str) -> (f64, f64, &'static str) {
    let Some(info) = lookup_curve_exact(curve_or_name) else {
        return (128.0, 0.0, "PollardRho/GGM(256-bit)");
    };
    match info.canonical {
        "Curve.P192" => (96.0, 0.0, "PollardRho/GGM(P-192)"),
        "Ristretto255" | "Curve25519" | "Ed25519" | "X25519" => {
            // Prime subgroup order l = 2^252 + ...; sqrt(pi * l / 2) ≈ 2^126.4 ops.
            (126.4, 0.0, "PollardRho/GGM(Ristretto255)")
        }
        "Curve.P256" => (128.0, 0.0, "PollardRho/GGM(P-256)"),
        "Curve.P384" => (192.0, 0.0, "PollardRho/GGM(P-384)"),
        "Curve.P521" => (0.5 * 521.0, 0.0, "PollardRho/GGM(P-521)"),
        "Curve448" => (0.5 * 446.0, 0.0, "PollardRho/GGM(Curve448)"),
        "BLS12-381" => (0.5 * 255.0, 0.0, "PollardRho/TNFS(BLS12-381)"),
        "BN254" => (100.0, 0.0, "TNFS(BN254)"),
        _ => (128.0, 0.0, "PollardRho/GGM(256-bit)"),
    }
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

fn symmetric_label_for_primitive(p: &PrimitiveInfo) -> &'static str {
    match p.name {
        "TripleDES" => "Sweet32-Birthday(3DES; 112b MitM)",
        "DES" => "ExhaustiveSearch(DES)",
        "DoubleDES" => "MeetInTheMiddle(DoubleDES)",
        "AES128" | "AES_GCM" | "AES_CTR" | "AES_CFB" | "AES_OFB" | "AES_CMAC" | "Ascon"
        | "SPECK" | "PuncturedPRF" | "CBC_MAC" => "Grover/KeySearch(AES-128)",
        "AES256" | "ChaCha20" | "ChaCha20_Poly1305" => "Grover/KeySearch(256-bit)",
        "MLKEM" | "MLDSA" => "Catalogued/Grover",
        "SHA256" | "SHA3_256" | "BLAKE3" | "Poseidon2" => "CollisionSearch(128-bit)",
        "SHA512" | "SHA3_512" => "CollisionSearch(256-bit)",
        "MD5" => "CollisionSearch(MD5-BROKEN)",
        "SHA1" => "CollisionSearch(SHA1-BROKEN)",
        "RC4" => "Broken(StreamCipher)",
        "AES_ECB" => "Broken(DeterministicMode)",
        _ => "CataloguedSymmetric/Grover",
    }
}

fn estimate_catalogued_symmetric(p: &PrimitiveInfo) -> (f64, f64, &'static str) {
    (
        p.classical_bits_num as f64,
        p.quantum_bits_num as f64,
        symmetric_label_for_primitive(p),
    )
}

/// Symmetric cipher / hash / PRF estimator covering DES, 3DES (Sweet32), AES, ChaCha20, and RO.
/// Lookup is exact on the resolved primitive id/alias, never substring-based.
/// Returns `(classical_bits, quantum_bits, label)`.
pub fn estimate_symmetric(name: &str, lambda_hint: Option<f64>) -> (f64, f64, &'static str) {
    let generic = |lambda_hint: Option<f64>| {
        let lam = lambda_hint.unwrap_or(128.0);
        (lam, 0.5 * lam, "GenericSymmetric/Grover")
    };
    let Some(canonical) = lookup_symmetric_catalog_id(name) else {
        return generic(lambda_hint);
    };
    if canonical == "AES192" {
        return (192.0, 96.0, "Grover/KeySearch(AES-192)");
    }
    let Some(p) = all_primitives().iter().find(|p| p.name == canonical) else {
        return generic(lambda_hint);
    };
    estimate_catalogued_symmetric(p)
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
    let mut overall_conditional: Vec<String> = Vec::new();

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
            conditional_on: overall_conditional,
        };
    }

    let mut worst_provable = f64::INFINITY;
    let mut worst_direct = f64::INFINITY;
    let mut bottleneck = String::new();
    let mut worst_gap = 0.0;

    // 1. Evaluate every computational assumption term.
    for (adv_key, coeff) in &bound.adv_terms {
        let name = &adv_key.name;
        let is_decision = is_decision_family(name);

        let fallback = if profile.resolved_assumptions.contains_key(name) {
            None
        } else {
            Some(fallback_resolve_assumption_arg(name))
        };
        let desc = profile
            .resolved_assumptions
            .get(name)
            .or(fallback.as_ref());

        let AssumptionEstimate {
            classical_bits: mut direct_c,
            quantum_bits: mut direct_q,
            label: est_label,
            conditional_on: comp_conditional,
            keyspace_cappable,
        } = classify_and_estimate_assumption(name, profile, lambda, desc);

        // Monotonic keyspace cap: symmetric/scheme security is bounded by
        // log2|K| classically and log2|K|/2 under Grover. The cap may only lower.
        if keyspace_cappable {
            let mut cap_candidates: Vec<f64> = Vec::new();
            if let Some(kb) = profile.scheme_key_bits {
                cap_candidates.push(kb);
            }
            if let Some(kb) = desc.and_then(|d| d.key_bits) {
                if kb > 0.0 {
                    cap_candidates.push(kb);
                }
            }
            if let Some(cap) = cap_candidates.into_iter().reduce(f64::min) {
                direct_c = direct_c.min(cap);
                direct_q = direct_q.map(|q| q.min(0.5 * cap));
            }
        }
        for c in &comp_conditional {
            if !overall_conditional.iter().any(|x| x == c) {
                overall_conditional.push(c.clone());
            }
        }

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

        let family_id = desc
            .map(|d| d.family_id.clone())
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| {
                let (base, _) = parse_assumption_parts(name);
                crate::notions_lib::lookup_std_assumption(&base)
                    .map(|s| s.name.to_ascii_lowercase())
                    .unwrap_or_else(|| base.to_ascii_lowercase())
            });
        components.push(AssumptionBitSecurity {
            assumption: name.clone(),
            estimator: est_label,
            family_id,
            direct_classical_bits: round1(direct_c),
            tightness_loss_bits: round1(eff_loss_c),
            provable_classical_bits: round1(provable_c),
            direct_quantum_bits: direct_q.map(round1),
            provable_quantum_bits: provable_q.map(round1),
            meets_target,
            conditional_on: comp_conditional,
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
            family_id: "statistical".to_string(),
            direct_classical_bits: round1(bits),
            tightness_loss_bits: 0.0,
            provable_classical_bits: round1(bits),
            direct_quantum_bits: Some(round1(bits)),
            provable_quantum_bits: Some(round1(bits)),
            meets_target: meets,
            conditional_on: Vec::new(),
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
                    family_id: "statistical".to_string(),
                    direct_classical_bits: round1(bits),
                    tightness_loss_bits: 0.0,
                    provable_classical_bits: round1(bits),
                    direct_quantum_bits: Some(round1(q_bits)),
                    provable_quantum_bits: Some(round1(q_bits)),
                    meets_target: meets,
                    conditional_on: Vec::new(),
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
        conditional_on: overall_conditional,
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
            if n == 256 && q == 3329 && k >= 2 && k <= 4 {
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
    let (base, _) = parse_assumption_parts(name);
    let low = base.to_ascii_lowercase();
    if low.starts_with("zkp.")
        || low.starts_with("std.assump.")
        || low.starts_with("pke.")
        || low.starts_with("kem.")
        || low.starts_with("sig.")
        || low.starts_with("aead.")
        || low.starts_with("mac.")
    {
        return true;
    }
    if matches!(
        low.as_str(),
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
    let tokens = assumption_tokens(&base);
    let compact = base_compact(&base);
    let sym_keywords = [
        "prf", "prp", "sprp", "prg", "owf", "crhf", "aead", "mac", "hmac", "des", "tdes",
        "3des", "aes", "chacha", "salsa", "sha", "blake", "keccak", "poseidon", "ascon",
        "sphincs",
    ];
    if sym_keywords
        .iter()
        .any(|kw| has_token_or_digits(&tokens, kw))
    {
        return true;
    }
    matches!(compact.as_str(), "tripledes" | "doubledes")
        || (has_token(&tokens, "triple") && has_token(&tokens, "des"))
}

fn is_symmetric_notation_family(base: &str) -> bool {
    let tokens = assumption_tokens(base);
    let compact = base_compact(base);
    [
        "prf", "prp", "sprp", "pprf", "prg", "aead", "mac", "ind", "cpa", "cca", "sym", "otp",
        "euf", "suf", "hmac",
    ]
    .iter()
    .any(|kw| has_token_or_digits(&tokens, kw))
        || matches!(
            compact.as_str(),
            "prf" | "prp" | "sprp" | "prg" | "aead" | "mac" | "indcpa" | "indcca" | "indcca2"
        )
}

fn has_des_family_name(base: &str, tokens: &[String]) -> bool {
    let compact = base_compact(base);
    ["des", "tdes", "3des", "tripledes"]
        .iter()
        .any(|kw| has_token(tokens, kw))
        || compact == "tripledes"
        || compact == "doubledes"
        || (has_token(tokens, "triple") && has_token(tokens, "des"))
        || (has_token(tokens, "double") && has_token(tokens, "des"))
}

pub(crate) fn is_decision_family(name: &str) -> bool {
    let (base, _) = parse_assumption_parts(name);
    let tokens = assumption_tokens(&base);
    ["ddh", "prf", "ind", "lwe", "mlwe", "rlwe", "ntcf"]
        .iter()
        .any(|kw| has_token(&tokens, kw))
}

pub(crate) fn is_generic_metavariable_name(arg: &str) -> bool {
    let t = arg.trim();
    if t.is_empty() {
        return false;
    }
    if matches!(
        t,
        "n" | "q" | "k" | "N" | "T" | "G" | "F" | "E" | "K" | "D" | "P" | "S" | "Q"
            | "delay_T" | "rank" | "lambda" | "eta" | "sigma" | "Enc" | "Dec" | "PKE" | "KEM"
            | "SymEnc" | "MAC" | "Sig" | "Hash" | "BlockCipher" | "Aead" | "AEAD"
            | "QReg" | "BellPair" | "GGM" | "ROM" | "QROM" | "AGM" | "ICM" | "RO" | "XOF"
            | "RandomOracle" | "CRS" | "PAIR" | "Pair"
    ) {
        return true;
    }
    if t.len() <= 2
        && t.chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return true;
    }
    if let Some(rest) = t.strip_prefix("G")
        && ((!rest.is_empty() && rest.chars().all(|c| c.is_ascii_digit()))
            || (rest.starts_with('_')
                && rest.len() <= 7
                && rest[1..].chars().all(|c| c.is_ascii_alphanumeric() || c == '_')))
    {
        return true;
    }
    false
}

pub(crate) fn symmetric_primitive_key_bits(p: &PrimitiveInfo) -> Option<f64> {
    let kb = p.signature.key_bits as f64;
    if kb <= 0.0 {
        return None;
    }
    match p.kind {
        PrimitiveKind::BlockCipher
        | PrimitiveKind::StreamCipher
        | PrimitiveKind::Aead
        | PrimitiveKind::SymEncMode
        | PrimitiveKind::Mac
        | PrimitiveKind::Kdf
        | PrimitiveKind::PuncturedPrf
        | PrimitiveKind::ClassicalCipher => Some(kb),
        _ => None,
    }
}

fn primitive_is_symmetric_kind(p: &PrimitiveInfo) -> bool {
    matches!(
        p.kind,
        PrimitiveKind::BlockCipher
            | PrimitiveKind::StreamCipher
            | PrimitiveKind::Aead
            | PrimitiveKind::SymEncMode
            | PrimitiveKind::Hash
            | PrimitiveKind::Mac
            | PrimitiveKind::Kdf
            | PrimitiveKind::PuncturedPrf
            | PrimitiveKind::ClassicalCipher
            | PrimitiveKind::Checksum
    )
}

fn primitive_severity(p: &PrimitiveInfo) -> u8 {
    match p.status {
        PrimitiveStatus::Broken => 2,
        PrimitiveStatus::Legacy => 1,
        PrimitiveStatus::Recommended => 0,
    }
}

fn worst_weak_dep(deps: &[&'static str]) -> Option<&'static PrimitiveInfo> {
    let mut worst: Option<&'static PrimitiveInfo> = None;
    for dep in deps {
        let Some(p) = all_primitives().iter().find(|p| p.name == *dep) else {
            continue;
        };
        if p.status == PrimitiveStatus::Recommended {
            continue;
        }
        worst = match worst {
            None => Some(p),
            Some(w) => {
                if primitive_severity(p) > primitive_severity(w)
                    || (primitive_severity(p) == primitive_severity(w)
                        && p.classical_bits_num < w.classical_bits_num)
                {
                    Some(p)
                } else {
                    Some(w)
                }
            }
        };
    }
    worst
}

pub(crate) fn fallback_resolve_assumption_arg(raw: &str) -> ResolvedAssumptionArg {
    let (base, args) = parse_assumption_parts(raw);
    let family_id = crate::notions_lib::lookup_std_assumption(&base)
        .map(|s| s.name.to_ascii_lowercase())
        .unwrap_or_else(|| base.to_ascii_lowercase());
    let mut desc = ResolvedAssumptionArg {
        family_id,
        resolved: true,
        ..ResolvedAssumptionArg::default()
    };
    for arg in args {
        desc.arg_name.get_or_insert_with(|| arg.clone());
        if arg.trim().parse::<f64>().is_ok() || eval_numeric_str(&arg).is_some() {
            continue;
        }
        if let Some(p) = lookup_stdlib_primitive(&arg) {
            desc.primitive_id = Some(p.name);
            desc.key_bits = symmetric_primitive_key_bits(p);
            continue;
        }
        if let Some(c) = lookup_curve_exact(&arg) {
            desc.known_curve = Some(c.canonical.to_string());
            desc.is_group_or_curve = true;
            continue;
        }
        if let Some(bits) = parse_rsa_modulus_bits(&arg) {
            desc.modulus_bits = Some(bits);
            desc.is_group_or_curve = true;
            continue;
        }
        if is_generic_metavariable_name(&arg) {
            desc.is_generic_symbol = true;
            continue;
        }
        desc.resolved = false;
    }
    desc
}

struct AssumptionEstimate {
    classical_bits: f64,
    quantum_bits: Option<f64>,
    label: String,
    conditional_on: Vec<String>,
    keyspace_cappable: bool,
}

fn classify_and_estimate_assumption(
    name: &str,
    profile: &RefineProfile,
    lambda: f64,
    desc: Option<&ResolvedAssumptionArg>,
) -> AssumptionEstimate {
    let (base, args) = parse_assumption_parts(name);
    let base_low = base.to_ascii_lowercase();
    let tokens = assumption_tokens(&base);
    let compact = base_compact(&base);
    let family_id = desc
        .map(|d| d.family_id.clone())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| base_low.clone());
    let shor_broken = is_shor_broken_assumption(name);
    let is_declared = profile.declared_assumptions.iter().any(|a| a == &base_low || a == &family_id);
    let is_known_family = desc.is_some_and(|d| d.user_defined)
        || is_lwe_or_ntcf_family(name)
        || is_sis_family(name)
        || is_shor_factoring_family(name)
        || is_quantum_physical_assumption(name)
        || is_shor_dlog_family(name)
        || is_known_symmetric_or_generic_family(name);
    let keyspace_for_family = desc.is_some_and(|d| {
        d.user_defined
            || d.primitive_id.is_some_and(|pid| {
                all_primitives()
                    .iter()
                    .find(|p| p.name == pid)
                    .is_some_and(primitive_is_symmetric_kind)
            })
    }) || is_symmetric_notation_family(&base)
        || lookup_symmetric_catalog_id(&base).is_some();

    // 0. Check explicit `refine { estimators: ... }` override first — ONLY for known
    //    cryptographic families or explicitly declared `assumption` items. Never let an
    //    undeclared assumption fabricate bit-security via `estimators:`.
    if is_known_family || is_declared {
        if let Some(spec) = lookup_estimator_override(name, &profile.estimators) {
            if let Some((c, q_bits, mut label)) =
                eval_estimator_override(spec, name, profile, lambda)
            {
                // CRITICAL SOUNDNESS GUARD: an `estimators:` override MUST NEVER raise
                // `direct_quantum_bits` above 0.0 for a Shor-broken assumption!
                if shor_broken {
                    if q_bits.unwrap_or(0.0) > 0.0 && !label.ends_with("[Shor-broken]") {
                        label.push_str(" [Shor-broken]");
                    }
                    return AssumptionEstimate {
                        classical_bits: c,
                        quantum_bits: Some(0.0),
                        label,
                        conditional_on: Vec::new(),
                        keyspace_cappable: keyspace_for_family && !shor_broken,
                    };
                }
                return AssumptionEstimate {
                    classical_bits: c,
                    quantum_bits: q_bits,
                    label,
                    conditional_on: Vec::new(),
                    keyspace_cappable: keyspace_for_family,
                };
            }
        }
    }

    // Unresolved assumption arguments fail closed instead of fabricating bits.
    if let Some(d) = desc
        && !d.resolved
    {
        return AssumptionEstimate {
            classical_bits: 0.0,
            quantum_bits: Some(0.0),
            label: "UnknownAssumptionArg(unresolved)".to_string(),
            conditional_on: Vec::new(),
            keyspace_cappable: false,
        };
    }

    // 1. LWE / Lattice-Trapdoor / NTCF / PQ-TLP family (Core-SVP) — checked BEFORE `tlp` / `ec`!
    if is_lwe_or_ntcf_family(name) {
        if let Some(sigma) = profile.param_sigma {
            if profile.param_k.is_none() {
                let n_dim = profile.param_n.unwrap_or(768) as usize;
                let q = profile.param_q.unwrap_or(3329);
                let (c, q_bits, beta) = estimate_lwe_params_core_svp(n_dim, q, sigma);
                return AssumptionEstimate {
                    classical_bits: c,
                    quantum_bits: Some(q_bits),
                    label: format!("LWE-CoreSVP(n={n_dim},q={q},sigma={sigma:.2},beta={beta})"),
                    conditional_on: Vec::new(),
                    keyspace_cappable: false,
                };
            }
        }
        let (n, k, q, eta) = profile.mlwe_params.unwrap_or_else(|| {
            let has_512 = args.iter().any(|a| a.trim() == "512") || has_token(&tokens, "512");
            let has_1024 = args.iter().any(|a| a.trim() == "1024") || has_token(&tokens, "1024");
            let has_k2 = args.iter().any(|a| a.trim() == "k=2");
            let has_k4 = args.iter().any(|a| a.trim() == "k=4");
            if has_512 || has_k2 {
                (256, 2, 3329, 3.0)
            } else if has_1024 || has_k4 {
                (256, 4, 3329, 2.0)
            } else {
                (256, 3, 3329, 2.0)
            }
        });
        let (c, q_bits, beta) = estimate_mlwe_core_svp(n, k, q, eta);
        return AssumptionEstimate {
            classical_bits: c,
            quantum_bits: Some(q_bits),
            label: format!("CoreSVP(n={n},k={k},q={q},beta={beta})"),
            conditional_on: Vec::new(),
            keyspace_cappable: false,
        };
    }

    // 2. SIS / MSIS / Ring-SIS / Lattice-Signature family (SIS Core-SVP)
    if is_sis_family(name) {
        let is_44 = compact == "mldsa44"
            || (has_token(&tokens, "ml") && has_token(&tokens, "dsa") && has_token(&tokens, "44"))
            || (has_token_or_digits(&tokens, "dilithium") && has_token(&tokens, "2"))
            || (has_token_or_digits(&tokens, "dilithium") && compact.ends_with('2'));
        let is_87 = compact == "mldsa87"
            || (has_token(&tokens, "ml") && has_token(&tokens, "dsa") && has_token(&tokens, "87"))
            || (has_token_or_digits(&tokens, "dilithium") && has_token(&tokens, "5"));
        if is_44 {
            if let Some(est) = proofoven_estimators::estimate_by_name(
                "ml-dsa-44",
                128.0,
                proofoven_estimators::SecurityMetric::BrFixed,
                false,
            ) {
                return AssumptionEstimate {
                    classical_bits: est.classical_bits,
                    quantum_bits: Some(est.quantum_bits),
                    label: "SIS-CoreSVP(ML-DSA-44)".to_string(),
                    conditional_on: Vec::new(),
                    keyspace_cappable: false,
                };
            }
        } else if is_87 {
            if let Some(est) = proofoven_estimators::estimate_by_name(
                "ml-dsa-87",
                128.0,
                proofoven_estimators::SecurityMetric::BrFixed,
                false,
            ) {
                return AssumptionEstimate {
                    classical_bits: est.classical_bits,
                    quantum_bits: Some(est.quantum_bits),
                    label: "SIS-CoreSVP(ML-DSA-87)".to_string(),
                    conditional_on: Vec::new(),
                    keyspace_cappable: false,
                };
            }
        }
        let n = profile.param_n.unwrap_or(256);
        let k = profile
            .param_k
            .unwrap_or(if profile.param_n.is_some() && n >= 512 { 1 } else { 6 });
        let q = profile.param_q.unwrap_or(8_380_417);
        let beta_sis = profile.param_beta_sis.unwrap_or(262_144.0); // 2^18
        let (c, q_bits, bkz) = estimate_sis_core_svp(n, k, q, beta_sis);
        return AssumptionEstimate {
            classical_bits: c,
            quantum_bits: Some(q_bits),
            label: format!("SIS-CoreSVP(n={n},k={k},q={q},beta_sis={beta_sis:.0},bkz={bkz})"),
            conditional_on: Vec::new(),
            keyspace_cappable: false,
        };
    }

    // 3. Shor-broken Factoring / RSA / Hidden-Order family (GNFS, quantum_bits = 0.0)
    if is_shor_factoring_family(name) {
        let default_bits = if lambda >= 128.0 { 3072.0 } else { 2048.0 };
        let bits = desc
            .and_then(|d| d.modulus_bits)
            .or_else(|| detect_rsa_bits(name))
            .or(profile.rsa_bits)
            .unwrap_or(default_bits);
        let (c, q_bits) = estimate_gnfs(bits);
        let label = if has_token(&tokens, "rsa") || compact == "strongrsa" {
            format!("GNFS(RSA-{bits:.0})")
        } else {
            format!("GNFS(N={bits:.0})")
        };
        return AssumptionEstimate {
            classical_bits: c,
            quantum_bits: Some(q_bits),
            label,
            conditional_on: Vec::new(),
            keyspace_cappable: false,
        };
    }

    // 3b. Quantum-native physical & unclonable assumptions (NoCloning, CHSH, HiddenSubspace, CosetMonogamy).
    if is_quantum_physical_assumption(name) {
        return AssumptionEstimate {
            classical_bits: lambda,
            quantum_bits: Some(lambda),
            label: "QuantumPhysical/QPT".to_string(),
            conditional_on: Vec::new(),
            keyspace_cappable: false,
        };
    }

    // 4a. User-defined fn/scheme argument: generic/conditional, or inherit worst
    //     broken/weak stdlib primitive it transitively calls.
    if let Some(d) = desc
        && d.user_defined
    {
        let user_name = d
            .user_defined_name
            .clone()
            .or_else(|| d.arg_name.clone())
            .unwrap_or_else(|| name.to_string());
        let conditional = vec![format!("{user_name} (user-defined primitive)")];
        if let Some(worst) = worst_weak_dep(&d.transitive_stdlib_deps) {
            let (c, q_bits, lbl) = estimate_catalogued_symmetric(worst);
            return AssumptionEstimate {
                classical_bits: c,
                quantum_bits: Some(q_bits),
                label: lbl.to_string(),
                conditional_on: conditional,
                keyspace_cappable: true,
            };
        }
        let (c, q_bits, lbl) = estimate_symmetric(&base, Some(lambda));
        return AssumptionEstimate {
            classical_bits: c,
            quantum_bits: Some(q_bits),
            label: lbl.to_string(),
            conditional_on: conditional,
            keyspace_cappable: true,
        };
    }

    // 4b. Resolved catalogued stdlib primitive argument (PRP(AES128), PRF(SHA256), IND_CPA(AES_GCM), ...).
    if !is_shor_dlog_family(name)
        && let Some(pid) = desc.and_then(|d| d.primitive_id)
    {
        if let Some(p) = all_primitives().iter().find(|p| p.name == pid) {
            let (c, q_bits, lbl) = estimate_catalogued_symmetric(p);
            return AssumptionEstimate {
                classical_bits: c,
                quantum_bits: Some(q_bits),
                label: lbl.to_string(),
                conditional_on: Vec::new(),
                keyspace_cappable: primitive_is_symmetric_kind(p),
            };
        }
    }

    // 4c. Assumption family itself names a catalogued symmetric primitive (e.g. AES-128).
    if let Some(cid) = lookup_symmetric_catalog_id(&base) {
        let (c, q_bits, lbl) = if cid == "AES192" {
            (192.0, 96.0, "Grover/KeySearch(AES-192)")
        } else if let Some(p) = all_primitives().iter().find(|p| p.name == cid) {
            estimate_catalogued_symmetric(p)
        } else {
            estimate_symmetric(&base, Some(lambda))
        };
        return AssumptionEstimate {
            classical_bits: c,
            quantum_bits: Some(q_bits),
            label: lbl.to_string(),
            conditional_on: Vec::new(),
            keyspace_cappable: true,
        };
    }

    // 4d. Symmetric notation family refined with `params: cipher = ...`.
    if is_symmetric_notation_family(&base) || is_symmetric_notation_family(name) {
        if let Some(sym) = &profile.sym_param {
            let (c, q_bits, label) = estimate_symmetric(sym, Some(lambda));
            return AssumptionEstimate {
                classical_bits: c,
                quantum_bits: Some(q_bits),
                label: label.to_string(),
                conditional_on: Vec::new(),
                keyspace_cappable: true,
            };
        }
    }

    // 5. Shor-broken Discrete-Log / ECC / Pairing family (Pollard-rho, quantum_bits = 0.0)
    if is_shor_dlog_family(name) {
        if let Some(curve) = desc
            .and_then(|d| d.known_curve.clone())
            .or_else(|| detect_curve_name(name))
            .or_else(|| profile.group_param.clone())
        {
            let (c, q_bits, label) = estimate_pollard_rho(&curve);
            return AssumptionEstimate {
                classical_bits: c,
                quantum_bits: Some(q_bits),
                label: label.to_string(),
                conditional_on: Vec::new(),
                keyspace_cappable: false,
            };
        }
        if let Some(order_bits) = profile.algebra_order_bits {
            return AssumptionEstimate {
                classical_bits: 0.5 * order_bits,
                quantum_bits: Some(0.0),
                label: format!("PollardRho/GGM({order_bits:.0}-bit)"),
                conditional_on: Vec::new(),
                keyspace_cappable: false,
            };
        }
        let curve = format!("P-{:.0}", (lambda * 2.0).max(256.0));
        let (c, q_bits, label) = estimate_pollard_rho(&curve);
        return AssumptionEstimate {
            classical_bits: c,
            quantum_bits: Some(q_bits),
            label: label.to_string(),
            conditional_on: Vec::new(),
            keyspace_cappable: false,
        };
    }

    // 6. Known symmetric/generic standard assumption or explicitly declared custom assumption
    if is_known_symmetric_or_generic_family(name) {
        let (c, q_bits, label) = estimate_symmetric(&base, Some(lambda));
        return AssumptionEstimate {
            classical_bits: c,
            quantum_bits: Some(q_bits),
            label: label.to_string(),
            conditional_on: Vec::new(),
            keyspace_cappable: keyspace_for_family,
        };
    }
    if is_declared {
        let (c, q_bits, _) = estimate_symmetric(&base, Some(lambda));
        return AssumptionEstimate {
            classical_bits: c,
            quantum_bits: Some(q_bits),
            label: "CustomAssumption/Grover".to_string(),
            conditional_on: Vec::new(),
            keyspace_cappable: keyspace_for_family,
        };
    }

    // 7. Unknown, undeclared assumption: fail closed instead of silently fabricating 128b!
    AssumptionEstimate {
        classical_bits: 0.0,
        quantum_bits: Some(0.0),
        label: "UnknownAssumption(unmodeled)".to_string(),
        conditional_on: Vec::new(),
        keyspace_cappable: false,
    }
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
    let (base, _) = parse_assumption_parts(bottleneck);
    let tokens = assumption_tokens(&base);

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
    } else if has_des_family_name(&base, &tokens) {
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
        let group_bits = profile.group_param.as_deref().and_then(curve_order_bits);
        let cur_bits = curve_order_bits(&cur);
        if group_bits.is_some_and(|b| b <= 192.0) || cur_bits.is_some_and(|b| b <= 192.0) {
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
    } else if bottleneck.starts_with("Birthday/") || bottleneck.starts_with("2^") {
        let req = (target + 2.0 * profile.q_h.unwrap_or(1.0).max(profile.delta.unwrap_or(1.0)).log2()).ceil() as u32;
        tips.push(format!(
            "Increase hash/security parameter lambda to >= {req} bits to overcome birthday collision loss."
        ));
    } else if direct < 1e-6 && !is_known_symmetric_or_generic_family(bottleneck) {
        let base = parse_assumption_parts(bottleneck).0;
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
    if let Some(c) = lookup_curve_exact(text) {
        return Some(c.canonical.to_string());
    }
    let (base, args) = parse_assumption_parts(text);
    if let Some(c) = lookup_curve_exact(&base) {
        return Some(c.canonical.to_string());
    }
    for a in args {
        if let Some(c) = lookup_curve_exact(&a) {
            return Some(c.canonical.to_string());
        }
    }
    for tok in text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '.' || c == '-' || c == '_')) {
        if let Some(c) = lookup_curve_exact(tok) {
            return Some(c.canonical.to_string());
        }
    }
    None
}

pub(crate) fn parse_rsa_modulus_bits(raw: &str) -> Option<f64> {
    let trimmed = raw.trim();
    let candidate = trimmed
        .split_once('=')
        .map(|(_, v)| v.trim())
        .unwrap_or(trimmed);
    let compact: String = candidate
        .chars()
        .filter(|c| !c.is_whitespace())
        .map(|c| c.to_ascii_lowercase())
        .collect();
    for prefix in ["rsa", "rsw", "tlp", "factor", "paillier", "gnfs", "rabin", "vdf"] {
        if let Some(rest) = compact.strip_prefix(prefix) {
            let digits = rest.trim_matches(|c| c == '(' || c == ')' || c == '-' || c == '_');
            if !digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit()) {
                if let Ok(v) = digits.parse::<f64>()
                    && v >= 16.0
                {
                    return Some(v);
                }
            }
        }
    }
    None
}

fn detect_rsa_bits(text: &str) -> Option<f64> {
    let trimmed = text.trim();
    if let Some(bits) = parse_rsa_modulus_bits(trimmed) {
        return Some(bits);
    }
    let (base, args) = parse_assumption_parts(trimmed);
    if let Some(bits) = parse_rsa_modulus_bits(&base) {
        return Some(bits);
    }
    for a in args {
        if let Some(bits) = parse_rsa_modulus_bits(&a) {
            return Some(bits);
        }
        if let Some(v) = eval_numeric_str(&a).or_else(|| a.trim().parse::<f64>().ok()) {
            if v >= 256.0 {
                return Some(v);
            }
        }
    }
    None
}

fn detect_sym_name(text: &str) -> Option<String> {
    let trimmed = text.trim();
    let candidate = trimmed
        .split_once('=')
        .map(|(_, v)| v.trim())
        .unwrap_or(trimmed);
    lookup_symmetric_catalog_id(candidate).map(|s| s.to_string())
}

fn round1(v: f64) -> f64 {
    if !v.is_finite() {
        return v;
    }
    (v * 10.0).round() / 10.0
}
