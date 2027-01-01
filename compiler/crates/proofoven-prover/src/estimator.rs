use std::collections::{BTreeMap, BTreeSet};
use std::f64::consts::LN_2;

use proofoven_ir::assumptions::{
    assumption_tokens, lookup_assumption_meta, normalize_ident_key as catalog_normalize_ident_key,
    AssumptionClass, AssumptionMeta,
};
use proofoven_ir::limits::{BRUTE_FORCE_MAX_KEYS, BRUTE_FORCE_MAX_KEYS_LOG2};
use proofoven_ir::primitives::{all_primitives, PrimitiveInfo, PrimitiveKind, PrimitiveStatus};
use proofoven_ir::OvenVerdict;
use proofoven_syntax::{Expr, Span, Stmt, TopDecl};

use crate::bound_algebra::{format_expr_compact, BoundExpr};
use crate::types::{
    AssumptionBitSecurity, ComplexityEstimate, ProverConfig, SecurityMetric, SecurityRegime,
};
use crate::verdict_status::EstimateStatus;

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
    /// All canonical curve/group identifiers resolved from the assumption's arguments (`Kimi:RT-7-17`).
    pub known_curves: Vec<String>,
    /// False when the argument did not resolve to any catalogued/declared symbol.
    pub resolved: bool,
    pub is_group_or_curve: bool,
    pub is_generic_symbol: bool,
    /// Catalog metadata when this is a catalogued standard assumption.
    pub meta: Option<AssumptionMeta>,
    /// True for a locally declared `assumption` with no catalog metadata.
    pub user_declared_assumption: bool,
    /// Concrete hash output bit width for CR/CRHF output-cap enforcement (`AUD-CA-2`).
    pub hash_out_bits: Option<f64>,
    /// Named assumption arguments (`MLWE(q=3329, k=1, n=256, eta=2)`, `AUD-EST-11`).
    pub named_params: BTreeMap<String, String>,
    /// True when instantiated over a full multiplicative group `Z_p^*` (`B07`/`F07`).
    pub is_multiplicative_zp_star: bool,
    /// True when instantiated over a symmetric (Type-1) bilinear pairing (`DEEP-LAT-13`).
    pub is_symmetric_pairing: bool,
    /// Bit length of `p` when instantiated over `Z_p^*(p)` (`AUD-EST-02`).
    pub zp_star_bits: Option<f64>,
}

/// Parsed deployment profile and parameters extracted from a `refine` block
/// or surrounding `algebra` / `module` declarations.
#[derive(Debug, Clone, Default)]
pub struct RefineProfile {
    pub target_bits: Option<f64>,
    pub quantum_target: bool,
    pub metric: Option<SecurityMetric>,
    pub delta: Option<f64>,
    pub q: Option<f64>,
    pub q_h: Option<f64>,
    pub lambda: Option<f64>,
    pub decl_lambda: Option<f64>,
    pub lambda_explicit_in_refine: bool,
    pub ro_output_bits: Option<f64>,
    pub group_param: Option<String>,
    /// Scoped `PrimeOrderGroup(order_bits = ...)` parameters keyed by algebra name (`DS:EXT-GW5-88`).
    pub algebra_order_bits_by_name: BTreeMap<String, f64>,
    /// Scoped `PrimeOrderGroup(secparam = ...)` parameters keyed by algebra name (`DS:EXT-GW5-88`).
    pub algebra_secparam_by_name: BTreeMap<String, f64>,
    pub algebra_is_multiplicative_group: bool,
    pub algebra_is_symmetric_pairing: bool,
    pub algebra_zp_star_bits: Option<f64>,
    pub algebra_ambiguous_bare_ints: Vec<(String, f64, Span)>,
    pub rsa_bits: Option<f64>,
    pub sym_param: Option<String>,
    pub mlwe_params: Option<(u32, u32, u32, f64)>, // (n, k, q, eta)
    pub param_n: Option<u32>,
    pub param_k: Option<u32>,
    pub param_q: Option<u64>,
    pub param_q_log2: Option<f64>,
    pub param_m: Option<usize>,
    pub param_eta: Option<f64>,
    pub param_sigma: Option<f64>,
    pub param_secret_sigma: Option<f64>,
    pub param_beta_sis: Option<f64>,
    pub explicit_params: BTreeMap<String, String>,
    /// Keys explicitly declared inside `refine ... params:` (algebraic/lattice parameters,
    /// kept isolated from `profile:` query/secparam keys so `params: Q_H = 1` never shadows
    /// `profile: q_H = 2^40`).
    pub explicit_algebraic_params: BTreeMap<String, String>,
    /// Keys explicitly declared inside `refine ... profile:` (kept isolated from
    /// `refine ... params:` so lattice modulus `params: q = 3329` never shadows
    /// adversary query count `profile: q = 2^30`).
    pub explicit_profile_params: BTreeMap<String, String>,
    pub invalid_profile_params: Vec<(String, String)>,
    pub invalid_params: Vec<(String, String)>,
    pub estimators: BTreeMap<String, String>,
    pub declared_assumptions: BTreeSet<String>,
    /// Minimum sampled key/secret entropy bits introspected from declared
    /// `assumption` `Real`/`Ideal` games, keyed by normalized assumption base name (`G14`).
    pub assumption_game_key_caps: BTreeMap<String, f64>,
    /// Resolved argument descriptors keyed by canonical assumption name (`PRP(X)`).
    pub resolved_assumptions: BTreeMap<String, ResolvedAssumptionArg>,
    /// Effective symmetric/scheme key-space bit length `log2|K|` for the theorem.
    pub scheme_key_bits: Option<f64>,
    /// Concrete hash output bit width for CR/CRHF output-cap enforcement (`AUD-CA-2`).
    pub scheme_hash_out_bits: Option<f64>,
    /// Concrete MAC / authentication tag width in bits for `EUF_CMA` / `sUF_CMA` / `INT_CTXT` caps (`Opus:RT-7-1`).
    pub scheme_mac_tag_bits: Option<f64>,
    /// Scoped numeric constant environment (`build_scoped_numeric_env`) for `const` args (`Kimi:RT-7-8/9/11`).
    pub numeric_env: BTreeMap<String, f64>,
    /// True when the theorem has no `bound:` and no proof-hop loss to estimate.
    pub bound_missing: bool,
}

fn key_norm(s: &str) -> String {
    normalize_ident_key(s)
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
                            match key_norm(&map_expr_text(&k.node)).as_str() {
                                "mode" => mode = Some(map_expr_text(&v.node)),
                                "bits" => bits = Some(map_expr_text(&v.node)),
                                _ => {}
                            }
                        }
                        if let Some(m) = mode {
                            prof.quantum_target = key_norm(&m) == "quantum";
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
        // Pass 1: extract module/secparam defaults using full numeric expression eval
        // so `secparam lambda = 20 + 20` evaluates to 40.0 and module-scoped defaults
        // override outer defaults when `decls` is ordered outer-to-inner.
        let mut decl_env = build_assumption_numeric_env(decls, None);
        for decl in decls {
            match &decl.node {
                TopDecl::Const { name, value, .. } => {
                    if let Some(v) = crate::keyspace::eval_expr_numeric(&value.node, &decl_env) {
                        decl_env.insert(name.clone(), v);
                    }
                }
                TopDecl::Module { params, .. } => {
                    for p in params {
                        if let Some(def) = &p.default {
                            let v = crate::keyspace::eval_expr_numeric(&def.node, &decl_env);
                            match p.name.as_str() {
                                "lambda" => {
                                    if let Some(lv) = v {
                                        self.decl_lambda = Some(lv);
                                        decl_env.insert("lambda".to_string(), lv);
                                    }
                                    if !self.lambda_explicit_in_refine && v.is_some() {
                                        self.lambda = v;
                                    }
                                }
                                "delta" if self.delta.is_none() => {
                                    if v.is_some_and(|x| !x.is_finite() || x < 1.0 - 1e-12) {
                                        self.invalid_profile_params.push((
                                            "delta".to_string(),
                                            format!(
                                                "invalid module parameter 'delta = {v:?}': must be finite and >= 1 (bound algebra assumes symbolic multipliers >= 1)"
                                            ),
                                        ));
                                    }
                                    self.delta = v;
                                }
                                _ => {
                                    if let Some(pv) = v {
                                        decl_env.insert(p.name.clone(), pv);
                                    }
                                }
                            }
                        }
                    }
                }
                TopDecl::SecParam { name, default } => {
                    if let Some(def) = default {
                        let v = crate::keyspace::eval_expr_numeric(&def.node, &decl_env);
                        if name == "lambda" {
                            if let Some(lv) = v {
                                self.decl_lambda = Some(lv);
                                decl_env.insert("lambda".to_string(), lv);
                            }
                            if !self.lambda_explicit_in_refine && v.is_some() {
                                self.lambda = v;
                            }
                        } else if let Some(sv) = v {
                            decl_env.insert(name.clone(), sv);
                        }
                    }
                }
                TopDecl::Assumption { name, .. } => {
                    let base = normalize_ident_key(
                        name.split('(').next().unwrap_or(name).trim(),
                    );
                    if !base.is_empty() {
                        self.declared_assumptions.insert(base);
                    }
                }
                _ => {}
            }
        }

        // AUD-EST-4: Reject refine lambda that disagrees with declared secparam lambda,
        // and clamp to the weaker (minimum) value.
        if self.lambda_explicit_in_refine
            && let (Some(dl), Some(rl)) = (self.decl_lambda, self.lambda)
            && (rl - dl).abs() > 1e-9
        {
            self.invalid_profile_params.push((
                "lambda".to_string(),
                format!("refine lambda ({rl}) disagrees with declared secparam lambda={dl}"),
            ));
            self.lambda = Some(dl.min(rl));
        }

        // Merge pre-seeded scoped numeric env (from `build_scoped_numeric_env`) so
        // `const` bindings referenced in `PrimeOrderGroup(order_bits = OB)` and
        // `assuming MLWE/LWE/DLOG/DDH/CDH/SIS(...)` resolve identically across passes.
        for (k, v) in &self.numeric_env {
            if k != "lambda" || self.decl_lambda.is_none() {
                decl_env.insert(k.clone(), *v);
            }
        }
        for (k, v) in &decl_env {
            self.numeric_env.entry(k.clone()).or_insert(*v);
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
                                if let Some(bits) =
                                    crate::keyspace::eval_expr_numeric(&w.node, &decl_env)
                                {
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
                    self.parse_algebra_special_bounds(bounds, alias.as_ref());
                    self.parse_prime_order_group_bounds(name, bounds, decl.span, &decl_env);
                }
                _ => {}
            }
        }

        // Pass 3 (G14 / RT-7-1): Introspect sampled key/secret entropy inside declared
        // `TopDecl::Assumption` Real/Ideal games so assumptions like `OT_IND` with
        // `k <-$ Bits(1)` are capped to their true keyspace entropy rather than `lambda`.
        let mut num_env = build_assumption_numeric_env(decls, self.lambda);
        for (k, v) in &self.numeric_env {
            if k != "lambda" || self.lambda.is_none() {
                num_env.insert(k.clone(), *v);
            }
        }
        for (k, v) in self
            .explicit_algebraic_params
            .iter()
            .chain(self.explicit_params.iter())
            .chain(self.explicit_profile_params.iter())
        {
            if let Some(n) = eval_numeric_str(v).or_else(|| v.trim().parse::<f64>().ok()) {
                num_env.insert(k.clone(), n);
            }
        }
        for decl in decls {
            if let TopDecl::Assumption { name, games, .. } = &decl.node {
                let base = normalize_ident_key(
                    name.split('(').next().unwrap_or(name).trim(),
                );
                if base.is_empty() {
                    continue;
                }
                if let Some(min_bits) = assumption_games_min_key_bits(games, &num_env) {
                    self.assumption_game_key_caps
                        .entry(base)
                        .and_modify(|prev| *prev = prev.min(min_bits))
                        .or_insert(min_bits);
                }
            }
        }
    }

    fn parse_algebra_special_bounds(
        &mut self,
        bounds: &[String],
        alias: Option<&proofoven_syntax::TypeExpr>,
    ) {
        for bound in bounds {
            let trimmed = bound.trim();
            if proofoven_ir::assumptions::is_multiplicative_zp_star_name(trimmed) {
                self.algebra_is_multiplicative_group = true;
                if self.algebra_zp_star_bits.is_none() {
                    self.algebra_zp_star_bits = extract_zp_star_bits_from_text(trimmed);
                }
            }
            if proofoven_ir::assumptions::is_symmetric_pairing_name(trimmed) {
                self.algebra_is_symmetric_pairing = true;
            }
        }
        if let Some(proofoven_syntax::TypeExpr::Named { path, args }) = alias {
            if let Some(last) = path.last() {
                if proofoven_ir::assumptions::is_multiplicative_zp_star_name(last) {
                    self.algebra_is_multiplicative_group = true;
                    if self.algebra_zp_star_bits.is_none() {
                        for a in args {
                            let text = match a {
                                proofoven_syntax::TypeArg::Expr(e) => format_expr_compact(&e.node),
                                proofoven_syntax::TypeArg::Named { name, value } => {
                                    let vtxt = match value.as_ref() {
                                        proofoven_syntax::TypeArg::Expr(e) => {
                                            format_expr_compact(&e.node)
                                        }
                                        other => format!("{other:?}"),
                                    };
                                    format!("{name}={vtxt}")
                                }
                                other => format!("{other:?}"),
                            };
                            if let Some(bits) = extract_zp_star_bits_from_text(&text)
                                .or_else(|| parse_bit_width_str(&text))
                            {
                                self.algebra_zp_star_bits = Some(bits);
                                break;
                            }
                        }
                    }
                }
                if proofoven_ir::assumptions::is_symmetric_pairing_name(last) {
                    self.algebra_is_symmetric_pairing = true;
                }
            }
        }
    }

    fn parse_prime_order_group_bounds(
        &mut self,
        alg_name: &str,
        bounds: &[String],
        span: Span,
        env: &crate::keyspace::NumericEnv,
    ) {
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
                            if let Some(num) = eval_num_with_env(val, env) {
                                self.algebra_order_bits_by_name
                                    .insert(alg_name.to_string(), num);
                            }
                        }
                        "secparam" => {
                            if val == "lambda" {
                                self.algebra_secparam_by_name
                                    .insert(alg_name.to_string(), self.lambda.unwrap_or(128.0));
                            } else if let Some(num) = eval_num_with_env(val, env) {
                                self.algebra_secparam_by_name
                                    .insert(alg_name.to_string(), num);
                            }
                        }
                        _ => {}
                    }
                } else if arg.chars().next().is_some_and(|c| c.is_ascii_digit())
                    && let Some(num) = eval_num_with_env(arg, env)
                {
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
                    if num >= 160.0 {
                        self.algebra_order_bits_by_name
                            .entry(alg_name.to_string())
                            .or_insert(num);
                    }
                }
            }
        }
    }

    fn apply_profile_pair(&mut self, key: &str, val: &str) {
        let kn = key_norm(key);
        // AUD-EST-5: detect contradictory case-only duplicate keys within `profile:`
        // (e.g. `q_V = 16` vs `Q_V = 2^40`), isolated from algebraic `params:` keys.
        if let Some((prev_k, prev_v)) = self
            .explicit_profile_params
            .iter()
            .find(|(k, _)| key_norm(k) == kn && k.as_str() != key)
        {
            let same_num = match (eval_log2_numeric_str(prev_v), eval_log2_numeric_str(val)) {
                (Some(a), Some(b)) => (a - b).abs() <= 1e-9,
                _ => prev_v.trim() == val.trim(),
            };
            if !same_num {
                self.invalid_profile_params.push((
                    key.to_string(),
                    format!("contradictory duplicate profile key '{key}={val}' conflicts with '{prev_k}={prev_v}'"),
                ));
            }
        }

        let is_query_key = kn == "qh"
            || kn == "q"
            || key.starts_with("q_")
            || key.starts_with("Q_");

        if is_query_key {
            let valid_log2 = eval_log2_numeric_str(val);
            if valid_log2.is_none_or(|l2| !l2.is_finite() || l2 < -1e-9) {
                self.invalid_profile_params.push((
                    key.to_string(),
                    format!("invalid query count '{key} = {val}': must be finite and >= 1"),
                ));
            }
        }

        match kn.as_str() {
            "delta" => {
                let v = eval_numeric_str(val);
                if v.is_none_or(|x| !x.is_finite() || x < 1.0 - 1e-12) {
                    self.invalid_profile_params.push((
                        key.to_string(),
                        format!(
                            "invalid profile parameter '{key} = {val}': must be finite and >= 1 (bound algebra assumes symbolic multipliers >= 1)"
                        ),
                    ));
                }
                self.delta = v;
                self.explicit_params.insert(key.to_string(), val.to_string());
                self.explicit_profile_params
                    .insert(key.to_string(), val.to_string());
            }
            "qh" => {
                // Separate `q_H` from `q` (`AUD-EST-9`).
                self.q_h = eval_numeric_str(val).or_else(|| {
                    eval_log2_numeric_str(val)
                        .filter(|l2| l2.is_finite() && *l2 >= -1e-9)
                        .map(|_| f64::MAX)
                });
                self.explicit_params.insert(key.to_string(), val.to_string());
                self.explicit_profile_params
                    .insert(key.to_string(), val.to_string());
            }
            "q" => {
                // Separate `q` from `q_H` (`AUD-EST-9`).
                self.q = eval_numeric_str(val).or_else(|| {
                    eval_log2_numeric_str(val)
                        .filter(|l2| l2.is_finite() && *l2 >= -1e-9)
                        .map(|_| f64::MAX)
                });
                self.explicit_params.insert(key.to_string(), val.to_string());
                self.explicit_profile_params
                    .insert(key.to_string(), val.to_string());
            }
            "lambda" => {
                let v = eval_numeric_str(val);
                if v.is_none_or(|x| !x.is_finite() || x <= 0.0) {
                    self.invalid_profile_params.push((
                        key.to_string(),
                        format!("invalid profile parameter '{key} = {val}': must be finite and > 0"),
                    ));
                }
                self.lambda = v;
                self.lambda_explicit_in_refine = true;
            }
            "metric" => {
                // Invalid values are rejected by the parser; never coerce silently.
                self.metric = match key_norm(val).as_str() {
                    "brfixed" | "br" => Some(SecurityMetric::BrFixed),
                    "mwworkfactor" | "mw" => Some(SecurityMetric::MwWorkfactor),
                    _ => self.metric,
                };
            }
            _ => {
                self.explicit_params
                    .insert(key.to_string(), val.to_string());
                self.explicit_profile_params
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
        self.explicit_algebraic_params
            .insert(key_norm(key), val.to_string());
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
                match eval_numeric_str(val) {
                    Some(nv)
                        if nv.is_finite()
                            && nv >= 1.0
                            && (nv - nv.round()).abs() < 1e-9
                            && nv <= u32::MAX as f64 =>
                    {
                        self.param_n = Some(nv.round() as u32);
                    }
                    _ => {
                        self.invalid_params.push((
                            key.to_string(),
                            format!("invalid lattice dimension n = '{val}': must be a finite positive integer"),
                        ));
                    }
                }
            }
            "k" => {
                match eval_numeric_str(val) {
                    Some(kv)
                        if kv.is_finite()
                            && kv >= 1.0
                            && (kv - kv.round()).abs() < 1e-9
                            && kv <= u32::MAX as f64 =>
                    {
                        self.param_k = Some(kv.round() as u32);
                    }
                    _ => {
                        self.invalid_params.push((
                            key.to_string(),
                            format!("invalid lattice rank k = '{val}': must be a finite positive integer"),
                        ));
                    }
                }
            }
            "q" => {
                match eval_log2_numeric_str(val) {
                    Some(log2_q) if log2_q.is_finite() => {
                        self.param_q_log2 = Some(log2_q);
                        if log2_q < 3.0_f64.log2() - 1e-9 {
                            self.invalid_params.push((
                                key.to_string(),
                                format!("invalid modulus q = '{val}': must be >= 3"),
                            ));
                        }
                        self.param_q = eval_numeric_str(val).and_then(|qv| {
                            if qv.is_finite()
                                && qv >= 0.0
                                && qv <= u64::MAX as f64
                                && (qv - qv.round()).abs() < 1e-6
                            {
                                Some(qv.round() as u64)
                            } else {
                                None
                            }
                        });
                    }
                    _ => {
                        self.param_q_log2 = None;
                        self.param_q = None;
                        self.invalid_params.push((
                            key.to_string(),
                            format!("invalid modulus q = '{val}': must be a finite integer >= 3"),
                        ));
                    }
                }
            }
            "m" => {
                match eval_numeric_str(val) {
                    Some(mv)
                        if mv.is_finite()
                            && mv >= 1.0
                            && (mv - mv.round()).abs() < 1e-9
                            && mv <= usize::MAX as f64 =>
                    {
                        self.param_m = Some(mv.round() as usize);
                    }
                    _ => {
                        self.invalid_params.push((
                            key.to_string(),
                            format!("invalid sample count m = '{val}': must be a finite positive integer"),
                        ));
                    }
                }
            }
            "eta" => {
                match eval_numeric_str(val) {
                    Some(ev) if ev.is_finite() => {
                        self.param_eta = Some(ev);
                    }
                    _ => {
                        self.invalid_params.push((
                            key.to_string(),
                            format!("invalid CBD parameter eta = '{val}': must be finite"),
                        ));
                    }
                }
            }
            "sigma" => {
                match eval_numeric_str(val) {
                    Some(sv) if sv.is_finite() => {
                        self.param_sigma = Some(sv);
                    }
                    _ => {
                        self.invalid_params.push((
                            key.to_string(),
                            format!("invalid noise parameter sigma = '{val}': must be finite"),
                        ));
                    }
                }
            }
            "secret_sigma" => {
                match eval_numeric_str(val) {
                    Some(sv) if sv.is_finite() => {
                        self.param_secret_sigma = Some(sv);
                    }
                    _ => {
                        self.invalid_params.push((
                            key.to_string(),
                            format!("invalid secret noise parameter secret_sigma = '{val}': must be finite"),
                        ));
                    }
                }
            }
            "beta" | "beta_sis" => {
                match eval_numeric_str(val) {
                    Some(bv) if bv.is_finite() => {
                        self.param_beta_sis = Some(bv);
                    }
                    _ => {
                        self.invalid_params.push((
                            key.to_string(),
                            format!("invalid SIS norm bound {key} = '{val}': must be finite"),
                        ));
                    }
                }
            }
            "N" | "n_rsa" | "modulus" | "rsa_bits" | "n_bits" => {
                if let Some(bits) = detect_rsa_bits(val).or_else(|| eval_numeric_str(val)) {
                    self.rsa_bits = Some(bits);
                } else {
                    self.invalid_params.push((
                        key.to_string(),
                        format!("invalid modulus bit length {key} = '{val}'"),
                    ));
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

/// Normalize an identifier for exact alias matching (strip separators, lowercase).
/// The implementation lives in the shared catalog module so this file contains no
/// ad-hoc name-based family decisions.
pub(crate) fn normalize_ident_key(s: &str) -> String {
    catalog_normalize_ident_key(s)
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
    pub pairing_friendly: bool,
}

/// Exact curve/group lookup by canonical or common alias. Never substring-based.
pub(crate) fn lookup_curve_exact(name: &str) -> Option<CurveInfo> {
    let key = normalize_ident_key(name);
    if key.is_empty() {
        return None;
    }
    let stripped = key.strip_prefix("curve").unwrap_or(&key);
    let curve = |canonical: &'static str, order_bits: f64, pairing_friendly: bool| {
        Some(CurveInfo {
            canonical,
            order_bits,
            pairing_friendly,
        })
    };
    match stripped {
        "p192" | "secp192" | "secp192r1" => curve("Curve.P192", 192.0, false),
        "ristretto255" | "ristretto" => curve("Ristretto255", 252.8, false),
        "curve25519" | "25519" => curve("Curve25519", 252.8, false),
        "ed25519" => curve("Ed25519", 252.8, false),
        "x25519" => curve("X25519", 252.8, false),
        "p256" | "secp256" | "secp256r1" | "secp256k1" => curve("Curve.P256", 256.0, false),
        "p384" | "secp384" | "secp384r1" => curve("Curve.P384", 384.0, false),
        "p521" | "secp521" | "secp521r1" => curve("Curve.P521", 521.0, false),
        "448" | "curve448" => curve("Curve448", 446.0, false),
        "bls12381" => curve("BLS12-381", 255.0, true),
        "bn254" => curve("BN254", 254.0, true),
        _ => None,
    }
}

/// Strip matching outer balanced parentheses around `s` only when the leading `(`
/// matches the trailing `)`.
fn strip_outer_balanced_parens(mut s: &str) -> &str {
    loop {
        let t = s.trim();
        let bytes = t.as_bytes();
        if bytes.len() < 2 || bytes[0] != b'(' || bytes[bytes.len() - 1] != b')' {
            return t;
        }
        let mut depth = 0i32;
        let mut wraps_whole = true;
        for (idx, ch) in t.char_indices() {
            match ch {
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => {
                    depth -= 1;
                    if depth == 0 && idx + ch.len_utf8() < t.len() {
                        wraps_whole = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps_whole && depth == 0 {
            s = &t[1..t.len() - 1];
        } else {
            return t;
        }
    }
}

/// Split a top-level assumption disjunction `A | B | C` (including nested parenthesized
/// disjunctions such as `(A | A) | A` or `A | (B | C)`) into flat disjunct slices.
pub(crate) fn split_top_level_disjunction(raw: &str) -> Vec<&str> {
    fn collect<'a>(s: &'a str, out: &mut Vec<&'a str>) {
        let stripped = strip_outer_balanced_parens(s);
        if stripped.is_empty() {
            return;
        }
        let mut depth = 0i32;
        let mut start = 0usize;
        let mut found_pipe = false;
        for (idx, ch) in stripped.char_indices() {
            match ch {
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                '|' if depth == 0 => {
                    found_pipe = true;
                    collect(&stripped[start..idx], out);
                    start = idx + ch.len_utf8();
                }
                _ => {}
            }
        }
        if found_pipe {
            collect(&stripped[start..], out);
        } else {
            out.push(stripped);
        }
    }
    let mut out = Vec::new();
    collect(raw, &mut out);
    out
}

/// Returns `true` if the named cryptographic assumption is broken in polynomial
/// time by Shor's algorithm, according to the catalogued family metadata.
/// For a top-level disjunction `A | B`, returns `true` only when every disjunct
/// is Shor-broken or cryptanalytically broken.
pub fn is_shor_broken_assumption(name: &str) -> bool {
    let disjuncts = split_top_level_disjunction(name);
    if disjuncts.len() >= 2 {
        return disjuncts
            .iter()
            .all(|d| lookup_assumption_meta(d).is_some_and(|m| m.shor_broken || m.broken));
    }
    lookup_assumption_meta(name).is_some_and(|m| m.shor_broken)
}

pub(crate) fn is_decision_family(name: &str) -> bool {
    lookup_assumption_meta(name).is_some_and(|m| m.decision)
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

fn gnfs_x(bits: f64) -> f64 {
    let ln_n = bits * LN_2;
    (64.0 / 9.0_f64).cbrt() * ln_n.cbrt() * ln_n.ln().powf(2.0 / 3.0) / LN_2
}

/// GNFS bit-security estimate for RSA / integer factoring using
/// `L_N[1/3, (64/9)^(1/3)]`, piecewise-linearly calibrated in `x = gnfs_x(bits)`
/// through the exact NIST SP 800-57 Part 1 Rev. 5 Table 2 anchors.
/// Returns `(classical_bits, quantum_shor_bits)`.
pub fn estimate_gnfs(modulus_bits: f64) -> (f64, f64) {
    if !modulus_bits.is_finite() || modulus_bits <= 16.0 {
        return (0.0, 0.0);
    }
    const ANCHORS: [(f64, f64); 5] = [
        (1024.0, 80.0),
        (2048.0, 112.0),
        (3072.0, 128.0),
        (7680.0, 192.0),
        (15360.0, 256.0),
    ];
    let x = gnfs_x(modulus_bits);
    let classical = if modulus_bits <= ANCHORS[0].0 {
        x - (gnfs_x(ANCHORS[0].0) - ANCHORS[0].1)
    } else if modulus_bits >= ANCHORS[ANCHORS.len() - 1].0 {
        let last = ANCHORS[ANCHORS.len() - 1];
        x - (gnfs_x(last.0) - last.1)
    } else {
        let mut val = x;
        for w in ANCHORS.windows(2) {
            let (b0, s0) = w[0];
            let (b1, s1) = w[1];
            if modulus_bits <= b1 {
                let x0 = gnfs_x(b0);
                let x1 = gnfs_x(b1);
                let t = (x - x0) / (x1 - x0);
                val = s0 + t * (s1 - s0);
                break;
            }
        }
        val
    };
    (classical.max(0.0), 0.0)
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

fn symmetric_status_for_primitive(p: &PrimitiveInfo) -> EstimateStatus {
    match p.name {
        "RC4" => EstimateStatus::broken("StreamCipher"),
        "AES_ECB" => EstimateStatus::broken("DeterministicMode"),
        _ => EstimateStatus::Ok,
    }
}

fn symmetric_status_for_name(name: &str) -> EstimateStatus {
    let Some(canonical) = lookup_symmetric_catalog_id(name) else {
        return EstimateStatus::Ok;
    };
    let Some(p) = all_primitives().iter().find(|p| p.name == canonical) else {
        return EstimateStatus::Ok;
    };
    symmetric_status_for_primitive(p)
}

fn estimate_catalogued_symmetric(
    p: &PrimitiveInfo,
    meta: Option<AssumptionMeta>,
) -> (f64, f64, &'static str) {
    if p.status != PrimitiveStatus::Broken {
        let out_bits = p.signature.tag_or_out_bits as f64;
        if let Some(m) = meta {
            if m.id == "crhf" && out_bits > 0.0 {
                if p.kind == PrimitiveKind::Mac || p.kind == PrimitiveKind::Hash {
                    let lbl = match p.name {
                        "SHA512" | "SHA3_512" => "CollisionSearch(256-bit)",
                        _ => "CollisionSearch(128-bit)",
                    };
                    return (out_bits * 0.5, out_bits / 3.0, lbl);
                }
            } else if m.id == "preimage" && p.kind == PrimitiveKind::Hash && out_bits > 0.0 {
                let lbl = match p.name {
                    "SHA512" | "SHA3_512" => "Grover/Preimage(512-bit)",
                    _ => "Grover/Preimage(256-bit)",
                };
                return (out_bits, out_bits * 0.5, lbl);
            } else if matches!(m.id, "owf" | "prg")
                && p.kind == PrimitiveKind::Hash
                && out_bits > 0.0
            {
                let lbl = match p.name {
                    "SHA512" | "SHA3_512" => "Grover/Preimage(512-bit)",
                    _ => "Grover/Preimage(256-bit)",
                };
                return (out_bits, out_bits * 0.5, lbl);
            }
        }
    }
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
    estimate_catalogued_symmetric(p, None)
}

fn to_est_metric(metric: SecurityMetric) -> proofoven_estimators::SecurityMetric {
    match metric {
        SecurityMetric::BrFixed => proofoven_estimators::SecurityMetric::BrFixed,
        SecurityMetric::MwWorkfactor => proofoven_estimators::SecurityMetric::MwWorkfactor,
    }
}

fn format_q_label(log2_q: f64, exact_q: Option<u64>) -> String {
    if let Some(q) = exact_q {
        if log2_q < 53.0 {
            return q.to_string();
        }
    }
    format!("2^{log2_q:.1}")
}

/// Core-SVP screening estimator for Module-LWE `(n, k, log2_q, eta)` in log2-modulus space
/// under the selected `SecurityMetric` (`R5-EST-02`, `DEEP-LAT-01`).
pub fn estimate_mlwe_core_svp_log2_q(
    n: u32,
    k: u32,
    log2_q: f64,
    eta: f64,
    metric: SecurityMetric,
) -> (f64, f64, u32) {
    if proofoven_estimators::lwe::validate_mlwe_cbd_params_log2_q(n, k, log2_q, eta).is_err() {
        return (0.0, 0.0, 0);
    }
    let d_lat = (n as usize).saturating_mul(k as usize);
    let sigma = (eta / 2.0).sqrt();
    let est = proofoven_estimators::lwe::estimate_lwe_log2_q(
        d_lat,
        log2_q,
        sigma,
        d_lat,
        sigma,
        &format!("MLWE(n={n},k={k},log2_q={log2_q:.2},eta={eta:.1})"),
        128.0,
        to_est_metric(metric),
        false,
    );
    let bkz = est
        .attacks
        .iter()
        .filter_map(|a| a.block_size_beta)
        .min()
        .unwrap_or_else(|| {
            if est.classical_bits > 0.0 {
                (est.classical_bits / 0.292).round().max(2.0) as usize
            } else {
                0
            }
        }) as u32;
    (est.classical_bits, est.quantum_bits, bkz)
}

/// Core-SVP screening estimator for Module-LWE `(n, k, q, eta)`.
///
/// Always runs the `proofoven-estimators` LWE attack suite on the full
/// parameter tuple (including noise `eta`), using CBD standard deviation
/// `sigma = sqrt(eta / 2)`. Returns `(classical_bits, quantum_bits, bkz_beta)`.
pub fn estimate_mlwe_core_svp(n: u32, k: u32, q: u32, eta: f64) -> (f64, f64, u32) {
    if q <= 2 {
        return (0.0, 0.0, 0);
    }
    estimate_mlwe_core_svp_log2_q(n, k, (q as f64).log2(), eta, SecurityMetric::BrFixed)
}

/// Core-SVP screening estimator for SIS / Module-SIS `(n, k, q, beta_sis)`.
///
/// Uses the Micciancio-Regev / Gama-Nguyen GSA BKZ attack model with Chen-Nguyen root
/// Hermite factor `ln_delta_beta(beta)`:
/// - Plain SIS (`k >= n`): `n_eq = n`, lattice dimension cap `d_max = k.min(4096)`.
/// - Module-SIS (`k < n`, e.g. Dilithium/ML-DSA): `n_eq = n * k`, `d_max = (2 * n_eq).min(4096)`.
///
/// At optimal clamped subdimension `d* = sqrt(n_eq * ln(q) / ln_delta_beta(beta)).clamp(2, d_max)`,
/// the attack succeeds when `(d* - 1) * ln_delta_beta(beta) + (n_eq / d*) * ln(q) <= ln(beta_sis)`.
///
/// Candidate block size `beta` is strictly clamped to `2..=d_max`. Returns `(0.0, 0.0, 0)` when
/// parameters are invalid or no BKZ block size within `d_max` succeeds.
/// Costs are scored with BDGL16 classical (`0.292 * beta`) and Laarhoven quantum
/// (`0.265 * beta`) Core-SVP models. Returns `(classical_bits, quantum_bits, bkz_beta)`.
pub fn estimate_sis_core_svp(n: u32, k: u32, q: u64, beta_sis: f64) -> (f64, f64, u32) {
    if q <= 2 || n == 0 || k == 0 || !beta_sis.is_finite() || beta_sis < 1.0 || beta_sis >= q as f64
    {
        return (0.0, 0.0, 0);
    }
    let (n_eq, d_max): (f64, usize) = if k >= n {
        (n as f64, (k as usize).min(4096))
    } else {
        let neq = (n as usize).saturating_mul(k as usize);
        (neq as f64, neq.saturating_mul(2).min(4096))
    };
    if d_max < 2 {
        return (0.0, 0.0, 0);
    }
    let d_max_f = d_max as f64;
    let ln_q = (q as f64).ln();
    let ln_target = beta_sis.max(2.0).ln();

    // Find the smallest BKZ block size `beta` in `[2, d_max]` where the GSA attack succeeds.
    let succeeds = |beta: usize| -> bool {
        let ln_delta = proofoven_estimators::lwe::ln_delta_beta(beta);
        if !ln_delta.is_finite() || ln_delta <= 0.0 {
            return false;
        }
        let d_star = (n_eq * ln_q / ln_delta).sqrt().clamp(2.0, d_max_f);
        let lhs = (d_star - 1.0) * ln_delta + (n_eq / d_star) * ln_q;
        lhs <= ln_target
    };

    let mut lo = 2usize;
    let mut hi = d_max;
    if !succeeds(hi) {
        return (0.0, 0.0, 0);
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

/// Estimate custom LWE parameters `(n_total, log2_q, sigma, m, secret_sigma)` via `proofoven-estimators` Core-SVP.
fn estimate_lwe_params_core_svp_log2_q(
    n_total: usize,
    log2_q: f64,
    sigma: f64,
    m: usize,
    secret_sigma: f64,
    metric: SecurityMetric,
) -> (f64, f64, u32) {
    let est = proofoven_estimators::lwe::estimate_lwe_log2_q(
        n_total,
        log2_q,
        sigma,
        m,
        secret_sigma,
        &format!("LWE(n={n_total},log2_q={log2_q:.2},m={m})"),
        128.0,
        to_est_metric(metric),
        false,
    );
    let bkz = est
        .attacks
        .iter()
        .filter_map(|a| a.block_size_beta)
        .min()
        .unwrap_or_else(|| {
            if est.classical_bits > 0.0 {
                (est.classical_bits / 0.292).round() as usize
            } else {
                0
            }
        }) as u32;
    (est.classical_bits, est.quantum_bits, bkz)
}

/// Diagnostic raised while estimating a theorem (missing deployment parameters,
/// undefined bound symbols, invalid/raising estimator overrides, etc.).
#[derive(Debug, Clone)]
pub struct EstimatorIssue {
    pub code: &'static str,
    pub verdict: OvenVerdict,
    pub message: String,
    pub repair: String,
}

fn push_issue_with_verdict(
    issues: &mut Vec<EstimatorIssue>,
    code: &'static str,
    verdict: OvenVerdict,
    message: String,
    repair: String,
) {
    if issues.iter().any(|i| i.code == code && i.message == message) {
        return;
    }
    issues.push(EstimatorIssue {
        code,
        verdict,
        message,
        repair,
    });
}

fn push_issue(issues: &mut Vec<EstimatorIssue>, code: &'static str, message: String, repair: String) {
    push_issue_with_verdict(issues, code, OvenVerdict::Underbaked, message, repair);
}

/// Exact log-sum-exp union bound combining independent advantage terms `2^(-b_i)` (`AUD-EST-1`).
fn union_bound_bits(terms: &[f64]) -> f64 {
    if terms.is_empty() {
        return f64::INFINITY;
    }
    let mut b_min = f64::INFINITY;
    for &b in terms {
        if !b.is_finite() || b <= 0.0 {
            return 0.0;
        }
        if b < b_min {
            b_min = b;
        }
    }
    let sum_exp: f64 = terms.iter().map(|&b| 2.0_f64.powf(-(b - b_min))).sum();
    (b_min - sum_exp.log2()).max(0.0)
}

/// Floor to 0.1 bits so security estimates never round upward (`AUD-EST-2`).
fn floor1(v: f64) -> f64 {
    if !v.is_finite() {
        return v;
    }
    (v * 10.0 + 1e-9).floor() / 10.0
}

fn assump_matches_forked(forked_entry: &str, name: &str) -> bool {
    let f_key = normalize_ident_key(forked_entry);
    let n_key = normalize_ident_key(name);
    if f_key == n_key {
        return true;
    }
    let (f_base, f_args) = parse_assumption_parts(forked_entry);
    if f_args.is_empty() {
        let (n_base, _) = parse_assumption_parts(name);
        return normalize_ident_key(&f_base) == normalize_ident_key(&n_base);
    }
    false
}

struct EvaluatedDisjunct {
    name: String,
    est: AssumptionEstimate,
    family_id: String,
    direct_c: f64,
    direct_q: Option<f64>,
    provable_c: f64,
    provable_q: Option<f64>,
    active_provable: f64,
    active_direct: f64,
    comp_hard: bool,
    issues: Vec<EstimatorIssue>,
}

#[allow(clippy::too_many_arguments)]
fn eval_single_assumption_term(
    name: &str,
    profile: &RefineProfile,
    lambda_for_catalog: f64,
    metric: SecurityMetric,
    mult_loss_bits: f64,
    coeff_has_missing_vars: bool,
    exp_den: u32,
    root_exponent: f64,
    forked_assumps: &BTreeSet<String>,
    is_quantum: bool,
) -> EvaluatedDisjunct {
    let fallback = if profile.resolved_assumptions.contains_key(name) {
        None
    } else {
        Some(fallback_resolve_assumption_arg(name))
    };
    let desc = profile
        .resolved_assumptions
        .get(name)
        .or(fallback.as_ref());
    let is_decision = desc
        .and_then(|d| d.meta)
        .map(|m| m.decision)
        .unwrap_or_else(|| is_decision_family(name));

    let mut local_issues = Vec::new();
    let mut est = classify_and_estimate_assumption(
        name,
        profile,
        lambda_for_catalog,
        metric,
        desc,
        &mut local_issues,
    );

    // G14 (RT-7-1): Monotonic assumption-game keyspace entropy cap (not applicable to
    // lattice ring-element coefficients `u <-$ Z_q` whose dimension is `n * k`, not 1).
    let (assump_base_raw, _) = parse_assumption_parts(name);
    let assump_base_key = normalize_ident_key(&assump_base_raw);
    let is_lattice_class = desc
        .and_then(|d| d.meta)
        .or_else(|| lookup_assumption_meta(&assump_base_raw))
        .is_some_and(|m| matches!(m.class, AssumptionClass::LatticeLwe | AssumptionClass::LatticeSis));
    let game_key_cap = if is_lattice_class {
        None
    } else {
        profile
            .assumption_game_key_caps
            .get(&assump_base_key)
            .copied()
            .or_else(|| {
                assump_base_raw.rsplit_once('.').and_then(|(_, suf)| {
                    profile
                        .assumption_game_key_caps
                        .get(&normalize_ident_key(suf))
                        .copied()
                })
            })
    };
    if let Some(cap) = game_key_cap {
        let cap_bits = cap.max(0.0);
        let lowered_c = cap_bits + 1e-9 < est.classical_bits;
        let lowered_q = est.quantum_bits.is_some_and(|q| 0.5 * cap_bits + 1e-9 < q);
        est.classical_bits = est.classical_bits.min(cap_bits);
        est.quantum_bits = est.quantum_bits.map(|q| q.min(0.5 * cap_bits));
        if lowered_c || lowered_q {
            est.label = format!("{} [assumption game keyspace cap]", est.label);
            est.key_cap_derived = true;
        }
    }

    // DEEP-LAT-06: Universal monotonic keyspace cap across ALL assumption classes.
    // Symmetric/scheme security is bounded by log2|K| classically and log2|K|/2 under Grover.
    {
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
            let cap_bits = cap.max(0.0);
            let within_ceiling = cap_bits <= BRUTE_FORCE_MAX_KEYS_LOG2 as f64
                && (if cap_bits < 127.0 {
                    (1u128 << cap_bits.round() as u32) <= BRUTE_FORCE_MAX_KEYS
                } else {
                    false
                });
            let _ = within_ceiling;
            est.classical_bits = est.classical_bits.min(cap_bits);
            est.quantum_bits = est.quantum_bits.map(|q| q.min(0.5 * cap_bits));
        }
    }

    // AUD-CA-2: Monotonic CRHF output-width cap (n/2 classical, n/3 quantum).
    let is_crhf = desc
        .and_then(|d| d.meta)
        .or_else(|| lookup_assumption_meta(&assump_base_raw))
        .is_some_and(|m| m.id == "crhf");
    if is_crhf {
        let mut out_candidates: Vec<f64> = Vec::new();
        if let Some(ob) = desc.and_then(|d| d.hash_out_bits) {
            out_candidates.push(ob);
        }
        if let Some(ob) = profile.scheme_hash_out_bits {
            out_candidates.push(ob);
        }
        if let Some(ob) = out_candidates.into_iter().reduce(f64::min) {
            let ob_bits = ob.max(0.0);
            est.classical_bits = est.classical_bits.min(ob_bits * 0.5);
            est.quantum_bits = est.quantum_bits.map(|q| q.min(ob_bits / 3.0));
        }
    }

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

    // Targeted forking root exponent (`AUD-PRV-03`).
    let is_forked = forked_assumps
        .iter()
        .any(|f| assump_matches_forked(f, name));
    let alpha = if is_forked && exp_den == 1 {
        0.5
    } else {
        root_exponent
    };

    let direct_c = est.classical_bits;
    let direct_q = est.quantum_bits;
    let provable_c = if !coeff_has_missing_vars {
        (alpha * direct_c - metric_loss_bits).max(0.0)
    } else {
        0.0
    };
    let provable_q = if !coeff_has_missing_vars {
        direct_q.map(|dq| (alpha * dq - metric_loss_bits).max(0.0))
    } else {
        Some(0.0)
    };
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
    let comp_hard = est.status.is_hard_issue();
    let family_id = desc
        .map(|d| d.family_id.clone())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| normalize_ident_key(&assump_base_raw));

    EvaluatedDisjunct {
        name: name.to_string(),
        est,
        family_id,
        direct_c,
        direct_q,
        provable_c,
        provable_q,
        active_provable,
        active_direct,
        comp_hard,
        issues: local_issues,
    }
}

/// Compute concrete bit-security & tightness dossier for a theorem's proved bound.
pub fn estimate_theorem(
    target_name: &str,
    bound: &BoundExpr,
    profile: &RefineProfile,
    cfg: &ProverConfig,
    has_forking_root_loss: bool,
) -> ComplexityEstimate {
    estimate_theorem_with_issues(target_name, bound, profile, cfg, has_forking_root_loss).0
}

/// Same as [`estimate_theorem`], also returning estimator configuration diagnostics.
pub fn estimate_theorem_with_issues(
    target_name: &str,
    bound: &BoundExpr,
    profile: &RefineProfile,
    cfg: &ProverConfig,
    has_forking_root_loss: bool,
) -> (ComplexityEstimate, Vec<EstimatorIssue>) {
    let forked_assumps: BTreeSet<String> = if has_forking_root_loss {
        bound.adv_terms.keys().map(|k| k.name.clone()).collect()
    } else {
        BTreeSet::new()
    };
    estimate_theorem_with_issues_forked(target_name, bound, profile, cfg, &forked_assumps)
}

/// Same as [`estimate_theorem_with_issues`], applying the forking root exponent (`alpha = 0.5`)
/// only to assumptions present in `forked_assumps` (`AUD-PRV-03`).
pub fn estimate_theorem_with_issues_forked(
    target_name: &str,
    bound: &BoundExpr,
    profile: &RefineProfile,
    cfg: &ProverConfig,
    forked_assumps: &BTreeSet<String>,
) -> (ComplexityEstimate, Vec<EstimatorIssue>) {
    let mut regime = bound.classify_regime();
    let metric = profile.metric.unwrap_or(cfg.metric);
    // DS:EXT-GW5-141: Source `refine target:` may tighten an explicit CLI `--target-bits`,
    // never weaken it.
    let target_bits = if cfg.target_bits_explicit {
        profile
            .target_bits
            .map_or(cfg.target_bits, |src_t| src_t.max(cfg.target_bits))
    } else {
        profile.target_bits.unwrap_or(cfg.target_bits)
    };
    let is_quantum = profile.quantum_target || cfg.quantum;
    let delta_defined = profile.delta.is_some();
    let q_defined = profile.q.is_some();
    let q_h_defined = profile.q_h.is_some();
    let delta = profile.delta.unwrap_or(1.0);
    let q_param = profile.q.unwrap_or(1.0);
    let q_h = profile.q_h.unwrap_or(1.0);
    // AUD-EST-6: never silently fall back to `target_bits` for `lambda`.
    let lambda_opt = profile.lambda;
    let lambda_for_catalog = lambda_opt.unwrap_or(128.0);

    let mut components = Vec::new();
    let mut suggestions = Vec::new();
    let mut overall_conditional: Vec<String> = Vec::new();
    let mut issues: Vec<EstimatorIssue> = Vec::new();

    for (k, msg) in &profile.invalid_profile_params {
        push_issue(
            &mut issues,
            "E_REFINE_PARAM_MISMATCH",
            format!("invalid profile parameter '{k}': {msg}"),
            format!("Fix or remove '{k}' in `refine ... profile:`."),
        );
    }
    for (k, msg) in &profile.invalid_params {
        push_issue(
            &mut issues,
            "E_REFINE_PARAM_MISMATCH",
            format!("invalid parameter '{k}': {msg}"),
            format!("Fix or remove '{k}' in `refine ... params:`."),
        );
    }

    // Missing `bound:` is Unknown/unestablished, never `0` -> `∞ (IT)`.
    if profile.bound_missing {
        let label = "missing bound: no `bound:` declared".to_string();
        overall_conditional.push(label);
        return (
            ComplexityEstimate {
                target_name: target_name.to_string(),
                regime: SecurityRegime::StatisticalIT,
                metric,
                target_bits,
                quantum_mode: is_quantum,
                meets_target: false,
                overall_provable_bits: 0.0,
                tightness_gap_bits: 0.0,
                bottleneck: "Unknown (missing bound)".to_string(),
                components,
                param_fix_suggestions: suggestions,
                conditional_on: overall_conditional,
            },
            issues,
        );
    }

    // DEEP-LAT-05: Negative bound terms fail closed as Burnt.
    let has_negative_bound = bound.has_negative_term();
    if has_negative_bound {
        push_issue_with_verdict(
            &mut issues,
            "E_REFINE_PARAM_MISMATCH",
            OvenVerdict::Burnt,
            format!(
                "bound '{}' contains a negative term (invalid advantage bound)",
                bound.format_canonical()
            ),
            "Advantage bounds must be strictly non-negative sums of non-negative terms."
                .to_string(),
        );
    }

    // Information-theoretic fast path (only when no negative/invalid terms).
    if regime == SecurityRegime::PerfectIT && !has_negative_bound {
        let meets = issues.is_empty();
        return (
            ComplexityEstimate {
                target_name: target_name.to_string(),
                regime,
                metric,
                target_bits,
                quantum_mode: is_quantum,
                meets_target: meets,
                overall_provable_bits: if meets { f64::INFINITY } else { 0.0 },
                tightness_gap_bits: 0.0,
                bottleneck: if meets {
                    "None (Information-Theoretic Perfect)".to_string()
                } else {
                    "InvalidProfileParams".to_string()
                },
                components,
                param_fix_suggestions: suggestions,
                conditional_on: overall_conditional,
            },
            issues,
        );
    }

    let mut active_terms: Vec<f64> = Vec::new();
    let mut worst_provable = f64::INFINITY;
    let mut worst_direct = f64::INFINITY;
    let mut bottleneck = String::new();
    let mut worst_gap = 0.0;
    // H1 / RT-W14-28: Build ONE canonical normalized map for `profile:` statistical/query keys,
    // keeping algebraic `params:` isolated so `params: Q_H = 1` or `params: q = 3329` can never
    // shadow `profile:` keys via case-ordering. Backwards-compat: direct `RefineProfile.explicit_params`
    // entries (excluding `q`) remain visible when not overridden by `explicit_profile_params`.
    let mut stat_profile_params: BTreeMap<String, String> = profile
        .explicit_params
        .iter()
        .filter(|(k, _)| normalize_ident_key(k) != "q")
        .map(|(k, v)| (normalize_ident_key(k), v.clone()))
        .collect();
    for (k, v) in &profile.explicit_profile_params {
        stat_profile_params.insert(normalize_ident_key(k), v.clone());
    }

    if let Some(d) = profile.delta
        && (!d.is_finite() || d < 1.0 - 1e-12)
        && !profile
            .invalid_profile_params
            .iter()
            .any(|(k, _)| normalize_ident_key(k) == "delta")
    {
        push_issue(
            &mut issues,
            "E_REFINE_PARAM_MISMATCH",
            format!(
                "invalid profile parameter 'delta = {d}': symbolic hybrid/query multipliers must be finite and >= 1"
            ),
            "Set `delta` in `refine ... profile:` to a finite value >= 1.".to_string(),
        );
    }

    // FAM-27 (DS:EXT-GW5-47): Bound algebra assumes all symbolic hybrid/query multipliers
    // referenced in the theorem's bound satisfy `>= 1`.
    for coeff in bound.adv_terms.values() {
        for mono in coeff.terms.keys() {
            for var in mono.keys() {
                if let Some(raw_val) = lookup_sub_unit_profile_multiplier(var, profile, &stat_profile_params)
                    && !profile
                        .invalid_profile_params
                        .iter()
                        .any(|(k, _)| normalize_ident_key(k) == normalize_ident_key(var))
                {
                    push_issue(
                        &mut issues,
                        "E_REFINE_PARAM_MISMATCH",
                        format!(
                            "invalid profile parameter '{var} = {raw_val}': symbolic hybrid/query multipliers must be finite and >= 1"
                        ),
                        format!("Set `{var}` in `refine ... profile:` to a finite value >= 1."),
                    );
                }
            }
        }
    }

    // 1. Evaluate every computational assumption term (incl. disjunction combiners `A | B`).
    for (adv_key, coeff) in &bound.adv_terms {
        let name = &adv_key.name;

        // Evaluate multiplicative tightness factor L(delta, q, q_H, lambda, custom profile params)
        // once per term so missing coeff symbols are reported once.
        let (mult_factor, missing_vars) = eval_sym_coeff(
            coeff,
            delta,
            delta_defined,
            q_param,
            q_defined,
            q_h,
            q_h_defined,
            lambda_opt,
            &stat_profile_params,
        );
        for var in &missing_vars {
            push_issue(
                &mut issues,
                "E_NAME_UNDEFINED",
                format!(
                    "bound coefficient for Adv({name}) references undefined symbol '{var}' (not defined in profile or params)"
                ),
                format!("Define `{var}` in `refine ... profile:` / `params:` or remove it from the bound."),
            );
        }
        let mult_loss_bits = if missing_vars.is_empty() {
            mult_factor.max(1.0).log2()
        } else {
            0.0
        };
        let coeff_has_missing_vars = !missing_vars.is_empty();
        let root_exp = adv_key.root_exponent();
        let disjuncts = split_top_level_disjunction(name);

        let (
            est_label,
            est_status,
            key_cap_derived,
            family_id,
            direct_c,
            direct_q,
            provable_c,
            provable_q,
            active_provable,
            active_direct,
            comp_hard,
            comp_cond,
        ) = if disjuncts.len() <= 1 {
            let single = eval_single_assumption_term(
                name,
                profile,
                lambda_for_catalog,
                metric,
                mult_loss_bits,
                coeff_has_missing_vars,
                adv_key.exp_den,
                root_exp,
                forked_assumps,
                is_quantum,
            );
            issues.extend(single.issues);
            (
                single.est.label,
                single.est.status,
                single.est.key_cap_derived,
                single.family_id,
                single.direct_c,
                single.direct_q,
                single.provable_c,
                single.provable_q,
                single.active_provable,
                single.active_direct,
                single.comp_hard,
                single.est.conditional_on,
            )
        } else {
            let evaluated: Vec<EvaluatedDisjunct> = disjuncts
                .iter()
                .map(|d| {
                    eval_single_assumption_term(
                        d,
                        profile,
                        lambda_for_catalog,
                        metric,
                        mult_loss_bits,
                        coeff_has_missing_vars,
                        adv_key.exp_den,
                        root_exp,
                        forked_assumps,
                        is_quantum,
                    )
                })
                .collect();
            let all_hard = evaluated.iter().all(|d| d.comp_hard);
            let mut has_non_broken_hard = false;
            for d in &evaluated {
                let is_broken = d.est.status.is_broken();
                if d.comp_hard && !is_broken {
                    has_non_broken_hard = true;
                }
                if all_hard || !is_broken {
                    issues.extend(d.issues.iter().cloned());
                }
            }
            let combined_hard = all_hard || has_non_broken_hard;
            let provable_c = evaluated
                .iter()
                .map(|d| d.provable_c)
                .fold(0.0_f64, f64::max);
            let direct_c = evaluated
                .iter()
                .map(|d| d.direct_c)
                .fold(0.0_f64, f64::max);
            let provable_q = if evaluated.iter().any(|d| d.provable_q.is_some()) {
                Some(
                    evaluated
                        .iter()
                        .map(|d| d.provable_q.unwrap_or(0.0))
                        .fold(0.0_f64, f64::max),
                )
            } else {
                None
            };
            let direct_q = if evaluated.iter().any(|d| d.direct_q.is_some()) {
                Some(
                    evaluated
                        .iter()
                        .map(|d| d.direct_q.unwrap_or(0.0))
                        .fold(0.0_f64, f64::max),
                )
            } else {
                None
            };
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
            if let Some(winner) = evaluated.iter().max_by(|a, b| {
                a.active_provable
                    .total_cmp(&b.active_provable)
                    .then_with(|| a.provable_c.total_cmp(&b.provable_c))
            }) {
                let (label, status, key_cap_derived) = if !combined_hard {
                    (
                        format!("HybridOr({} via {})", winner.est.label, winner.name),
                        EstimateStatus::Ok,
                        winner.est.key_cap_derived,
                    )
                } else {
                    let picked = evaluated
                        .iter()
                        .find(|d| d.comp_hard && !d.est.status.is_broken())
                        .or_else(|| evaluated.iter().find(|d| d.comp_hard))
                        .unwrap_or(winner);
                    (
                        picked.est.label.clone(),
                        picked.est.status.clone(),
                        picked.est.key_cap_derived,
                    )
                };
                let cond = if combined_hard {
                    let mut merged = Vec::new();
                    for d in &evaluated {
                        for c in &d.est.conditional_on {
                            if !merged.iter().any(|x| x == c) {
                                merged.push(c.clone());
                            }
                        }
                    }
                    merged
                } else {
                    winner.est.conditional_on.clone()
                };
                (
                    label,
                    status,
                    key_cap_derived,
                    winner.family_id.clone(),
                    direct_c,
                    direct_q,
                    provable_c,
                    provable_q,
                    active_provable,
                    active_direct,
                    combined_hard,
                    cond,
                )
            } else {
                // `disjuncts.len() >= 2` ensures `evaluated` is non-empty; fail closed otherwise.
                (
                    "Unresolved(empty-disjunction)".to_string(),
                    EstimateStatus::inapplicable("empty-disjunction"),
                    false,
                    String::new(),
                    0.0,
                    None,
                    0.0,
                    None,
                    0.0,
                    0.0,
                    true,
                    vec!["disjunction evaluation produced no results".to_string()],
                )
            }
        };

        for c in &comp_cond {
            if !overall_conditional.iter().any(|x| x == c) {
                overall_conditional.push(c.clone());
            }
        }

        let eff_loss_c = (direct_c - provable_c).max(0.0);

        active_terms.push(active_provable);
        let meets_target = active_provable > 0.0
            && active_provable + 1e-9 >= target_bits
            && !comp_hard
            && missing_vars.is_empty();
        if active_provable < worst_provable {
            worst_provable = active_provable;
            worst_direct = active_direct;
            worst_gap = (active_direct - active_provable).max(0.0);
            bottleneck = name.clone();
        }

        components.push(AssumptionBitSecurity {
            assumption: name.clone(),
            estimator: est_label,
            status: est_status,
            key_cap_derived,
            family_id,
            direct_classical_bits: floor1(direct_c),
            tightness_loss_bits: round1(eff_loss_c),
            provable_classical_bits: floor1(provable_c),
            direct_quantum_bits: direct_q.map(floor1),
            provable_quantum_bits: provable_q.map(floor1),
            meets_target,
            conditional_on: comp_cond,
        });
    }

    // 2. Evaluate exact constant statistical loss (e.g. `1/4` -> 2 bits, `1/2^100` -> 100 bits).
    if bound.exact_constant.is_pos() {
        let bits = bound.exact_constant.neg_log2_abs().max(0.0);
        active_terms.push(bits);
        let meets = bits > 0.0 && bits + 1e-9 >= target_bits;
        if bits < worst_provable {
            worst_provable = bits;
            worst_direct = bits;
            worst_gap = 0.0;
            bottleneck = "StatisticalConstant".to_string();
        }
        components.push(AssumptionBitSecurity {
            assumption: "StatisticalConstant".to_string(),
            estimator: "ExactProbability".to_string(),
            status: EstimateStatus::Ok,
            key_cap_derived: false,
            family_id: "statistical".to_string(),
            direct_classical_bits: floor1(bits),
            tightness_loss_bits: 0.0,
            provable_classical_bits: floor1(bits),
            direct_quantum_bits: Some(floor1(bits)),
            provable_quantum_bits: Some(floor1(bits)),
            meets_target: meets,
            conditional_on: Vec::new(),
        });
    }

    // 3. Evaluate statistical terms (e.g. `(delta + q_H)^2 / 2^lambda`) in log2 space.
    for (st, coeff_exact) in &bound.exact_stat_terms {
        let coeff_log2 = if coeff_exact.is_pos() {
            -coeff_exact.neg_log2_abs()
        } else {
            0.0
        };
        match st {
            crate::bound_algebra::StatTerm::Pow2Ratio { numer, pow2_sym } => {
                // AUD-EST-04 / AUD-EST-6: never substitute `ro_output_bits` or `target_bits` for `lambda`.
                let mut exp_missing = false;
                let base_lam = if pow2_sym == "lambda" {
                    if let Some(l) = lambda_opt {
                        l
                    } else {
                        exp_missing = true;
                        push_issue(
                            &mut issues,
                            "E_NAME_UNDEFINED",
                            format!(
                                "statistical term '{}' references undefined symbol 'lambda'",
                                st.format_atom()
                            ),
                            "Declare `secparam lambda = ...` or set `lambda` in `refine ... profile:`.".to_string(),
                        );
                        0.0
                    }
                } else if let Some(v) = eval_numeric_str(pow2_sym) {
                    v
                } else if let Some(v) = stat_profile_params
                    .get(&normalize_ident_key(pow2_sym))
                    .and_then(|s| eval_numeric_str(s))
                {
                    v
                } else {
                    exp_missing = true;
                    push_issue(
                        &mut issues,
                        "E_NAME_UNDEFINED",
                        format!(
                            "statistical term '{}' references undefined exponent symbol '{pow2_sym}'",
                            st.format_atom()
                        ),
                        format!("Define `{pow2_sym}` in `refine ... profile:` / `params:`."),
                    );
                    0.0
                };
                let mut numer_missing = false;
                let numer_parsed = eval_numer_expr_log2(
                    numer,
                    delta,
                    delta_defined,
                    q_param,
                    q_defined,
                    q_h,
                    q_h_defined,
                    lambda_opt,
                    &stat_profile_params,
                    &mut |sym: &str| {
                        numer_missing = true;
                        push_issue(
                            &mut issues,
                            "E_NAME_UNDEFINED",
                            format!(
                                "statistical term '{}' references undefined symbol '{sym}'",
                                st.format_atom()
                            ),
                            format!("Define `{sym}` in `refine ... profile:` / `params:`."),
                        );
                    },
                );
                let (bits, q_bits, estimator_label, bottleneck_prefix, is_unknown) =
                    match numer_parsed {
                        Ok((numer_log2, shape)) => {
                            if exp_missing || numer_missing {
                                (0.0, 0.0, "UnknownTerm(unmodeled)", "UnknownStat/", true)
                            } else {
                                let bits_c = (base_lam - coeff_log2 - numer_log2).max(0.0);
                                match shape {
                                    NumerShape::Poly { degree: 0 } => {
                                        (bits_c, bits_c, "ExactProbability", "Stat/", false)
                                    }
                                    NumerShape::Poly { degree: 1 } => {
                                        let qb = (base_lam - coeff_log2 - 2.0 * numer_log2)
                                            .max(0.0)
                                            .min((bits_c * 0.5).max(0.0));
                                        (bits_c, qb, "GroverBound", "LinearStat/", false)
                                    }
                                    NumerShape::Poly { degree: 2 } => {
                                        let qb = (base_lam - coeff_log2 - 1.5 * numer_log2)
                                            .max(0.0)
                                            .min((bits_c * 2.0 / 3.0).max(0.0));
                                        (bits_c, qb, "BirthdayBound", "Birthday/", false)
                                    }
                                    NumerShape::Poly { degree: _ } => {
                                        let qb = bits_c
                                            .min((base_lam - coeff_log2 - 1.5 * numer_log2).max(0.0))
                                            .min((bits_c * 2.0 / 3.0).max(0.0))
                                            .min((base_lam * 0.5).max(0.0))
                                            .max(0.0);
                                        (bits_c, qb, "QromBound", "Qrom/", false)
                                    }
                                }
                            }
                        }
                        Err(ref reason) => {
                            push_issue(
                                &mut issues,
                                "E_REFINE_PARAM_MISMATCH",
                                format!(
                                    "statistical term '{}' has an unsupported numerator '{numer}': {reason}",
                                    st.format_atom()
                                ),
                                "Use a polynomial expression over profile parameters (e.g. `q_H / 2^lambda` or `q_H^2 / 2^lambda`).".to_string(),
                            );
                            (0.0, 0.0, "UnknownTerm(unmodeled)", "UnknownStat/", true)
                        }
                    };
                let active_bits = if is_quantum { q_bits } else { bits };
                active_terms.push(active_bits);
                let meets = active_bits > 0.0 && active_bits + 1e-9 >= target_bits && !is_unknown;
                if active_bits < worst_provable {
                    worst_provable = active_bits;
                    worst_direct = active_bits;
                    worst_gap = 0.0;
                    bottleneck = format!("{bottleneck_prefix}{}", st.format_atom());
                }
                let cond = if is_unknown && numer_parsed.is_err() {
                    vec![format!(
                        "unknown statistical term `{}` (0 bits proven)",
                        st.format_atom()
                    )]
                } else {
                    Vec::new()
                };
                for c in &cond {
                    if !overall_conditional.iter().any(|x| x == c) {
                        overall_conditional.push(c.clone());
                    }
                }
                components.push(AssumptionBitSecurity {
                    assumption: st.format_atom(),
                    estimator: estimator_label.to_string(),
                    status: if is_unknown {
                        EstimateStatus::UnknownTerm
                    } else {
                        EstimateStatus::Ok
                    },
                    key_cap_derived: false,
                    family_id: "statistical".to_string(),
                    direct_classical_bits: floor1(bits),
                    tightness_loss_bits: 0.0,
                    provable_classical_bits: floor1(bits),
                    direct_quantum_bits: Some(floor1(q_bits)),
                    provable_quantum_bits: Some(floor1(q_bits)),
                    meets_target: meets,
                    conditional_on: cond,
                });
            }
            crate::bound_algebra::StatTerm::Negl(_) => {
                // Asymptotic `negl(lambda)` cannot satisfy a concrete target without refinement.
                let bits = 0.0;
                active_terms.push(bits);
                if bits < worst_provable {
                    worst_provable = bits;
                    worst_direct = bits;
                    worst_gap = 0.0;
                    bottleneck = st.format_atom();
                }
                let cond = vec![format!(
                    "asymptotic `{}` bound (0 bits proven without a refined concrete bound)",
                    st.format_atom()
                )];
                for c in &cond {
                    if !overall_conditional.iter().any(|x| x == c) {
                        overall_conditional.push(c.clone());
                    }
                }
                components.push(AssumptionBitSecurity {
                    assumption: st.format_atom(),
                    estimator: "AsymptoticNegligible".to_string(),
                    status: EstimateStatus::AsymptoticNegligible,
                    key_cap_derived: false,
                    family_id: "statistical".to_string(),
                    direct_classical_bits: 0.0,
                    tightness_loss_bits: 0.0,
                    provable_classical_bits: 0.0,
                    direct_quantum_bits: Some(0.0),
                    provable_quantum_bits: Some(0.0),
                    meets_target: false,
                    conditional_on: cond,
                });
            }
            crate::bound_algebra::StatTerm::Raw(r) => {
                if let Some(val) = eval_numeric_str(r) {
                    if val > 0.0 && val < 1.0 {
                        let bits = (-(val * coeff_exact.to_f64()).log2()).max(0.0);
                        // R5-EST-04: quantum mode applies Grover factor to raw statistical terms.
                        let active_bits = if is_quantum { bits * 0.5 } else { bits };
                        active_terms.push(active_bits);
                        if active_bits < worst_provable {
                            worst_provable = active_bits;
                            worst_direct = active_bits;
                            worst_gap = 0.0;
                            bottleneck = r.clone();
                        }
                        components.push(AssumptionBitSecurity {
                            assumption: r.clone(),
                            estimator: "ExactProbability".to_string(),
                            status: EstimateStatus::Ok,
                            key_cap_derived: false,
                            family_id: "statistical".to_string(),
                            direct_classical_bits: floor1(bits),
                            tightness_loss_bits: 0.0,
                            provable_classical_bits: floor1(bits),
                            direct_quantum_bits: Some(floor1(bits * 0.5)),
                            provable_quantum_bits: Some(floor1(bits * 0.5)),
                            meets_target: active_bits > 0.0 && active_bits + 1e-9 >= target_bits,
                            conditional_on: Vec::new(),
                        });
                    } else {
                        active_terms.push(0.0);
                        let cond = vec![format!(
                            "unknown statistical term `{r}` (0 bits proven)"
                        )];
                        for c in &cond {
                            if !overall_conditional.iter().any(|x| x == c) {
                                overall_conditional.push(c.clone());
                            }
                        }
                        if 0.0 < worst_provable {
                            worst_provable = 0.0;
                            worst_direct = 0.0;
                            worst_gap = 0.0;
                            bottleneck = r.clone();
                        }
                        components.push(AssumptionBitSecurity {
                            assumption: r.clone(),
                            estimator: "UnknownTerm(unmodeled)".to_string(),
                            status: EstimateStatus::UnknownTerm,
                            key_cap_derived: false,
                            family_id: "statistical".to_string(),
                            direct_classical_bits: 0.0,
                            tightness_loss_bits: 0.0,
                            provable_classical_bits: 0.0,
                            direct_quantum_bits: Some(0.0),
                            provable_quantum_bits: Some(0.0),
                            meets_target: false,
                            conditional_on: cond,
                        });
                    }
                } else {
                    if r.starts_with("invalid_") {
                        push_issue(
                            &mut issues,
                            "E_REFINE_PARAM_MISMATCH",
                            format!("invalid bound term '{r}' could not be evaluated"),
                            "Fix cyclic or malformed constant/arithmetic expressions in `bound:`.".to_string(),
                        );
                    }
                    active_terms.push(0.0);
                    let cond = vec![format!("unknown statistical term `{r}` (0 bits proven)")];
                    for c in &cond {
                        if !overall_conditional.iter().any(|x| x == c) {
                            overall_conditional.push(c.clone());
                        }
                    }
                    if 0.0 < worst_provable {
                        worst_provable = 0.0;
                        worst_direct = 0.0;
                        worst_gap = 0.0;
                        bottleneck = r.clone();
                    }
                    components.push(AssumptionBitSecurity {
                        assumption: r.clone(),
                        estimator: "UnknownTerm(unmodeled)".to_string(),
                        status: EstimateStatus::UnknownTerm,
                        key_cap_derived: false,
                        family_id: "statistical".to_string(),
                        direct_classical_bits: 0.0,
                        tightness_loss_bits: 0.0,
                        provable_classical_bits: 0.0,
                        direct_quantum_bits: Some(0.0),
                        provable_quantum_bits: Some(0.0),
                        meets_target: false,
                        conditional_on: cond,
                    });
                }
            }
        }
    }

    // 4. Compute union-bound total across advantage terms first, then apply
    //    FAM-26 (Opus:RT-7-1, DS:EXT-GW5-107) concrete MAC tag-size cap strictly
    //    as an upper-bound ceiling so we never double-count `q_V / 2^tag_bits`.
    let mut total_provable = if has_negative_bound {
        0.0
    } else {
        union_bound_bits(&active_terms)
    };
    if let Some(tag_bits) = profile.scheme_mac_tag_bits {
        let tag_bits_pos = tag_bits.max(0.0);
        let q_v_log2 = stat_profile_params
            .get("qv")
            .and_then(|s| eval_log2_numeric_str(s))
            .filter(|v| v.is_finite())
            .map(|v| v.max(0.0))
            .unwrap_or(0.0);
        let cap_c = (tag_bits_pos - q_v_log2).max(0.0);
        let cap_q = (tag_bits_pos * 0.5 - q_v_log2).max(0.0);
        let active_cap = if is_quantum { cap_q } else { cap_c };
        if active_cap + 1e-9 < total_provable || regime == SecurityRegime::PerfectIT {
            if regime == SecurityRegime::PerfectIT {
                regime = SecurityRegime::StatisticalIT;
            }
            total_provable = active_cap;
            worst_direct = if is_quantum {
                tag_bits_pos * 0.5
            } else {
                tag_bits_pos
            };
            worst_gap = (worst_direct - active_cap).max(0.0);
            bottleneck = format!("MacTagCap({tag_bits_pos:.0}-bit)");
            components.push(AssumptionBitSecurity {
                assumption: format!("MacTagCap({tag_bits_pos:.0}-bit, q_V=2^{q_v_log2:.1})"),
                estimator: format!("TagGuessingBound({tag_bits_pos:.0}-bit)"),
                status: EstimateStatus::Ok,
                key_cap_derived: false,
                family_id: "mac_tag_cap".to_string(),
                direct_classical_bits: floor1(tag_bits_pos),
                tightness_loss_bits: round1(q_v_log2),
                provable_classical_bits: floor1(cap_c),
                direct_quantum_bits: Some(floor1(tag_bits_pos * 0.5)),
                provable_quantum_bits: Some(floor1(cap_q)),
                meets_target: active_cap > 0.0 && active_cap + 1e-9 >= target_bits,
                conditional_on: Vec::new(),
            });
        }
    }
    if !total_provable.is_finite() {
        total_provable = 0.0;
        worst_direct = 0.0;
        bottleneck = "Unconstrained (unknown bound)".to_string();
        let label = "unconstrained bound (0 bits proven)".to_string();
        if !overall_conditional.iter().any(|x| x == &label) {
            overall_conditional.push(label);
        }
    }

    let has_hard_issue = !issues.is_empty()
        || components.iter().any(|c| c.status.is_hard_issue());
    let meets_target = regime == SecurityRegime::PerfectIT
        || (total_provable > 0.0 && total_provable + 1e-9 >= target_bits && !has_hard_issue);

    // 4. Generate concrete actionable parameter fix suggestions when below target.
    if total_provable + 1e-9 < target_bits {
        suggestions.extend(build_suggestions(
            &bottleneck,
            worst_direct,
            total_provable,
            worst_gap,
            target_bits,
            is_quantum,
            profile,
        ));
    }

    (
        ComplexityEstimate {
            target_name: target_name.to_string(),
            regime,
            metric,
            target_bits,
            quantum_mode: is_quantum,
            meets_target,
            overall_provable_bits: floor1(total_provable),
            tightness_gap_bits: round1(worst_gap),
            bottleneck,
            components,
            param_fix_suggestions: suggestions,
            conditional_on: overall_conditional,
        },
        issues,
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum NumerShape {
    Poly { degree: usize },
}

#[derive(Debug, Clone)]
struct NumerVal {
    log2_val: f64,
    var_degrees: BTreeMap<String, i32>,
    is_zero: bool,
    is_neg: bool,
    is_monomial: bool,
}

impl NumerVal {
    fn zero() -> Self {
        Self {
            log2_val: f64::NEG_INFINITY,
            var_degrees: BTreeMap::new(),
            is_zero: true,
            is_neg: false,
            is_monomial: false,
        }
    }

    fn from_num(v: f64) -> Option<Self> {
        if !v.is_finite() {
            None
        } else if v == 0.0 {
            Some(Self::zero())
        } else {
            Some(Self {
                log2_val: v.abs().log2(),
                var_degrees: BTreeMap::new(),
                is_zero: false,
                is_neg: v < 0.0,
                is_monomial: true,
            })
        }
    }

    fn from_var_log2(log2_v: f64, var_key: String) -> Option<Self> {
        if !log2_v.is_finite() {
            return None;
        }
        let mut var_degrees = BTreeMap::new();
        var_degrees.insert(var_key, 1);
        Some(Self {
            log2_val: log2_v,
            var_degrees,
            is_zero: false,
            is_neg: false,
            is_monomial: true,
        })
    }

    fn query_degree(&self) -> usize {
        self.var_degrees
            .values()
            .copied()
            .max()
            .unwrap_or(0)
            .max(0) as usize
    }
}

fn merge_var_degrees_max(
    a: &BTreeMap<String, i32>,
    b: &BTreeMap<String, i32>,
) -> BTreeMap<String, i32> {
    let mut out = a.clone();
    for (k, &v) in b {
        let entry = out.entry(k.clone()).or_insert(0);
        if v > *entry {
            *entry = v;
        }
    }
    out.retain(|_, v| *v > 0);
    out
}

fn merge_var_degrees_add(
    a: &BTreeMap<String, i32>,
    b: &BTreeMap<String, i32>,
) -> BTreeMap<String, i32> {
    let mut out = a.clone();
    for (k, &v) in b {
        let entry = out.entry(k.clone()).or_insert(0);
        *entry = entry.saturating_add(v);
    }
    out.retain(|_, v| *v > 0);
    out
}

fn log2_sum(a: f64, b: f64) -> f64 {
    if !a.is_finite() {
        return b;
    }
    if !b.is_finite() {
        return a;
    }
    let (hi, lo) = if a >= b { (a, b) } else { (b, a) };
    hi + (-(hi - lo) * LN_2).exp().ln_1p() / LN_2
}

struct NumerParser<'a> {
    bytes: &'a [u8],
    pos: usize,
    delta: f64,
    delta_defined: bool,
    q_param: f64,
    q_defined: bool,
    q_h: f64,
    q_h_defined: bool,
    lambda_opt: Option<f64>,
    explicit_params: &'a BTreeMap<String, String>,
    on_missing: &'a mut dyn FnMut(&str),
    saw_missing: bool,
}

impl<'a> NumerParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn eat(&mut self, ch: u8) -> bool {
        if self.peek() == Some(ch) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn parse_add(&mut self) -> Result<NumerVal, String> {
        let mut acc = self.parse_mul()?;
        loop {
            let is_sub = if self.eat(b'+') {
                false
            } else if self.eat(b'-') {
                true
            } else {
                break;
            };
            let mut rhs = self.parse_mul()?;
            if is_sub && !rhs.is_zero {
                rhs.is_neg = !rhs.is_neg;
            }
            // Exact `(value, query_degree)` algebra: adding zero preserves the surviving
            // term verbatim, and exact cancellation produces `(0, degree = 0)`.
            acc = if acc.is_zero {
                rhs
            } else if rhs.is_zero {
                acc
            } else if acc.is_neg == rhs.is_neg {
                let log2_val = log2_sum(acc.log2_val, rhs.log2_val);
                if !log2_val.is_finite() {
                    return Err("numeric overflow".to_string());
                }
                NumerVal {
                    log2_val,
                    var_degrees: merge_var_degrees_max(&acc.var_degrees, &rhs.var_degrees),
                    is_zero: false,
                    is_neg: acc.is_neg,
                    is_monomial: false,
                }
            } else {
                let (hi, lo, neg) = if acc.log2_val >= rhs.log2_val {
                    (acc.log2_val, rhs.log2_val, acc.is_neg)
                } else {
                    (rhs.log2_val, acc.log2_val, rhs.is_neg)
                };
                let diff = (-(hi - lo) * LN_2).exp();
                let rem = (1.0 - diff).max(0.0);
                if rem == 0.0 {
                    NumerVal::zero()
                } else {
                    let log2_val = hi + rem.log2();
                    if !log2_val.is_finite() {
                        return Err("numeric overflow".to_string());
                    }
                    NumerVal {
                        log2_val,
                        var_degrees: merge_var_degrees_max(&acc.var_degrees, &rhs.var_degrees),
                        is_zero: false,
                        is_neg: neg,
                        is_monomial: false,
                    }
                }
            };
        }
        Ok(acc)
    }

    fn parse_mul(&mut self) -> Result<NumerVal, String> {
        let mut acc = self.parse_pow()?;
        loop {
            if self.eat(b'*') {
                let rhs = self.parse_pow()?;
                if acc.is_zero || rhs.is_zero {
                    // A zero factor annihilates query degree: `0 * q_H^2 -> (0, 0)`.
                    acc = NumerVal::zero();
                } else {
                    let log2_val = acc.log2_val + rhs.log2_val;
                    if !log2_val.is_finite() {
                        return Err("numeric overflow".to_string());
                    }
                    acc = NumerVal {
                        log2_val,
                        var_degrees: merge_var_degrees_add(&acc.var_degrees, &rhs.var_degrees),
                        is_zero: false,
                        is_neg: acc.is_neg ^ rhs.is_neg,
                        is_monomial: acc.is_monomial && rhs.is_monomial,
                    };
                }
            } else if self.eat(b'/') {
                let rhs = self.parse_pow()?;
                if rhs.is_zero {
                    return Err("division by zero".to_string());
                }
                if acc.is_zero {
                    acc = NumerVal::zero();
                } else {
                    let log2_val = acc.log2_val - rhs.log2_val;
                    if !log2_val.is_finite() {
                        return Err("numeric overflow".to_string());
                    }
                    // DS:EXT-GW5-15 / RT-W14-29: Subtract divisor exponents ONLY per matching
                    // variable key when `rhs` is a genuine positive monomial fully covered by
                    // `acc.var_degrees`; `delta^2` can never cancel `q_H^2`, and compound
                    // expressions like `q_H^2 * 0 + 1` or `q_H^2 - (q_H^2 - 1)` never cancel.
                    let (var_degrees, is_monomial) =
                        if rhs.var_degrees.is_empty() && rhs.is_monomial && !rhs.is_neg {
                            (acc.var_degrees.clone(), acc.is_monomial)
                        } else if rhs.is_monomial
                            && !rhs.is_neg
                            && rhs
                                .var_degrees
                                .iter()
                                .all(|(k, &rv)| acc.var_degrees.get(k).copied().unwrap_or(0) >= rv)
                        {
                            let mut next = acc.var_degrees.clone();
                            for (k, &rv) in &rhs.var_degrees {
                                let rem = next.get(k).copied().unwrap_or(0) - rv;
                                if rem <= 0 {
                                    next.remove(k);
                                } else {
                                    next.insert(k.clone(), rem);
                                }
                            }
                            (next, acc.is_monomial)
                        } else {
                            (acc.var_degrees.clone(), false)
                        };
                    acc = NumerVal {
                        log2_val,
                        var_degrees,
                        is_zero: false,
                        is_neg: acc.is_neg ^ rhs.is_neg,
                        is_monomial,
                    };
                }
            } else {
                break;
            }
        }
        Ok(acc)
    }

    fn parse_pow(&mut self) -> Result<NumerVal, String> {
        let base = self.parse_unary()?;
        if self.eat(b'^') {
            let exp_val = self.parse_pow()?;
            let exp_f = if exp_val.is_zero {
                0.0
            } else {
                let mag = 2.0_f64.powf(exp_val.log2_val);
                if !mag.is_finite() {
                    return Err("exponent overflow".to_string());
                }
                if exp_val.is_neg { -mag } else { mag }
            };
            if exp_f == 0.0 {
                return Ok(NumerVal {
                    log2_val: 0.0,
                    var_degrees: BTreeMap::new(),
                    is_zero: false,
                    is_neg: false,
                    is_monomial: true,
                });
            }
            if base.is_zero {
                if exp_f < 0.0 {
                    return Err("negative power of zero".to_string());
                }
                return Ok(NumerVal::zero());
            }
            let log2_val = base.log2_val * exp_f;
            if !log2_val.is_finite() {
                return Err("numeric overflow".to_string());
            }
            let (var_degrees, is_monomial) = if exp_f < 0.0 {
                (BTreeMap::new(), false)
            } else if (exp_f - exp_f.round()).abs() <= 1e-9 {
                let scale = exp_f.round().clamp(0.0, i32::MAX as f64) as i32;
                let mut next = BTreeMap::new();
                for (k, &v) in &base.var_degrees {
                    let nv = v.saturating_mul(scale);
                    if nv > 0 {
                        next.insert(k.clone(), nv);
                    }
                }
                (next, base.is_monomial)
            } else {
                let scale = exp_f.ceil().clamp(0.0, i32::MAX as f64) as i32;
                let mut next = BTreeMap::new();
                for (k, &v) in &base.var_degrees {
                    let nv = v.saturating_mul(scale);
                    if nv > 0 {
                        next.insert(k.clone(), nv);
                    }
                }
                (next, false)
            };
            Ok(NumerVal {
                log2_val,
                var_degrees,
                is_zero: false,
                is_neg: base.is_neg && (exp_f.round() as i64).abs() % 2 == 1,
                is_monomial,
            })
        } else {
            Ok(base)
        }
    }

    fn parse_unary(&mut self) -> Result<NumerVal, String> {
        if self.eat(b'+') {
            self.parse_unary()
        } else if self.eat(b'-') {
            let mut v = self.parse_unary()?;
            if !v.is_zero {
                v.is_neg = !v.is_neg;
            }
            Ok(v)
        } else {
            self.parse_atom()
        }
    }

    fn parse_atom(&mut self) -> Result<NumerVal, String> {
        self.skip_ws();
        if self.eat(b'(') {
            let v = self.parse_add()?;
            if !self.eat(b')') {
                return Err("unclosed '('".to_string());
            }
            return Ok(v);
        }
        let start = self.pos;
        if let Some(&b) = self.bytes.get(self.pos) {
            if b.is_ascii_digit() || b == b'.' {
                while self.pos < self.bytes.len() {
                    let c = self.bytes[self.pos];
                    if c.is_ascii_digit() || c == b'.' || c == b'_' {
                        self.pos += 1;
                    } else if (c == b'e' || c == b'E')
                        && self
                            .bytes
                            .get(self.pos + 1)
                            .is_some_and(|n| n.is_ascii_digit() || *n == b'+' || *n == b'-')
                    {
                        self.pos += 1;
                        if self.pos < self.bytes.len()
                            && matches!(self.bytes[self.pos], b'+' | b'-')
                        {
                            self.pos += 1;
                        }
                    } else {
                        break;
                    }
                }
                let raw = std::str::from_utf8(&self.bytes[start..self.pos])
                    .map_err(|_| "invalid utf8".to_string())?
                    .replace('_', "");
                let val = raw
                    .parse::<f64>()
                    .map_err(|_| format!("invalid numeric literal '{raw}'"))?;
                return NumerVal::from_num(val)
                    .ok_or_else(|| format!("non-finite numeric literal '{raw}'"));
            }
            if b.is_ascii_alphabetic() || b == b'_' {
                while self.pos < self.bytes.len() {
                    let c = self.bytes[self.pos];
                    if c.is_ascii_alphanumeric() || c == b'_' || c == b'.' {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                let ident = std::str::from_utf8(&self.bytes[start..self.pos])
                    .map_err(|_| "invalid utf8".to_string())?;
                if let Some(log2_v) = lookup_symbol_log2(
                    ident,
                    self.delta,
                    self.delta_defined,
                    self.q_param,
                    self.q_defined,
                    self.q_h,
                    self.q_h_defined,
                    self.lambda_opt,
                    self.explicit_params,
                    self.on_missing,
                ) {
                    return NumerVal::from_var_log2(log2_v, normalize_ident_key(ident))
                        .ok_or_else(|| format!("non-finite symbol value for '{ident}'"));
                }
                self.saw_missing = true;
                let mut var_degrees = BTreeMap::new();
                var_degrees.insert(normalize_ident_key(ident), 1);
                return Ok(NumerVal {
                    log2_val: 0.0,
                    var_degrees,
                    is_zero: false,
                    is_neg: false,
                    is_monomial: false,
                });
            }
        }
        Err(format!(
            "unexpected token at '{}'",
            std::str::from_utf8(&self.bytes[self.pos..]).unwrap_or("")
        ))
    }
}

#[allow(clippy::too_many_arguments)]
fn lookup_symbol_log2(
    sym: &str,
    delta: f64,
    delta_defined: bool,
    q_param: f64,
    q_defined: bool,
    q_h: f64,
    q_h_defined: bool,
    lambda_opt: Option<f64>,
    explicit_params: &BTreeMap<String, String>,
    on_missing: &mut dyn FnMut(&str),
) -> Option<f64> {
    let norm = normalize_ident_key(sym);
    // Prefer exact raw string in `explicit_params` (canonical normalized lookup)
    // so huge powers like `q_H = 2^2000` stay exact in log2 space without overflowing `f64`.
    if let Some(raw_val) = explicit_params.get(&norm).or_else(|| {
        explicit_params
            .iter()
            .find(|(k, _)| normalize_ident_key(k) == norm)
            .map(|(_, v)| v)
    }) {
        if let Some(log2_v) = eval_log2_numeric_str(raw_val) {
            return Some(log2_v);
        }
    }
    match norm.as_str() {
        "delta" => {
            if delta_defined && delta > 0.0 && delta.is_finite() {
                Some(delta.log2())
            } else {
                on_missing("delta");
                None
            }
        }
        "qh" => {
            if q_h_defined && q_h > 0.0 && q_h.is_finite() {
                Some(q_h.log2())
            } else {
                on_missing(sym);
                None
            }
        }
        "q" => {
            // AUD-EST-9: `q` is separate from `q_H`.
            if q_defined && q_param > 0.0 && q_param.is_finite() {
                Some(q_param.log2())
            } else {
                on_missing(sym);
                None
            }
        }
        "lambda" => {
            if let Some(l) = lambda_opt
                && l > 0.0
                && l.is_finite()
            {
                Some(l.log2())
            } else {
                on_missing("lambda");
                None
            }
        }
        _ => {
            on_missing(sym);
            None
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn lookup_symbol_value(
    sym: &str,
    delta: f64,
    delta_defined: bool,
    q_param: f64,
    q_defined: bool,
    q_h: f64,
    q_h_defined: bool,
    lambda_opt: Option<f64>,
    explicit_params: &BTreeMap<String, String>,
    on_missing: &mut dyn FnMut(&str),
) -> Option<f64> {
    if let Some(log2_v) = lookup_symbol_log2(
        sym,
        delta,
        delta_defined,
        q_param,
        q_defined,
        q_h,
        q_h_defined,
        lambda_opt,
        explicit_params,
        on_missing,
    ) {
        let v = 2.0_f64.powf(log2_v);
        if v.is_finite() {
            return Some(v);
        }
        return Some(f64::MAX);
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn eval_numer_expr_log2(
    numer: &str,
    delta: f64,
    delta_defined: bool,
    q_param: f64,
    q_defined: bool,
    q_h: f64,
    q_h_defined: bool,
    lambda_opt: Option<f64>,
    explicit_params: &BTreeMap<String, String>,
    on_missing: &mut dyn FnMut(&str),
) -> Result<(f64, NumerShape), String> {
    let trimmed = numer.trim();
    if trimmed.is_empty() {
        return Err("empty numerator".to_string());
    }
    let mut parser = NumerParser {
        bytes: trimmed.as_bytes(),
        pos: 0,
        delta,
        delta_defined,
        q_param,
        q_defined,
        q_h,
        q_h_defined,
        lambda_opt,
        explicit_params,
        on_missing,
        saw_missing: false,
    };
    let val = parser.parse_add()?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(format!(
            "unexpected trailing '{}'",
            &trimmed[parser.pos..]
        ));
    }
    if val.is_zero && !parser.saw_missing {
        return Ok((
            f64::NEG_INFINITY,
            NumerShape::Poly {
                degree: val.query_degree(),
            },
        ));
    }
    if !val.log2_val.is_finite() {
        return Err("numeric overflow".to_string());
    }
    Ok((
        val.log2_val,
        NumerShape::Poly {
            degree: val.query_degree(),
        },
    ))
}

#[allow(clippy::too_many_arguments)]
fn eval_sym_coeff(
    coeff: &crate::bound_algebra::SymCoeff,
    delta: f64,
    delta_defined: bool,
    q_param: f64,
    q_defined: bool,
    q_h: f64,
    q_h_defined: bool,
    lambda_opt: Option<f64>,
    explicit_params: &BTreeMap<String, String>,
) -> (f64, Vec<String>) {
    let mut sum = 0.0;
    let mut missing = Vec::new();
    for (mono, &c) in &coeff.terms {
        let mut prod = c;
        for (var, &pow) in mono {
            let mut miss = |sym: &str| {
                if !missing.iter().any(|m: &String| m == sym) {
                    missing.push(sym.to_string());
                }
            };
            if let Some(v) = lookup_symbol_value(
                var,
                delta,
                delta_defined,
                q_param,
                q_defined,
                q_h,
                q_h_defined,
                lambda_opt,
                explicit_params,
                &mut miss,
            ) {
                prod *= v.powi(pow as i32);
            } else {
                prod = 0.0;
            }
        }
        sum += prod;
    }
    (sum, missing)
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

/// Evaluate a numeric literal/expression directly in log2 space so huge moduli
/// (e.g. `2^100`, `2^40 + 3329`, `1099511631105`) never truncate or overflow (`DEEP-LAT-01`).
pub fn eval_log2_numeric_str(s: &str) -> Option<f64> {
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return None;
    }
    let mut no_op = |_sym: &str| {};
    let empty = BTreeMap::new();
    let mut parser = NumerParser {
        bytes: trimmed.as_bytes(),
        pos: 0,
        delta: 1.0,
        delta_defined: false,
        q_param: 1.0,
        q_defined: false,
        q_h: 1.0,
        q_h_defined: false,
        lambda_opt: None,
        explicit_params: &empty,
        on_missing: &mut no_op,
        saw_missing: false,
    };
    let val = parser.parse_add().ok()?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() || parser.saw_missing {
        return None;
    }
    if val.is_zero || val.is_neg || !val.log2_val.is_finite() {
        return None;
    }
    Some(val.log2_val)
}

fn parse_bit_width_str(s: &str) -> Option<f64> {
    let t = s.trim();
    if t.is_empty() {
        return None;
    }
    if t.find('^').is_some() {
        return eval_log2_numeric_str(t);
    }
    eval_numeric_str(t).or_else(|| eval_log2_numeric_str(t))
}

fn extract_zp_star_bits_from_text(text: &str) -> Option<f64> {
    let (_, args) = parse_assumption_parts(text);
    for a in args {
        if let Some((k, v)) = a.split_once('=') {
            let kn = key_norm(k.trim());
            if matches!(kn.as_str(), "p" | "pbits" | "bits" | "modulus") {
                if let Some(bits) = parse_bit_width_str(v.trim())
                    && bits >= 16.0
                {
                    return Some(bits);
                }
            }
        } else if let Some(bits) = parse_bit_width_str(a.trim())
            && bits >= 16.0
        {
            return Some(bits);
        }
    }
    None
}

pub fn eval_numeric_str(s: &str) -> Option<f64> {
    let trimmed = s.trim();
    if trimmed.is_empty() {
        return None;
    }
    if let Ok(v) = trimmed.parse::<f64>() {
        return v.is_finite().then_some(v);
    }
    let mut no_op = |_sym: &str| {};
    let empty = BTreeMap::new();
    let mut parser = NumerParser {
        bytes: trimmed.as_bytes(),
        pos: 0,
        delta: 1.0,
        delta_defined: false,
        q_param: 1.0,
        q_defined: false,
        q_h: 1.0,
        q_h_defined: false,
        lambda_opt: None,
        explicit_params: &empty,
        on_missing: &mut no_op,
        saw_missing: false,
    };
    let val = parser.parse_add().ok()?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() || parser.saw_missing {
        return None;
    }
    if val.is_zero {
        return Some(0.0);
    }
    let mag = 2.0_f64.powf(val.log2_val);
    if !mag.is_finite() {
        return None;
    }
    Some(if val.is_neg { -mag } else { mag })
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
    None
}

pub(crate) fn parse_rsa_modulus_bits(raw: &str) -> Option<f64> {
    let trimmed = raw.trim();
    let candidate = trimmed
        .split_once('=')
        .map(|(_, v)| v.trim())
        .unwrap_or(trimmed);
    let compact = normalize_ident_key(candidate);
    for prefix in ["rsa", "rsw", "tlp", "factor", "paillier", "gnfs", "rabin", "vdf"] {
        if let Some(rest) = compact.strip_prefix(prefix) {
            if !rest.is_empty() && rest.chars().all(|c| c.is_ascii_digit()) {
                if let Ok(v) = rest.parse::<f64>()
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
            if v >= 16.0 {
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

// ---------------------------------------------------------------------------
// Estimator overrides, family cross-checks, and resolved-ID estimation
// ---------------------------------------------------------------------------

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
    let name_key = normalize_ident_key(name);
    for (k, v) in estimators {
        if normalize_ident_key(k) == name_key {
            return Some(v.as_str());
        }
    }
    // AUD-EST-3: only fall back to base-name matching when the override key has no arguments,
    // so `DDH(P256)` never matches `DDH(P384)` and `DDH(P384)` never matches bare `DDH`.
    let name_base = normalize_ident_key(parse_assumption_parts(name).0.as_str());
    for (k, v) in estimators {
        let (k_base_raw, k_args) = parse_assumption_parts(k);
        if k_args.is_empty() && normalize_ident_key(&k_base_raw) == name_base {
            return Some(v.as_str());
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
            kv.insert(key_norm(k.trim()), v.trim().to_string());
        } else {
            pos.push(trimmed.to_string());
        }
    }
    (kv, pos)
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
    let head_norm = key_norm(head_raw);
    if matches!(
        head_norm.as_str(),
        "coresvp"
            | "bkz"
            | "lattice"
            | "lwe"
            | "mlwe"
            | "rlwe"
            | "sis"
            | "msis"
            | "ringsis"
            | "mlkem512"
            | "mlkem768"
            | "mlkem1024"
            | "kyber512"
            | "kyber768"
            | "kyber1024"
            | "mldsa44"
            | "mldsa65"
            | "mldsa87"
            | "dilithium2"
            | "dilithium3"
            | "dilithium5"
            | "lwe128"
            | "lwe192"
            | "lwe256"
            | "falcon"
            | "ntru"
    ) || head_norm.starts_with("bkz")
        || head_norm.starts_with("coresvp")
        || head_norm.starts_with("mlkem")
        || head_norm.starts_with("mldsa")
        || head_norm.starts_with("kyber")
        || head_norm.starts_with("dilithium")
        || head_norm.starts_with("lwe")
    {
        EstimatorDirectiveFamily::Lattice
    } else if matches!(
        head_norm.as_str(),
        "pollardrho" | "ecdlp" | "dlog" | "ggm" | "tnfs"
    ) {
        EstimatorDirectiveFamily::GroupDlog
    } else if matches!(head_norm.as_str(), "gnfs" | "rsa" | "factoring") {
        EstimatorDirectiveFamily::FactoringRsa
    } else if matches!(
        head_norm.as_str(),
        "grover"
            | "symmetric"
            | "sym"
            | "aes256"
            | "aes192"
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
/// compatibility. Returns `Some(reason)` when a catalogued cryptographic assumption is
/// paired with an estimator from an incompatible mathematical family.
pub fn check_estimator_family_mismatch(assump_name: &str, est_spec: &str) -> Option<String> {
    let est_fam = classify_estimator_directive_family(est_spec);
    if matches!(est_fam, EstimatorDirectiveFamily::Other) {
        return None;
    }
    let Some(meta) = lookup_assumption_meta(assump_name) else {
        return None;
    };
    match meta.class {
        AssumptionClass::LatticeLwe | AssumptionClass::LatticeSis => {
            if matches!(
                est_fam,
                EstimatorDirectiveFamily::GroupDlog
                    | EstimatorDirectiveFamily::FactoringRsa
                    | EstimatorDirectiveFamily::Symmetric
            ) {
                return Some(format!(
                    "lattice assumption '{assump_name}' cannot use incompatible estimator '{est_spec}' (expected CoreSVP / LWE / SIS / BKZ)"
                ));
            }
        }
        AssumptionClass::GroupDlog => {
            if matches!(
                est_fam,
                EstimatorDirectiveFamily::Lattice
                    | EstimatorDirectiveFamily::FactoringRsa
                    | EstimatorDirectiveFamily::Symmetric
            ) {
                return Some(format!(
                    "group/discrete-log assumption '{assump_name}' cannot use incompatible estimator '{est_spec}' (expected PollardRho / ECDLP)"
                ));
            }
        }
        AssumptionClass::FactoringRsa => {
            if matches!(
                est_fam,
                EstimatorDirectiveFamily::Lattice
                    | EstimatorDirectiveFamily::GroupDlog
                    | EstimatorDirectiveFamily::Symmetric
            ) {
                return Some(format!(
                    "factoring/RSA assumption '{assump_name}' cannot use incompatible estimator '{est_spec}' (expected GNFS)"
                ));
            }
        }
        AssumptionClass::Symmetric | AssumptionClass::QuantumPhysical => {
            if !matches!(est_fam, EstimatorDirectiveFamily::Symmetric) {
                return Some(format!(
                    "symmetric assumption '{assump_name}' cannot use incompatible estimator '{est_spec}' (expected Grover / Symmetric)"
                ));
            }
        }
    }
    None
}

fn eval_estimator_override(
    spec: &str,
    name: &str,
    profile: &RefineProfile,
    lambda: f64,
    metric: SecurityMetric,
) -> Option<(f64, Option<f64>, String)> {
    let trimmed = spec.trim();
    if trimmed.is_empty() {
        return None;
    }
    let (head_raw, args_raw) = if let Some(lp) = trimmed.find('(') {
        let rp = trimmed.rfind(')').unwrap_or(trimmed.len());
        (&trimmed[..lp], Some(&trimmed[lp + 1..rp]))
    } else {
        (trimmed, None)
    };
    let head_norm = key_norm(head_raw);
    let est_metric = to_est_metric(metric);

    if args_raw.is_none() {
        match head_norm.as_str() {
            "mlkem512" | "kyber512" => {
                let (c, q, b) = estimate_mlwe_core_svp_log2_q(256, 2, 3329.0_f64.log2(), 3.0, metric);
                return Some((c, Some(q), format!("CoreSVP(ML-KEM-512,beta={b})")));
            }
            "mlkem768" | "kyber768" => {
                let (c, q, b) = estimate_mlwe_core_svp_log2_q(256, 3, 3329.0_f64.log2(), 2.0, metric);
                return Some((c, Some(q), format!("CoreSVP(ML-KEM-768,beta={b})")));
            }
            "mlkem1024" | "kyber1024" => {
                let (c, q, b) = estimate_mlwe_core_svp_log2_q(256, 4, 3329.0_f64.log2(), 2.0, metric);
                return Some((c, Some(q), format!("CoreSVP(ML-KEM-1024,beta={b})")));
            }
            "mldsa44" | "dilithium2" => {
                let est = proofoven_estimators::estimate_by_name("ml-dsa-44", 128.0, est_metric, false)?;
                return Some((
                    est.classical_bits,
                    Some(est.quantum_bits),
                    "CoreSVP(ML-DSA-44)".to_string(),
                ));
            }
            "mldsa65" | "dilithium3" => {
                let est = proofoven_estimators::estimate_by_name("ml-dsa-65", 128.0, est_metric, false)?;
                return Some((
                    est.classical_bits,
                    Some(est.quantum_bits),
                    "CoreSVP(ML-DSA-65)".to_string(),
                ));
            }
            "mldsa87" | "dilithium5" => {
                let est = proofoven_estimators::estimate_by_name("ml-dsa-87", 128.0, est_metric, false)?;
                return Some((
                    est.classical_bits,
                    Some(est.quantum_bits),
                    "CoreSVP(ML-DSA-87)".to_string(),
                ));
            }
            "lwe128" => {
                let (c, q, b) =
                    estimate_lwe_params_core_svp_log2_q(512, 3329.0_f64.log2(), 3.2, 512, 3.2, metric);
                return Some((c, Some(q), format!("LWE-CoreSVP(LWE-128,beta={b})")));
            }
            "lwe192" => {
                let (c, q, b) =
                    estimate_lwe_params_core_svp_log2_q(768, 3329.0_f64.log2(), 3.2, 768, 3.2, metric);
                return Some((c, Some(q), format!("LWE-CoreSVP(LWE-192,beta={b})")));
            }
            "lwe256" => {
                let (c, q, b) = estimate_lwe_params_core_svp_log2_q(
                    1024,
                    3329.0_f64.log2(),
                    3.2,
                    1024,
                    3.2,
                    metric,
                );
                return Some((c, Some(q), format!("LWE-CoreSVP(LWE-256,beta={b})")));
            }
            "pollardrho" => {
                if let Some(curve) = detect_curve_name(name).or_else(|| profile.group_param.clone())
                {
                    let (c, q, lbl) = estimate_pollard_rho(&curve);
                    return Some((c, Some(q), lbl.to_string()));
                }
                let (_, assump_args) = parse_assumption_parts(name);
                if let Some(order_bits) =
                    lookup_algebra_param_for_assumption(&assump_args, &profile.algebra_order_bits_by_name)
                {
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
            "aes256" | "aes192" | "aes128" | "chacha20" | "3des" | "tdes" | "des" => {
                let (c, q, lbl) = estimate_symmetric(&head_norm, Some(lambda));
                return Some((c, Some(q), lbl.to_string()));
            }
            _ => {
                if let Some(est) =
                    proofoven_estimators::estimate_by_name(&head_norm, 128.0, est_metric, false)
                {
                    return Some((
                        est.classical_bits,
                        Some(est.quantum_bits),
                        format!("Estimator({})", est.scheme),
                    ));
                }
            }
        }
    }

    let (kv, pos) = args_raw.map(parse_directive_args).unwrap_or_default();
    // Return `Err(())` when an argument is explicitly supplied but invalid (NaN/inf/unparseable)
    // so callers fail closed instead of substituting safe defaults (H5).
    let get_opt_num = |keys: &[&str], pos_idx: usize| -> Result<Option<f64>, ()> {
        for k in keys {
            if let Some(v) = kv.get(&key_norm(k)) {
                return match eval_numeric_str(v) {
                    Some(n) if n.is_finite() => Ok(Some(n)),
                    _ => Err(()),
                };
            }
        }
        match pos.get(pos_idx) {
            Some(s) => match eval_numeric_str(s) {
                Some(n) if n.is_finite() => Ok(Some(n)),
                _ => Err(()),
            },
            None => Ok(None),
        }
    };
    let get_num = |keys: &[&str], pos_idx: usize| -> Option<f64> {
        get_opt_num(keys, pos_idx).ok().flatten()
    };
    let get_log2_q = |pos_idx: usize| -> Option<(f64, Option<u64>)> {
        for k in ["q", "modulus"] {
            if let Some(v) = kv.get(&key_norm(k)) {
                let l2 = eval_log2_numeric_str(v)?;
                let exact = eval_numeric_str(v).and_then(|qv| {
                    if qv.is_finite()
                        && qv >= 0.0
                        && qv <= u64::MAX as f64
                        && (qv - qv.round()).abs() < 1e-6
                    {
                        Some(qv.round() as u64)
                    } else {
                        None
                    }
                });
                return Some((l2, exact));
            }
        }
        let v = pos.get(pos_idx)?;
        let l2 = eval_log2_numeric_str(v)?;
        let exact = eval_numeric_str(v).and_then(|qv| {
            if qv.is_finite()
                && qv >= 0.0
                && qv <= u64::MAX as f64
                && (qv - qv.round()).abs() < 1e-6
            {
                Some(qv.round() as u64)
            } else {
                None
            }
        });
        Some((l2, exact))
    };

    match head_norm.as_str() {
        "coresvp" | "mlwe" | "rlwe" | "lwe" | "lattice" => {
            let has_sigma = kv.contains_key("sigma")
                || (head_norm == "lwe" && !kv.contains_key("k") && !kv.contains_key("eta"));
            if has_sigma && !kv.contains_key("k") {
                let n_dim = get_num(&["n", "dim"], 0)?.round() as usize;
                let (log2_q, exact_q) = get_log2_q(1)?;
                let sigma = get_num(&["sigma", "s", "noise"], 2)?;
                let m = match get_opt_num(&["m", "samples"], 3) {
                    Ok(Some(v)) if v >= 1.0 && v <= usize::MAX as f64 => v.round() as usize,
                    Ok(Some(_)) | Err(()) => return None,
                    Ok(None) => profile.param_m.unwrap_or(n_dim),
                };
                let secret_sigma = match get_opt_num(&["secret_sigma", "ssigma"], 4) {
                    Ok(Some(v)) if v > 0.0 => v,
                    Ok(Some(_)) | Err(()) => return None,
                    Ok(None) => profile.param_secret_sigma.unwrap_or(sigma),
                };
                let (c, q_bits, beta) =
                    estimate_lwe_params_core_svp_log2_q(n_dim, log2_q, sigma, m, secret_sigma, metric);
                let q_lbl = format_q_label(log2_q, exact_q);
                return Some((
                    c,
                    Some(q_bits),
                    format!("LWE-CoreSVP(n={n_dim},q={q_lbl},sigma={sigma:.2},beta={beta})"),
                ));
            }
            let n = get_num(&["n", "ring"], 0)?.round() as u32;
            let k = match get_opt_num(&["k", "rank"], 1) {
                Ok(Some(v)) if v >= 1.0 && v <= u32::MAX as f64 => v.round() as u32,
                Ok(Some(_)) | Err(()) => return None,
                Ok(None) => {
                    if n >= 512 {
                        1
                    } else {
                        3
                    }
                }
            };
            let (log2_q, exact_q) = get_log2_q(2)?;
            let eta = get_num(&["eta", "noise"], 3)?;
            let (c, q_bits, beta) = estimate_mlwe_core_svp_log2_q(n, k, log2_q, eta, metric);
            let q_lbl = format_q_label(log2_q, exact_q);
            Some((
                c,
                Some(q_bits),
                format!("CoreSVP(n={n},k={k},q={q_lbl},eta={eta:.1},beta={beta})"),
            ))
        }
        "sis" | "msis" | "ringsis" => {
            let n = match get_opt_num(&["n", "ring"], 0) {
                Ok(Some(v)) if v >= 1.0 && v <= u32::MAX as f64 => v.round() as u32,
                Ok(Some(_)) | Err(()) => return None,
                Ok(None) => 256,
            };
            let k = match get_opt_num(&["k", "rank"], 1) {
                Ok(Some(v)) if v >= 1.0 && v <= u32::MAX as f64 => v.round() as u32,
                Ok(Some(_)) | Err(()) => return None,
                Ok(None) => 6,
            };
            let q = match get_opt_num(&["q", "modulus"], 2) {
                Ok(Some(v)) if v >= 3.0 && v <= u64::MAX as f64 => v.round() as u64,
                Ok(Some(_)) | Err(()) => return None,
                Ok(None) => 8_380_417,
            };
            let beta_sis = match get_opt_num(&["beta", "beta_sis", "bound", "norm"], 3) {
                Ok(Some(v)) if v > 0.0 => v,
                Ok(Some(_)) | Err(()) => return None,
                Ok(None) => 262_144.0,
            };
            let (c, q_bits, bkz) = estimate_sis_core_svp(n, k, q, beta_sis);
            if bkz == 0 {
                return None;
            }
            Some((
                c,
                Some(q_bits),
                format!("SIS-CoreSVP(n={n},k={k},q={q},beta_sis={beta_sis:.0},bkz={bkz})"),
            ))
        }
        "gnfs" | "rsa" | "factoring" => {
            let bits = match get_opt_num(&["bits", "n", "modulus"], 0) {
                Ok(Some(v)) if v >= 1.0 => v,
                Ok(Some(_)) | Err(()) => return None,
                Ok(None) => {
                    if args_raw.is_some_and(|a| !a.trim().is_empty()) {
                        args_raw.and_then(detect_rsa_bits)?
                    } else {
                        profile.rsa_bits.unwrap_or(2048.0)
                    }
                }
            };
            let (c, q_bits) = estimate_gnfs(bits);
            Some((c, Some(q_bits), format!("GNFS({bits:.0})")))
        }
        "pollardrho" | "ecdlp" | "dlog" => {
            if let Some(curve) = kv
                .get("curve")
                .or_else(|| kv.get("g"))
                .or_else(|| pos.first())
                .cloned()
                .or_else(|| detect_curve_name(name))
                .or_else(|| profile.group_param.clone())
            {
                if lookup_curve_exact(&curve).is_none() {
                    return None;
                }
                let (c, q_bits, lbl) = estimate_pollard_rho(&curve);
                return Some((c, Some(q_bits), lbl.to_string()));
            }
            let (_, assump_args) = parse_assumption_parts(name);
            if let Some(order_bits) =
                lookup_algebra_param_for_assumption(&assump_args, &profile.algebra_order_bits_by_name)
            {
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
            match get_opt_num(&["bits", "lambda", "k", "key"], 0) {
                Ok(Some(bits)) if bits > 0.0 => {
                    return Some((
                        bits,
                        Some(0.5 * bits),
                        format!("Grover/Symmetric({bits:.0}-bit)"),
                    ));
                }
                Ok(Some(_)) | Err(()) => return None,
                Ok(None) => {}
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
    let meta = lookup_assumption_meta(&base);
    let family_id = meta
        .map(|m| m.id.to_string())
        .unwrap_or_else(|| normalize_ident_key(&base));
    let mut desc = ResolvedAssumptionArg {
        family_id,
        meta,
        resolved: meta.is_some(),
        ..ResolvedAssumptionArg::default()
    };
    let mut pos_idx = 0usize;
    for arg in args {
        desc.arg_name.get_or_insert_with(|| arg.clone());
        if let Some((k, v)) = arg.split_once('=') {
            desc.named_params
                .insert(key_norm(k.trim()), v.trim().to_string());
            continue;
        }
        let cur_pos = pos_idx;
        pos_idx += 1;
        if proofoven_ir::assumptions::is_multiplicative_zp_star_name(&arg) {
            desc.is_multiplicative_zp_star = true;
            desc.is_group_or_curve = true;
            if desc.zp_star_bits.is_none() {
                desc.zp_star_bits = extract_zp_star_bits_from_text(&arg);
            }
            continue;
        }
        if proofoven_ir::assumptions::is_symmetric_pairing_name(&arg) {
            desc.is_symmetric_pairing = true;
            desc.is_group_or_curve = true;
            continue;
        }
        if let Some(n) = eval_numeric_str(&arg).or_else(|| arg.trim().parse::<f64>().ok()) {
            if meta.is_some_and(|m| m.class == AssumptionClass::FactoringRsa)
                && n >= 16.0
                && cur_pos == 0
                && desc.modulus_bits.is_none()
            {
                desc.modulus_bits = Some(n);
                desc.is_group_or_curve = true;
            } else if meta.is_some_and(|m| m.id == "crhf") {
                desc.hash_out_bits = Some(desc.hash_out_bits.map_or(n, |prev| prev.min(n)));
            }
            continue;
        }
        if let Some(c) = lookup_curve_exact(&arg) {
            let canon = c.canonical.to_string();
            if !desc.known_curves.iter().any(|x| x == &canon) {
                desc.known_curves.push(canon.clone());
            }
            if desc.known_curve.is_none() {
                desc.known_curve = Some(canon);
            }
            desc.is_group_or_curve = true;
            continue;
        }
        if let Some(p) = lookup_stdlib_primitive(&arg) {
            desc.primitive_id = Some(p.name);
            desc.key_bits = symmetric_primitive_key_bits(p);
            if p.signature.tag_or_out_bits > 0 && p.kind == PrimitiveKind::Hash {
                desc.hash_out_bits = Some(p.signature.tag_or_out_bits as f64);
            }
            if let Some(c) = lookup_curve_exact(p.name) {
                let canon = c.canonical.to_string();
                if !desc.known_curves.iter().any(|x| x == &canon) {
                    desc.known_curves.push(canon.clone());
                }
                if desc.known_curve.is_none() {
                    desc.known_curve = Some(canon);
                }
                desc.is_group_or_curve = true;
            }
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

fn is_zp_star_assumption(
    args: &[String],
    desc: Option<&ResolvedAssumptionArg>,
    profile: &RefineProfile,
) -> bool {
    desc.is_some_and(|d| d.is_multiplicative_zp_star)
        || profile.algebra_is_multiplicative_group
        || profile
            .group_param
            .as_deref()
            .is_some_and(proofoven_ir::assumptions::is_multiplicative_zp_star_name)
        || args
            .iter()
            .any(|a| proofoven_ir::assumptions::is_multiplicative_zp_star_name(a))
}

struct AssumptionEstimate {
    classical_bits: f64,
    quantum_bits: Option<f64>,
    label: String,
    status: EstimateStatus,
    key_cap_derived: bool,
    conditional_on: Vec<String>,
    #[allow(dead_code)]
    keyspace_cappable: bool,
    unverified: bool,
    missing_generic_params: bool,
}

impl AssumptionEstimate {
    fn new(
        classical_bits: f64,
        quantum_bits: Option<f64>,
        label: String,
        status: EstimateStatus,
        conditional_on: Vec<String>,
        keyspace_cappable: bool,
        unverified: bool,
    ) -> Self {
        Self {
            classical_bits,
            quantum_bits,
            label,
            status,
            key_cap_derived: false,
            conditional_on,
            keyspace_cappable,
            unverified,
            missing_generic_params: false,
        }
    }

    fn missing_generic(conditional_on: Vec<String>) -> Self {
        Self {
            classical_bits: 0.0,
            quantum_bits: Some(0.0),
            label: "Unestablished(missing-param)".to_string(),
            status: EstimateStatus::unestablished("missing-param"),
            key_cap_derived: false,
            conditional_on,
            keyspace_cappable: false,
            unverified: true,
            missing_generic_params: true,
        }
    }
}

fn eval_num_with_env(raw: &str, env: &crate::keyspace::NumericEnv) -> Option<f64> {
    crate::assumption_resolve::eval_numeric_str_with_env(raw, env)
        .or_else(|| eval_numeric_str(raw))
}

fn eval_log2_with_env(raw: &str, env: &crate::keyspace::NumericEnv) -> Option<f64> {
    if let Some(l2) = eval_log2_numeric_str(raw) {
        return Some(l2);
    }
    eval_num_with_env(raw, env)
        .filter(|v| v.is_finite() && *v > 0.0)
        .map(|v| v.log2())
}

fn parse_numeric_args_with_env(args: &[String], env: &crate::keyspace::NumericEnv) -> Vec<f64> {
    args.iter()
        .filter_map(|a| eval_num_with_env(a, env).or_else(|| a.trim().parse::<f64>().ok()))
        .collect()
}

fn lookup_algebra_param_for_assumption(
    args: &[String],
    map: &BTreeMap<String, f64>,
) -> Option<f64> {
    for arg in args {
        let val = arg
            .split_once('=')
            .map(|(_, v)| v.trim())
            .unwrap_or(arg.trim());
        if val.is_empty() {
            continue;
        }
        if let Some(&bits) = map.get(val) {
            return Some(bits);
        }
        let norm_val = normalize_ident_key(val);
        if let Some((_, &bits)) = map.iter().find(|(k, _)| normalize_ident_key(k) == norm_val) {
            return Some(bits);
        }
        if let Some((_, suffix)) = val.rsplit_once('.') {
            if let Some(&bits) = map.get(suffix) {
                return Some(bits);
            }
            let norm_suf = normalize_ident_key(suffix);
            if let Some((_, &bits)) = map
                .iter()
                .find(|(k, _)| normalize_ident_key(k) == norm_suf)
            {
                return Some(bits);
            }
        }
    }
    None
}

fn is_raw_sub_unit(raw: &str) -> bool {
    match eval_numeric_str(raw) {
        Some(v) => !v.is_finite() || v < 1.0 - 1e-12,
        None => eval_log2_numeric_str(raw).is_some_and(|l2| !l2.is_finite() || l2 < -1e-12),
    }
}

fn lookup_sub_unit_profile_multiplier(
    var: &str,
    profile: &RefineProfile,
    stat_profile_params: &BTreeMap<String, String>,
) -> Option<String> {
    let norm = normalize_ident_key(var);
    if let Some(raw) = stat_profile_params.get(&norm) {
        if is_raw_sub_unit(raw) {
            return Some(raw.clone());
        }
        return None;
    }
    match norm.as_str() {
        "delta" => profile
            .delta
            .filter(|&d| !d.is_finite() || d < 1.0 - 1e-12)
            .map(|d| d.to_string()),
        "q" => profile
            .q
            .filter(|&q| !q.is_finite() || q < 1.0 - 1e-12)
            .map(|q| q.to_string()),
        "qh" => profile
            .q_h
            .filter(|&q| !q.is_finite() || q < 1.0 - 1e-12)
            .map(|q| q.to_string()),
        _ => None,
    }
}

/// Return the first symbolic multiplier variable referenced in `summed` or `claimed`
/// whose profile value is finite `< 1` (or non-finite), violating bound algebra's `var >= 1`
/// precondition (`DS:EXT-GW5-47`).
pub(crate) fn first_sub_unit_bound_multiplier(
    summed: &BoundExpr,
    claimed: &BoundExpr,
    profile: &RefineProfile,
) -> Option<(String, String)> {
    let mut stat_profile_params: BTreeMap<String, String> = profile
        .explicit_params
        .iter()
        .filter(|(k, _)| normalize_ident_key(k) != "q")
        .map(|(k, v)| (normalize_ident_key(k), v.clone()))
        .collect();
    for (k, v) in &profile.explicit_profile_params {
        stat_profile_params.insert(normalize_ident_key(k), v.clone());
    }
    if let Some(d) = profile.delta
        && (!d.is_finite() || d < 1.0 - 1e-12)
    {
        return Some(("delta".to_string(), d.to_string()));
    }
    for bound in [summed, claimed] {
        for coeff in bound.adv_terms.values() {
            for mono in coeff.terms.keys() {
                for var in mono.keys() {
                    if let Some(raw_val) =
                        lookup_sub_unit_profile_multiplier(var, profile, &stat_profile_params)
                    {
                        return Some((var.clone(), raw_val));
                    }
                }
            }
        }
    }
    None
}

fn native_assumption_estimate(
    name: &str,
    meta: Option<AssumptionMeta>,
    desc: Option<&ResolvedAssumptionArg>,
    profile: &RefineProfile,
    lambda: f64,
    metric: SecurityMetric,
    issues: &mut Vec<EstimatorIssue>,
) -> AssumptionEstimate {
    let (base, args) = parse_assumption_parts(name);
    let base_key = normalize_ident_key(&base);
    let mut conditional: Vec<String> = Vec::new();

    let Some(meta) = meta else {
        let is_declared = profile
            .declared_assumptions
            .iter()
            .any(|a| normalize_ident_key(a) == base_key)
            || desc.is_some_and(|d| d.user_declared_assumption);
        if is_declared {
            conditional.push(format!(
                "{name} (user-declared assumption without catalog security model)"
            ));
            return AssumptionEstimate {
                classical_bits: 0.0,
                quantum_bits: Some(0.0),
                label: "CustomAssumption(unmodeled)".to_string(),
                status: EstimateStatus::Ok,
                key_cap_derived: false,
                conditional_on: conditional,
                keyspace_cappable: false,
                unverified: true,
                missing_generic_params: false,
            };
        }
        return AssumptionEstimate {
            classical_bits: 0.0,
            quantum_bits: Some(0.0),
            label: "UnknownAssumption(unmodeled)".to_string(),
            status: EstimateStatus::UnknownAssumption,
            key_cap_derived: false,
            conditional_on: Vec::new(),
            keyspace_cappable: false,
            unverified: true,
            missing_generic_params: false,
        };
    };

    // S17-A-10: Cryptanalytically broken assumptions (e.g. GGH) always score 0.0 b (Burnt).
    if meta.broken {
        push_issue_with_verdict(
            issues,
            "E_REFINE_PARAM_MISMATCH",
            OvenVerdict::Burnt,
            format!(
                "assumption '{name}' ({}) is cryptanalytically broken (0.0 b security)",
                meta.id
            ),
            format!(
                "Replace broken assumption '{}' with a sound standardized primitive.",
                meta.id
            ),
        );
        return AssumptionEstimate {
            classical_bits: 0.0,
            quantum_bits: Some(0.0),
            label: format!("Broken({})", meta.id),
            status: EstimateStatus::broken(meta.id),
            key_cap_derived: false,
            conditional_on: vec![format!("broken assumption `{}` (0 bits)", meta.id)],
            keyspace_cappable: false,
            unverified: true,
            missing_generic_params: false,
        };
    }

    match meta.class {
        AssumptionClass::GroupDlog => {
            let is_zp_star = is_zp_star_assumption(&args, desc, profile);
            if is_zp_star {
                if meta.decision {
                    push_issue_with_verdict(
                        issues,
                        "E_REFINE_PARAM_MISMATCH",
                        OvenVerdict::Burnt,
                        format!(
                            "decisional assumption '{name}' is broken in multiplicative group Z_p^* (Legendre symbol distinguisher achieves advantage >= 1/4)"
                        ),
                        "Use a prime-order subgroup (e.g. `PrimeOrderGroup` or an elliptic curve like `Curve.P256`) instead of full `Z_p^*`.".to_string(),
                    );
                    return AssumptionEstimate {
                        classical_bits: 0.0,
                        quantum_bits: Some(0.0),
                        label: "Broken(DDH-in-Zp*)".to_string(),
                        status: EstimateStatus::broken("DDH-in-Zp*"),
                        key_cap_derived: false,
                        conditional_on: vec!["DDH is broken in full Z_p^*".to_string()],
                        keyspace_cappable: false,
                        unverified: true,
                        missing_generic_params: false,
                    };
                }
                let p_bits = desc
                    .and_then(|d| d.zp_star_bits)
                    .or(profile.algebra_zp_star_bits)
                    .or_else(|| {
                        desc.and_then(|d| {
                            d.named_params
                                .get("p")
                                .or_else(|| d.named_params.get("pbits"))
                                .or_else(|| d.named_params.get("bits"))
                                .and_then(|v| {
                                    parse_bit_width_str(v)
                                        .or_else(|| eval_num_with_env(v, &profile.numeric_env))
                                })
                        })
                    })
                    .or_else(|| {
                        parse_numeric_args_with_env(&args, &profile.numeric_env)
                            .into_iter()
                            .find(|b| *b >= 16.0)
                    })
                    .or_else(|| {
                        args.iter()
                            .find_map(|a| extract_zp_star_bits_from_text(a))
                    })
                    .or_else(|| {
                        profile
                            .group_param
                            .as_deref()
                            .and_then(extract_zp_star_bits_from_text)
                    });
                if let Some(p_bits) = p_bits {
                    let (c, q) = estimate_gnfs(p_bits);
                    return AssumptionEstimate {
                        classical_bits: c,
                        quantum_bits: Some(q),
                        label: format!("GNFS-Zp*({p_bits:.0}-bit)"),
                        status: EstimateStatus::Ok,
                        key_cap_derived: false,
                        conditional_on: conditional,
                        keyspace_cappable: false,
                        unverified: false,
                        missing_generic_params: false,
                    };
                }
                push_issue(
                    issues,
                    "E_REFINE_PARAM_MISMATCH",
                    format!(
                        "estimator for assumption '{name}' over Z_p^* is missing required prime modulus bit-length p"
                    ),
                    "Specify modulus bit length (e.g. `Z_p_star(p = 3072)`).".to_string(),
                );
                return AssumptionEstimate::new(
                    0.0,
                    Some(0.0),
                    "Unestablished(missing-zp-modulus)".to_string(),
                    EstimateStatus::unestablished("missing-zp-modulus"),
                    conditional,
                    false,
                    true,
                );
            }

            let is_sym_pairing = desc.is_some_and(|d| d.is_symmetric_pairing)
                || profile.algebra_is_symmetric_pairing
                || profile
                    .group_param
                    .as_deref()
                    .is_some_and(proofoven_ir::assumptions::is_symmetric_pairing_name)
                || args
                    .iter()
                    .any(|a| proofoven_ir::assumptions::is_symmetric_pairing_name(a));
            if is_sym_pairing && meta.decision {
                push_issue_with_verdict(
                    issues,
                    "E_REFINE_PARAM_MISMATCH",
                    OvenVerdict::Burnt,
                    format!(
                        "decisional assumption '{name}' is broken in a symmetric (Type-1) bilinear pairing"
                    ),
                    "Use an asymmetric (Type-3) pairing group such as `BLS12-381`.".to_string(),
                );
                return AssumptionEstimate {
                    classical_bits: 0.0,
                    quantum_bits: Some(0.0),
                    label: "Broken(DDH-in-SymmetricPairing)".to_string(),
                    status: EstimateStatus::broken("DDH-in-SymmetricPairing"),
                    key_cap_derived: false,
                    conditional_on: vec!["DDH is broken in symmetric pairing groups".to_string()],
                    keyspace_cappable: false,
                    unverified: true,
                    missing_generic_params: false,
                };
            }

            // Kimi:RT-7-17: Resolve ALL curves in `desc.known_curves` (pairing check across
            // every curve; minimum bit-security with canonical tie-break for multi-group calls).
            let mut resolved_curves: Vec<CurveInfo> = Vec::new();
            if let Some(d) = desc {
                for cname in &d.known_curves {
                    if let Some(ci) = lookup_curve_exact(cname)
                        && !resolved_curves.iter().any(|x| x.canonical == ci.canonical)
                    {
                        resolved_curves.push(ci);
                    }
                }
                if resolved_curves.is_empty()
                    && let Some(cname) = d.known_curve.as_deref()
                    && let Some(ci) = lookup_curve_exact(cname)
                {
                    resolved_curves.push(ci);
                }
            }
            let group_arg_matches_default_g = desc
                .and_then(|d| d.arg_name.as_deref())
                .is_none_or(|a| {
                    let trimmed = a.trim();
                    trimmed.is_empty()
                        || trimmed.eq_ignore_ascii_case("g")
                        || !meta.requires_pairing
                });
            if resolved_curves.is_empty()
                && group_arg_matches_default_g
                && let Some(raw) = profile.group_param.as_deref()
                && let Some(ci) = lookup_curve_exact(raw)
            {
                resolved_curves.push(ci);
            }

            if group_arg_matches_default_g
                && let Some(raw) = profile.group_param.as_deref()
                && !is_zp_star
                && lookup_curve_exact(raw).is_none()
                && !proofoven_ir::assumptions::is_symmetric_pairing_name(raw)
            {
                push_issue(
                    issues,
                    "E_REFINE_PARAM_MISMATCH",
                    format!(
                        "unrecognized group/curve '{raw}' for assumption '{name}' (refusing to fall back to generic 256-bit Pollard-rho)"
                    ),
                    "Use a recognized curve (`Curve.P256`, `Curve.P384`, `Curve25519`, `Ristretto255`, `BLS12-381`, etc.).".to_string(),
                );
                return AssumptionEstimate {
                    classical_bits: 0.0,
                    quantum_bits: Some(0.0),
                    label: "UnrecognizedGroup".to_string(),
                    status: EstimateStatus::UnrecognizedGroup,
                    key_cap_derived: false,
                    conditional_on: vec![format!("unrecognized group `{raw}`")],
                    keyspace_cappable: false,
                    unverified: true,
                    missing_generic_params: false,
                };
            }

            if meta.requires_pairing
                && let Some(non_pairing) = resolved_curves.iter().find(|ci| !ci.pairing_friendly)
            {
                push_issue_with_verdict(
                    issues,
                    "E_REFINE_PARAM_MISMATCH",
                    OvenVerdict::Burnt,
                    format!(
                        "pairing assumption '{name}' cannot be instantiated on non-pairing-friendly curve '{}'",
                        non_pairing.canonical
                    ),
                    "Use a pairing-friendly curve (`BLS12-381` or `BN254`).".to_string(),
                );
                return AssumptionEstimate {
                    classical_bits: 0.0,
                    quantum_bits: Some(0.0),
                    label: "Inapplicable(non-pairing-curve)".to_string(),
                    status: EstimateStatus::inapplicable("non-pairing-curve"),
                    key_cap_derived: false,
                    conditional_on: vec![format!("{} is not pairing-friendly", non_pairing.canonical)],
                    keyspace_cappable: false,
                    unverified: true,
                    missing_generic_params: false,
                };
            }

            if !resolved_curves.is_empty() {
                let mut best: Option<(f64, f64, &'static str, &'static str)> = None;
                for ci in &resolved_curves {
                    let (c, q, label) = estimate_pollard_rho(ci.canonical);
                    let replace = match best {
                        None => true,
                        Some((bc, bq, _, bname)) => {
                            c < bc - 1e-12
                                || ((c - bc).abs() <= 1e-12 && q < bq - 1e-12)
                                || ((c - bc).abs() <= 1e-12
                                    && (q - bq).abs() <= 1e-12
                                    && ci.canonical < bname)
                        }
                    };
                    if replace {
                        best = Some((c, q, label, ci.canonical));
                    }
                }
                let Some((c, q, label, _)) = best else {
                    return AssumptionEstimate {
                        classical_bits: 0.0,
                        quantum_bits: Some(0.0),
                        label: "Unresolved(no-curve-estimate)".to_string(),
                        status: EstimateStatus::inapplicable("no-curve-estimate"),
                        key_cap_derived: false,
                        conditional_on: conditional,
                        keyspace_cappable: false,
                        unverified: true,
                        missing_generic_params: false,
                    };
                };
                return AssumptionEstimate {
                    classical_bits: c,
                    quantum_bits: Some(q),
                    label: label.to_string(),
                    status: EstimateStatus::Ok,
                    key_cap_derived: false,
                    conditional_on: conditional,
                    keyspace_cappable: false,
                    unverified: false,
                    missing_generic_params: false,
                };
            }

            // Explicit numeric argument (including scoped `const`, e.g. `const DSIZE = 64`
            // in `DLOG(DSIZE)`, and tiny sizes `DDH(8)`/`DLOG(8)`) ALWAYS takes precedence
            // over ambient algebra `order_bits`/`secparam` (`DS:EXT-GW5-46/59/88`, `Kimi:RT-7-10/11`).
            let nums = parse_numeric_args_with_env(&args, &profile.numeric_env);
            if let Some(bits) = nums.first().copied() {
                if !bits.is_finite() || bits <= 0.0 {
                    push_issue_with_verdict(
                        issues,
                        "E_REFINE_PARAM_MISMATCH",
                        OvenVerdict::Burnt,
                        format!(
                            "invalid group order bit-length {bits} for assumption '{name}': must be finite and > 0"
                        ),
                        "Provide a positive group order bit-length (e.g. `Curve.P256` for 256 bits).".to_string(),
                    );
                    return AssumptionEstimate {
                        classical_bits: 0.0,
                        quantum_bits: Some(0.0),
                        label: "Broken(invalid-group-bits)".to_string(),
                        status: EstimateStatus::broken("invalid-group-bits"),
                        key_cap_derived: false,
                        conditional_on: vec![format!("invalid group size `{bits}`")],
                        keyspace_cappable: false,
                        unverified: true,
                        missing_generic_params: false,
                    };
                }
                if bits < 16.0 {
                    let c = 0.5 * bits.max(1.0).log2();
                    return AssumptionEstimate {
                        classical_bits: c,
                        quantum_bits: Some(0.0),
                        label: format!("PollardRho/GGM({bits:.0}-bit)"),
                        status: EstimateStatus::Ok,
                        key_cap_derived: false,
                        conditional_on: conditional,
                        keyspace_cappable: false,
                        unverified: false,
                        missing_generic_params: false,
                    };
                }
                // AUD-EST-02: bare numeric > 521 bits is ambiguous with a Z_p^* GNFS modulus.
                if bits > 521.0 {
                    push_issue(
                        issues,
                        "E_REFINE_PARAM_MISMATCH",
                        format!(
                            "bare numeric argument {bits:.0} on '{name}' is ambiguous between subgroup order bits and a Z_p^* GNFS modulus (> 521 bits)"
                        ),
                        "Specify an explicit curve (e.g. `Curve.P256`) or declare `PrimeOrderGroup(order_bits = ...)` / `Z_p_star(p = ...)`.".to_string(),
                    );
                    return AssumptionEstimate {
                        classical_bits: 0.0,
                        quantum_bits: Some(0.0),
                        label: "Unestablished(ambiguous-group-bits)".to_string(),
                        status: EstimateStatus::unestablished("ambiguous-group-bits"),
                        key_cap_derived: false,
                        conditional_on: conditional,
                        keyspace_cappable: false,
                        unverified: true,
                        missing_generic_params: false,
                    };
                }
                return AssumptionEstimate {
                    classical_bits: 0.5 * bits,
                    quantum_bits: Some(0.0),
                    label: format!("PollardRho/GGM({bits:.0}-bit)"),
                    status: EstimateStatus::Ok,
                    key_cap_derived: false,
                    conditional_on: conditional,
                    keyspace_cappable: false,
                    unverified: false,
                    missing_generic_params: false,
                };
            }

            // Scoped lookup: consult ONLY algebras named in this assumption's arguments.
            if let Some(order_bits) =
                lookup_algebra_param_for_assumption(&args, &profile.algebra_order_bits_by_name)
            {
                return AssumptionEstimate {
                    classical_bits: 0.5 * order_bits,
                    quantum_bits: Some(0.0),
                    label: format!("PollardRho/GGM({order_bits:.0}-bit)"),
                    status: EstimateStatus::Ok,
                    key_cap_derived: false,
                    conditional_on: conditional,
                    keyspace_cappable: false,
                    unverified: false,
                    missing_generic_params: false,
                };
            }
            if let Some(sec) =
                lookup_algebra_param_for_assumption(&args, &profile.algebra_secparam_by_name)
            {
                return AssumptionEstimate {
                    classical_bits: 0.5 * (2.0 * sec),
                    quantum_bits: Some(0.0),
                    label: format!("PollardRho/GGM(secparam={sec:.0}-bit)"),
                    status: EstimateStatus::Ok,
                    key_cap_derived: false,
                    conditional_on: conditional,
                    keyspace_cappable: false,
                    unverified: false,
                    missing_generic_params: false,
                };
            }
            if desc.is_some_and(|d| {
                d.is_group_or_curve || d.is_generic_symbol || d.arg_name.is_some()
            }) {
                return AssumptionEstimate {
                    classical_bits: lambda,
                    quantum_bits: Some(0.0),
                    label: format!("PollardRho/GGM(assumed {lambda:.0}-bit)"),
                    status: EstimateStatus::Ok,
                    key_cap_derived: false,
                    conditional_on: vec![format!("{name} uses an unspecified/assumed {lambda:.0}-bit group (provide `params: G = Curve.<name>` for a concrete curve)")],
                    keyspace_cappable: false,
                    unverified: false,
                    missing_generic_params: false,
                };
            }
            push_issue(
                issues,
                "E_REFINE_PARAM_MISMATCH",
                format!(
                    "estimator for assumption '{name}' is missing required group/curve parameters (provide an algebra G with order_bits/secparam, `params: G = Curve.P256`, or an `estimators:` override)"
                ),
                format!("Add `params: G = Curve.P256` (or the intended curve) in `refine` for '{name}'."),
            );
            return AssumptionEstimate::missing_generic(conditional);
        }
        AssumptionClass::FactoringRsa => {
            // DS:EXT-GW5-106: Validate explicit RSA public exponent `e` (named or 2nd positional).
            let mut rsa_named: BTreeMap<String, String> = BTreeMap::new();
            if let Some(d) = desc {
                for (k, v) in &d.named_params {
                    rsa_named.insert(key_norm(k), v.clone());
                }
            }
            for a in &args {
                if let Some((k, v)) = a.split_once('=') {
                    rsa_named
                        .entry(key_norm(k.trim()))
                        .or_insert_with(|| v.trim().to_string());
                }
            }
            let pos_args: Vec<&str> = args
                .iter()
                .filter(|a| !a.contains('='))
                .map(String::as_str)
                .collect();
            let e_raw = rsa_named
                .get("e")
                .or_else(|| rsa_named.get("exp"))
                .or_else(|| rsa_named.get("exponent"))
                .or_else(|| rsa_named.get("pubexp"))
                .map(String::as_str)
                .or_else(|| {
                    matches!(
                        base_key.as_str(),
                        "rsa" | "strongrsa" | "textbookrsa" | "rsaoaep" | "rsapss"
                    )
                    .then(|| pos_args.get(1).copied())
                    .flatten()
                });
            if let Some(e_str) = e_raw {
                let bad_e = match eval_num_with_env(e_str, &profile.numeric_env) {
                    Some(ev) => {
                        !ev.is_finite()
                            || ev <= 1.0 + 1e-9
                            || (ev - ev.round()).abs() > 1e-9
                            || (ev.round() as i128) % 2 == 0
                    }
                    None => true,
                };
                if bad_e {
                    push_issue_with_verdict(
                        issues,
                        "E_REFINE_PARAM_MISMATCH",
                        OvenVerdict::Burnt,
                        format!(
                            "invalid RSA public exponent e = '{e_str}' for assumption '{name}': requires an odd integer e >= 3"
                        ),
                        "Use a valid odd RSA public exponent such as `e = 65537` (or `e = 3`).".to_string(),
                    );
                    return AssumptionEstimate {
                        classical_bits: 0.0,
                        quantum_bits: Some(0.0),
                        label: format!("Broken(RSA-invalid-e={e_str})"),
                        status: EstimateStatus::broken(format!("RSA-invalid-e={e_str}")),
                        key_cap_derived: false,
                        conditional_on: vec![format!("invalid RSA exponent e = {e_str}")],
                        keyspace_cappable: false,
                        unverified: true,
                        missing_generic_params: false,
                    };
                }
            }
            let bits = desc
                .and_then(|d| d.modulus_bits)
                .or_else(|| {
                    rsa_named
                        .get("bits")
                        .or_else(|| rsa_named.get("n"))
                        .or_else(|| rsa_named.get("modulus"))
                        .or_else(|| rsa_named.get("rsabits"))
                        .and_then(|v| eval_num_with_env(v, &profile.numeric_env))
                        .filter(|v| *v >= 16.0)
                })
                .or(profile.rsa_bits)
                .or_else(|| {
                    pos_args
                        .first()
                        .and_then(|v| eval_num_with_env(v, &profile.numeric_env))
                        .filter(|v| *v >= 16.0)
                });
            if let Some(bits) = bits {
                let (c, q) = estimate_gnfs(bits);
                return AssumptionEstimate {
                    classical_bits: c,
                    quantum_bits: Some(q),
                    label: format!("GNFS({bits:.0})"),
                    status: EstimateStatus::Ok,
                    key_cap_derived: false,
                    conditional_on: conditional,
                    keyspace_cappable: false,
                    unverified: false,
                    missing_generic_params: false,
                };
            }
            if desc.is_some_and(|d| {
                d.is_group_or_curve || d.is_generic_symbol || d.arg_name.is_some()
            }) {
                let assumed_bits = if lambda >= 128.0 { 3072.0 } else { 2048.0 };
                let (c, q) = estimate_gnfs(assumed_bits);
                return AssumptionEstimate {
                    classical_bits: c,
                    quantum_bits: Some(q),
                    label: format!("GNFS(assumed N={assumed_bits:.0})"),
                    status: EstimateStatus::Ok,
                    key_cap_derived: false,
                    conditional_on: vec![format!(
                        "{name} uses an unspecified/assumed {assumed_bits:.0}-bit modulus (provide `params: modulus = RSA-{assumed_bits:.0}` for a concrete size)"
                    )],
                    keyspace_cappable: false,
                    unverified: false,
                    missing_generic_params: false,
                };
            }
            push_issue(
                issues,
                "E_REFINE_PARAM_MISMATCH",
                format!(
                    "estimator for assumption '{name}' is missing required modulus bits (provide `RSA(bits)`, `params: modulus = RSA-3072`, or an `estimators:` override)"
                ),
                format!("Add `params: modulus = RSA-3072` (or the intended size) in `refine` for '{name}'."),
            );
            return AssumptionEstimate::missing_generic(conditional);
        }
        AssumptionClass::LatticeLwe => {
            let nums = parse_numeric_args_with_env(&args, &profile.numeric_env);
            let mut n_opt: Option<u32> = None;
            let mut k_opt: Option<u32> = None;
            let mut q_log2_opt: Option<f64> = None;
            let mut q_exact_opt: Option<u64> = None;
            let mut eta_opt: Option<f64> = None;
            let mut sigma_opt: Option<f64> = None;
            let mut secret_sigma_opt: Option<f64> = None;
            let mut m_opt: Option<usize> = None;

            // Track explicitly declared assumption arguments separately from 1-arg shorthand
            // presets (`MLWE(768)`) so `refine ... params:` can specialize presets (`AUD-EST-05`)
            // while contradicting an explicit `assuming` argument fails closed (`RT-W14-31`).
            let mut explicit_n: Option<u32> = None;
            let mut explicit_k: Option<u32> = None;
            let mut explicit_q_log2: Option<f64> = None;
            let mut explicit_q_exact: Option<u64> = None;
            let mut explicit_eta: Option<f64> = None;
            let mut explicit_sigma: Option<f64> = None;
            let mut explicit_secret_sigma: Option<f64> = None;
            let mut explicit_m: Option<usize> = None;

            // 1. Base shorthand preset from assumption args.
            if (base_key == "mlwe" || base_key == "rlwe") && nums.len() == 1 && args.len() == 1 {
                if let Some((n, k, q, eta)) = match nums[0].round() as u32 {
                    512 => Some((256, 2, 3329u64, 3.0)),
                    768 => Some((256, 3, 3329u64, 2.0)),
                    1024 => Some((256, 4, 3329u64, 2.0)),
                    _ => None,
                } {
                    n_opt = Some(n);
                    k_opt = Some(k);
                    q_log2_opt = Some((q as f64).log2());
                    q_exact_opt = Some(q);
                    eta_opt = Some(eta);
                }
            } else if (base_key == "mlwe" || base_key == "rlwe")
                && args.len() == 4
                && args.iter().all(|a| !a.contains('='))
            {
                // stdlib `MLWE(k, n, q, eta)` argument order, preserving log2_q for large moduli.
                if let Some(kv) = eval_num_with_env(&args[0], &profile.numeric_env)
                    && kv.is_finite()
                    && kv >= 1.0
                    && kv <= u32::MAX as f64
                {
                    let v = kv.round() as u32;
                    k_opt = Some(v);
                    explicit_k = Some(v);
                }
                if let Some(nv) = eval_num_with_env(&args[1], &profile.numeric_env)
                    && nv.is_finite()
                    && nv >= 1.0
                    && nv <= u32::MAX as f64
                {
                    let v = nv.round() as u32;
                    n_opt = Some(v);
                    explicit_n = Some(v);
                }
                if let Some(ql2) = eval_log2_with_env(&args[2], &profile.numeric_env) {
                    let exact = eval_num_with_env(&args[2], &profile.numeric_env).and_then(|qv| {
                        if qv.is_finite()
                            && qv >= 0.0
                            && qv <= u64::MAX as f64
                            && (qv - qv.round()).abs() < 1e-6
                        {
                            Some(qv.round() as u64)
                        } else {
                            None
                        }
                    });
                    q_log2_opt = Some(ql2);
                    q_exact_opt = exact;
                    explicit_q_log2 = Some(ql2);
                    explicit_q_exact = exact;
                }
                if let Some(ev) = eval_num_with_env(&args[3], &profile.numeric_env) {
                    eta_opt = Some(ev);
                    explicit_eta = Some(ev);
                }
            }

            // 2. Overlay `desc.named_params` (and inline `k=v` args) (`AUD-EST-11`).
            let mut named_map: BTreeMap<String, String> = BTreeMap::new();
            if let Some(d) = desc {
                for (k, v) in &d.named_params {
                    named_map.insert(key_norm(k), v.clone());
                }
            }
            for a in &args {
                if let Some((k, v)) = a.split_once('=') {
                    named_map
                        .entry(key_norm(k.trim()))
                        .or_insert_with(|| v.trim().to_string());
                }
            }
            for (k, v) in &named_map {
                match k.as_str() {
                    "n" => {
                        if let Some(nv) = eval_num_with_env(v, &profile.numeric_env)
                            && nv.is_finite()
                            && nv >= 1.0
                            && nv <= u32::MAX as f64
                        {
                            let val = nv.round() as u32;
                            n_opt = Some(val);
                            explicit_n = Some(val);
                        }
                    }
                    "k" => {
                        if let Some(kv) = eval_num_with_env(v, &profile.numeric_env)
                            && kv.is_finite()
                            && kv >= 1.0
                            && kv <= u32::MAX as f64
                        {
                            let val = kv.round() as u32;
                            k_opt = Some(val);
                            explicit_k = Some(val);
                        }
                    }
                    "q" => {
                        if let Some(ql2) = eval_log2_with_env(v, &profile.numeric_env) {
                            let exact = eval_num_with_env(v, &profile.numeric_env).and_then(|qv| {
                                if qv.is_finite()
                                    && qv >= 0.0
                                    && qv <= u64::MAX as f64
                                    && (qv - qv.round()).abs() < 1e-6
                                {
                                    Some(qv.round() as u64)
                                } else {
                                    None
                                }
                            });
                            q_log2_opt = Some(ql2);
                            q_exact_opt = exact;
                            explicit_q_log2 = Some(ql2);
                            explicit_q_exact = exact;
                        }
                    }
                    "eta" => {
                        if let Some(ev) = eval_num_with_env(v, &profile.numeric_env) {
                            eta_opt = Some(ev);
                            explicit_eta = Some(ev);
                        }
                    }
                    "sigma" => {
                        if let Some(sv) = eval_num_with_env(v, &profile.numeric_env) {
                            sigma_opt = Some(sv);
                            explicit_sigma = Some(sv);
                        }
                    }
                    "secretsigma" => {
                        if let Some(sv) = eval_num_with_env(v, &profile.numeric_env) {
                            secret_sigma_opt = Some(sv);
                            explicit_secret_sigma = Some(sv);
                        }
                    }
                    "m" => {
                        if let Some(mv) = eval_num_with_env(v, &profile.numeric_env)
                            && mv.is_finite()
                            && mv >= 1.0
                            && mv <= usize::MAX as f64
                        {
                            let val = mv.round() as usize;
                            m_opt = Some(val);
                            explicit_m = Some(val);
                        }
                    }
                    _ => {}
                }
            }

            // RT-W14-31: Reject `refine ... params:` values that contradict explicitly declared
            // arguments on `assuming` instead of silently overwriting weak parameters.
            let mut conflicts: Vec<String> = Vec::new();
            if let (Some(decl), Some(ov)) = (explicit_n, profile.param_n)
                && decl != ov
            {
                conflicts.push(format!("n (assuming={decl}, refine={ov})"));
            }
            if let (Some(decl), Some(ov)) = (explicit_k, profile.param_k)
                && decl != ov
            {
                conflicts.push(format!("k (assuming={decl}, refine={ov})"));
            }
            if let (Some(decl_l2), Some(ov_l2)) = (explicit_q_log2, profile.param_q_log2) {
                let q_mismatch = match (explicit_q_exact, profile.param_q) {
                    (Some(dq), Some(oq)) => dq != oq,
                    _ => (decl_l2 - ov_l2).abs() > 1e-12,
                };
                if q_mismatch {
                    conflicts.push(format!(
                        "q (assuming={}, refine={})",
                        format_q_label(decl_l2, explicit_q_exact),
                        format_q_label(ov_l2, profile.param_q)
                    ));
                }
            }
            if let (Some(decl), Some(ov)) = (explicit_eta, profile.param_eta)
                && (decl - ov).abs() > 1e-6
            {
                conflicts.push(format!("eta (assuming={decl}, refine={ov})"));
            }
            if let (Some(decl), Some(ov)) = (explicit_sigma, profile.param_sigma)
                && (decl - ov).abs() > 1e-6
            {
                conflicts.push(format!("sigma (assuming={decl}, refine={ov})"));
            }
            if let (Some(decl), Some(ov)) = (explicit_secret_sigma, profile.param_secret_sigma)
                && (decl - ov).abs() > 1e-6
            {
                conflicts.push(format!("secret_sigma (assuming={decl}, refine={ov})"));
            }
            if let (Some(decl), Some(ov)) = (explicit_m, profile.param_m)
                && decl != ov
            {
                conflicts.push(format!("m (assuming={decl}, refine={ov})"));
            }
            if !conflicts.is_empty() {
                let msg = format!(
                    "conflicting refine parameters contradict explicitly declared assumption '{name}': {}",
                    conflicts.join(", ")
                );
                push_issue(
                    issues,
                    "E_REFINE_PARAM_MISMATCH",
                    msg.clone(),
                    "Ensure `refine ... params:` matches the parameters declared in `assuming`.".to_string(),
                );
                conditional.push(msg);
                return AssumptionEstimate::new(
                    0.0,
                    Some(0.0),
                    "Unverified(conflicting-lattice-params)".to_string(),
                    EstimateStatus::unverified("conflicting-lattice-params"),
                    conditional,
                    false,
                    true,
                );
            }

            // 3. Overlay partial `profile.param_*` overrides on shorthand presets (`AUD-EST-05`).
            if let Some(n) = profile.param_n {
                n_opt = Some(n);
            }
            if let Some(k) = profile.param_k {
                k_opt = Some(k);
            }
            if let Some(ql2) = profile.param_q_log2 {
                q_log2_opt = Some(ql2);
                q_exact_opt = profile.param_q;
            }
            if let Some(eta) = profile.param_eta {
                eta_opt = Some(eta);
            }
            if let Some(sigma) = profile.param_sigma {
                sigma_opt = Some(sigma);
            }
            if let Some(ss) = profile.param_secret_sigma {
                secret_sigma_opt = Some(ss);
            }
            if let Some(m) = profile.param_m {
                m_opt = Some(m);
            }

            // Reject conflicting `sigma` supplied alongside a CBD (`eta`) preset unless `eta` is explicitly overridden.
            if profile.param_sigma.is_some()
                && profile.param_eta.is_none()
                && !named_map.contains_key("eta")
                && eta_opt.is_some()
            {
                let msg = format!(
                    "conflicting lattice noise parameter 'sigma' supplied for CBD/eta assumption '{name}' (eta={:.1})",
                    eta_opt.unwrap_or(0.0)
                );
                push_issue(
                    issues,
                    "E_REFINE_PARAM_MISMATCH",
                    msg.clone(),
                    "Use `eta` for MLWE CBD presets or specify an explicit LWE assumption with `n`, `q`, and `sigma`.".to_string(),
                );
                conditional.push(msg);
                return AssumptionEstimate {
                    classical_bits: 0.0,
                    quantum_bits: Some(0.0),
                    label: "Unverified(invalid-lattice-params)".to_string(),
                    status: EstimateStatus::unverified("invalid-lattice-params"),
                    key_cap_derived: false,
                    conditional_on: conditional,
                    keyspace_cappable: false,
                    unverified: true,
                    missing_generic_params: false,
                };
            }

            // Check explicit LWE (`sigma`) path first when `k` is not explicitly set in profile/named.
            if let Some(sigma) = sigma_opt
                && profile.param_k.is_none()
                && !named_map.contains_key("k")
                && eta_opt.is_none()
            {
                // AUD-EST-06: require explicit `n` and `q` — never default to 768 / 3329.
                if let (Some(n_u32), Some(log2_q)) = (n_opt, q_log2_opt) {
                    let n_dim = n_u32 as usize;
                    let m = m_opt.unwrap_or(n_dim);
                    let secret_sigma = secret_sigma_opt.unwrap_or(sigma);
                    if let Err(reason) = proofoven_estimators::lwe::validate_lwe_params_log2_q(
                        n_dim,
                        log2_q,
                        sigma,
                        m,
                        secret_sigma,
                    ) {
                        push_issue(
                            issues,
                            "E_REFINE_PARAM_MISMATCH",
                            format!("{reason} (assumption '{name}')"),
                            "Use parameters in the decryption-correctness/core-SVP calibrated range: sigma > 0, sigma <= q/4, and 6*sqrt(n)*sigma*secret_sigma <= q.".to_string(),
                        );
                        conditional.push(reason);
                        return AssumptionEstimate {
                            classical_bits: 0.0,
                            quantum_bits: Some(0.0),
                            label: "Unverified(invalid-lattice-params)".to_string(),
                            status: EstimateStatus::unverified("invalid-lattice-params"),
                            key_cap_derived: false,
                            conditional_on: conditional,
                            keyspace_cappable: false,
                            unverified: true,
                            missing_generic_params: false,
                        };
                    }
                    let (c, q_bits, beta) = estimate_lwe_params_core_svp_log2_q(
                        n_dim,
                        log2_q,
                        sigma,
                        m,
                        secret_sigma,
                        metric,
                    );
                    let q_lbl = format_q_label(log2_q, q_exact_opt);
                    return AssumptionEstimate {
                        classical_bits: c,
                        quantum_bits: Some(q_bits),
                        label: format!(
                            "LWE-CoreSVP(n={n_dim},q={q_lbl},sigma={sigma:.2},beta={beta})"
                        ),
                        status: EstimateStatus::Ok,
                        key_cap_derived: false,
                        conditional_on: conditional,
                        keyspace_cappable: false,
                        unverified: false,
                        missing_generic_params: false,
                    };
                }
            }

            if let (Some(n), Some(k), Some(log2_q), Some(eta)) = (n_opt, k_opt, q_log2_opt, eta_opt)
            {
                if let Err(reason) =
                    proofoven_estimators::lwe::validate_mlwe_cbd_params_log2_q(n, k, log2_q, eta)
                {
                    push_issue(
                        issues,
                        "E_REFINE_PARAM_MISMATCH",
                        format!("{reason} (assumption '{name}')"),
                        "Use parameters in the decryption-correctness/core-SVP calibrated range: positive n,k,q, integer eta >= 1 with 3*sqrt(n*k)*eta <= q and eta < q/2 (e.g. ML-KEM-768: n=256,k=3,q=3329,eta=2).".to_string(),
                    );
                    conditional.push(reason);
                    return AssumptionEstimate {
                        classical_bits: 0.0,
                        quantum_bits: Some(0.0),
                        label: "Unverified(invalid-lattice-params)".to_string(),
                        status: EstimateStatus::unverified("invalid-lattice-params"),
                        key_cap_derived: false,
                        conditional_on: conditional,
                        keyspace_cappable: false,
                        unverified: true,
                        missing_generic_params: false,
                    };
                }
                let (c, q_bits, beta) = estimate_mlwe_core_svp_log2_q(n, k, log2_q, eta, metric);
                let q_lbl = format_q_label(log2_q, q_exact_opt);
                return AssumptionEstimate {
                    classical_bits: c,
                    quantum_bits: Some(q_bits),
                    label: format!(
                        "CoreSVP(n={n},k={k},q={q_lbl},eta={eta:.1},beta={beta})"
                    ),
                    status: EstimateStatus::Ok,
                    key_cap_derived: false,
                    conditional_on: conditional,
                    keyspace_cappable: false,
                    unverified: false,
                    missing_generic_params: false,
                };
            }

            push_issue(
                issues,
                "E_REFINE_PARAM_MISMATCH",
                format!(
                    "estimator for assumption '{name}' is missing required LWE/MLWE parameters n, k, q, eta (provide `MLWE(768)` or `params: n=256,k=3,q=3329,eta=2`)"
                ),
                "Add the intended lattice parameters in `refine ... params:` or use a catalogued `estimators:` preset.".to_string(),
            );
            return AssumptionEstimate::missing_generic(conditional);
        }
        AssumptionClass::LatticeSis => {
            // Kimi:RT-7-13: Parse explicit `assuming SIS(...)` / `MSIS(...)` arguments
            // (named and positional, with scoped `NumericEnv`) as baseline parameters, and
            // reject `refine params:` values that contradict them.
            let mut n_opt: Option<u32> = None;
            let mut k_opt: Option<u32> = None;
            let mut q_opt: Option<u64> = None;
            let mut beta_opt: Option<f64> = None;
            let mut explicit_n: Option<u32> = None;
            let mut explicit_k: Option<u32> = None;
            let mut explicit_q: Option<u64> = None;
            let mut explicit_beta: Option<f64> = None;

            if args.len() == 4 && args.iter().all(|a| !a.contains('=')) {
                if let Some(nv) = eval_num_with_env(&args[0], &profile.numeric_env)
                    && nv.is_finite()
                    && nv >= 1.0
                    && nv <= u32::MAX as f64
                {
                    let v = nv.round() as u32;
                    n_opt = Some(v);
                    explicit_n = Some(v);
                }
                if let Some(kv) = eval_num_with_env(&args[1], &profile.numeric_env)
                    && kv.is_finite()
                    && kv >= 1.0
                    && kv <= u32::MAX as f64
                {
                    let v = kv.round() as u32;
                    k_opt = Some(v);
                    explicit_k = Some(v);
                }
                if let Some(qv) = eval_num_with_env(&args[2], &profile.numeric_env)
                    && qv.is_finite()
                    && qv >= 0.0
                    && qv <= u64::MAX as f64
                    && (qv - qv.round()).abs() < 1e-6
                {
                    let v = qv.round() as u64;
                    q_opt = Some(v);
                    explicit_q = Some(v);
                }
                if let Some(bv) = eval_num_with_env(&args[3], &profile.numeric_env) {
                    beta_opt = Some(bv);
                    explicit_beta = Some(bv);
                }
            }

            let mut named_map: BTreeMap<String, String> = BTreeMap::new();
            if let Some(d) = desc {
                for (k, v) in &d.named_params {
                    named_map.insert(key_norm(k), v.clone());
                }
            }
            for a in &args {
                if let Some((k, v)) = a.split_once('=') {
                    named_map
                        .entry(key_norm(k.trim()))
                        .or_insert_with(|| v.trim().to_string());
                }
            }
            for (k, v) in &named_map {
                match k.as_str() {
                    "n" => {
                        if let Some(nv) = eval_num_with_env(v, &profile.numeric_env)
                            && nv.is_finite()
                            && nv >= 1.0
                            && nv <= u32::MAX as f64
                        {
                            let val = nv.round() as u32;
                            n_opt = Some(val);
                            explicit_n = Some(val);
                        }
                    }
                    "k" => {
                        if let Some(kv) = eval_num_with_env(v, &profile.numeric_env)
                            && kv.is_finite()
                            && kv >= 1.0
                            && kv <= u32::MAX as f64
                        {
                            let val = kv.round() as u32;
                            k_opt = Some(val);
                            explicit_k = Some(val);
                        }
                    }
                    "q" | "modulus" => {
                        if let Some(qv) = eval_num_with_env(v, &profile.numeric_env)
                            && qv.is_finite()
                            && qv >= 0.0
                            && qv <= u64::MAX as f64
                            && (qv - qv.round()).abs() < 1e-6
                        {
                            let val = qv.round() as u64;
                            q_opt = Some(val);
                            explicit_q = Some(val);
                        }
                    }
                    "beta" | "betasis" | "bound" | "norm" => {
                        if let Some(bv) = eval_num_with_env(v, &profile.numeric_env) {
                            beta_opt = Some(bv);
                            explicit_beta = Some(bv);
                        }
                    }
                    _ => {}
                }
            }

            let mut conflicts: Vec<String> = Vec::new();
            if let (Some(decl), Some(ov)) = (explicit_n, profile.param_n)
                && decl != ov
            {
                conflicts.push(format!("n (assuming={decl}, refine={ov})"));
            }
            if let (Some(decl), Some(ov)) = (explicit_k, profile.param_k)
                && decl != ov
            {
                conflicts.push(format!("k (assuming={decl}, refine={ov})"));
            }
            if let (Some(decl), Some(ov)) = (explicit_q, profile.param_q)
                && decl != ov
            {
                conflicts.push(format!("q (assuming={decl}, refine={ov})"));
            }
            if let (Some(decl), Some(ov)) = (explicit_beta, profile.param_beta_sis)
                && (decl - ov).abs() > 1e-6
            {
                conflicts.push(format!("beta_sis (assuming={decl}, refine={ov})"));
            }
            if !conflicts.is_empty() {
                let msg = format!(
                    "conflicting refine parameters contradict explicitly declared assumption '{name}': {}",
                    conflicts.join(", ")
                );
                push_issue(
                    issues,
                    "E_REFINE_PARAM_MISMATCH",
                    msg.clone(),
                    "Ensure `refine ... params:` matches the parameters declared in `assuming`.".to_string(),
                );
                conditional.push(msg);
                return AssumptionEstimate::new(
                    0.0,
                    Some(0.0),
                    "Unverified(conflicting-lattice-params)".to_string(),
                    EstimateStatus::unverified("conflicting-lattice-params"),
                    conditional,
                    false,
                    true,
                );
            }

            if let Some(n) = profile.param_n {
                n_opt = Some(n);
            }
            if let Some(k) = profile.param_k {
                k_opt = Some(k);
            }
            if let Some(q) = profile.param_q {
                q_opt = Some(q);
            }
            if let Some(beta) = profile.param_beta_sis {
                beta_opt = Some(beta);
            }

            if let (Some(n), Some(k), Some(q), Some(beta_sis)) = (n_opt, k_opt, q_opt, beta_opt) {
                if q <= 2
                    || n == 0
                    || k == 0
                    || !beta_sis.is_finite()
                    || beta_sis < 1.0
                    || beta_sis >= q as f64
                {
                    push_issue(
                        issues,
                        "E_REFINE_PARAM_MISMATCH",
                        format!(
                            "invalid SIS parameters (n={n}, k={k}, q={q}, beta_sis={beta_sis}) for assumption '{name}': requires n,k > 0, q >= 3, and 1 <= beta_sis < q"
                        ),
                        "Provide a valid Euclidean norm bound `1 <= beta_sis < q`.".to_string(),
                    );
                    return AssumptionEstimate {
                        classical_bits: 0.0,
                        quantum_bits: Some(0.0),
                        label: "Unverified(invalid-lattice-params)".to_string(),
                        status: EstimateStatus::unverified("invalid-lattice-params"),
                        key_cap_derived: false,
                        conditional_on: vec![format!("invalid SIS parameters for `{name}`")],
                        keyspace_cappable: false,
                        unverified: true,
                        missing_generic_params: false,
                    };
                }
                let (c, q_bits, bkz) = estimate_sis_core_svp(n, k, q, beta_sis);
                if bkz == 0 {
                    push_issue(
                        issues,
                        "E_REFINE_PARAM_MISMATCH",
                        format!(
                            "SIS parameters (n={n}, k={k}, q={q}, beta_sis={beta_sis}) for assumption '{name}' could not be scored by GSA within lattice dimension"
                        ),
                        "Provide SIS parameters with a valid BKZ attack block size within lattice dimension.".to_string(),
                    );
                    return AssumptionEstimate {
                        classical_bits: 0.0,
                        quantum_bits: Some(0.0),
                        label: "Unverified(invalid-lattice-params)".to_string(),
                        status: EstimateStatus::unverified("invalid-lattice-params"),
                        key_cap_derived: false,
                        conditional_on: vec![format!("unverifiable SIS parameters for `{name}`")],
                        keyspace_cappable: false,
                        unverified: true,
                        missing_generic_params: false,
                    };
                }
                return AssumptionEstimate {
                    classical_bits: c,
                    quantum_bits: Some(q_bits),
                    label: format!(
                        "SIS-CoreSVP(n={n},k={k},q={q},beta_sis={beta_sis:.0},bkz={bkz})"
                    ),
                    status: EstimateStatus::Ok,
                    key_cap_derived: false,
                    conditional_on: conditional,
                    keyspace_cappable: false,
                    unverified: false,
                    missing_generic_params: false,
                };
            }
            push_issue(
                issues,
                "E_REFINE_PARAM_MISMATCH",
                format!(
                    "estimator for assumption '{name}' is missing required SIS parameters n, k, q, beta_sis"
                ),
                "Add `params: n=256,k=6,q=8380417,beta_sis=262144` (or the intended SIS parameters) in `refine`.".to_string(),
            );
            return AssumptionEstimate::missing_generic(conditional);
        }
        AssumptionClass::QuantumPhysical => {
            return AssumptionEstimate {
                classical_bits: lambda,
                quantum_bits: Some(lambda),
                label: "QuantumPhysical/QPT".to_string(),
                status: EstimateStatus::Ok,
                key_cap_derived: false,
                conditional_on: conditional,
                keyspace_cappable: false,
                unverified: false,
                missing_generic_params: false,
            };
        }
        AssumptionClass::Symmetric => {
            if desc.is_some_and(|d| d.user_defined) {
                let user_name = desc
                    .and_then(|d| d.user_defined_name.clone())
                    .or_else(|| desc.and_then(|d| d.arg_name.clone()))
                    .unwrap_or_else(|| name.to_string());
                let conditional = vec![format!("{user_name} (user-defined primitive)")];
                if let Some(d) = desc
                    && let Some(worst) = worst_weak_dep(&d.transitive_stdlib_deps)
                {
                    let (c, q_bits, lbl) = estimate_catalogued_symmetric(worst, Some(meta));
                    return AssumptionEstimate {
                        classical_bits: c,
                        quantum_bits: Some(q_bits),
                        label: lbl.to_string(),
                        status: symmetric_status_for_primitive(worst),
                        key_cap_derived: false,
                        conditional_on: conditional,
                        keyspace_cappable: true,
                        unverified: false,
                        missing_generic_params: false,
                    };
                }
                let (c, q_bits, lbl) = estimate_symmetric(&base, Some(lambda));
                return AssumptionEstimate {
                    classical_bits: c,
                    quantum_bits: Some(q_bits),
                    label: lbl.to_string(),
                    status: symmetric_status_for_name(&base),
                    key_cap_derived: false,
                    conditional_on: conditional,
                    keyspace_cappable: true,
                    unverified: true,
                    missing_generic_params: false,
                };
            }
            if let Some(pid) = desc.and_then(|d| d.primitive_id) {
                if let Some(p) = all_primitives().iter().find(|p| p.name == pid) {
                    // Kimi:RT-7-15: Keyed assumptions (`PRF`, `MAC`, `PuncturedPRF`) cannot be
                    // instantiated directly with an unkeyed hash primitive (`SHA256`, `SHA512`, `BLAKE3`, ...).
                    if matches!(meta.id, "prf" | "mac" | "puncturedprf")
                        && p.kind == PrimitiveKind::Hash
                    {
                        push_issue_with_verdict(
                            issues,
                            "E_REFINE_PARAM_MISMATCH",
                            OvenVerdict::Underbaked,
                            format!(
                                "keyed assumption '{name}' ({}) cannot be instantiated with unkeyed hash primitive '{}'",
                                meta.id, p.name
                            ),
                            format!(
                                "Use a keyed construction such as `HMAC_{}` instead of raw unkeyed `{}`.",
                                p.name, p.name
                            ),
                        );
                        return AssumptionEstimate::new(
                            0.0,
                            Some(0.0),
                            format!("Inapplicable(unkeyed-hash-{})", p.name),
                            EstimateStatus::inapplicable(format!("unkeyed-hash-{}", p.name)),
                            vec![format!(
                                "{} is unkeyed and cannot instantiate {}",
                                p.name, meta.id
                            )],
                            false,
                            true,
                        );
                    }
                    let (c, q_bits, lbl) = estimate_catalogued_symmetric(p, Some(meta));
                    return AssumptionEstimate {
                        classical_bits: c,
                        quantum_bits: Some(q_bits),
                        label: lbl.to_string(),
                        status: symmetric_status_for_primitive(p),
                        key_cap_derived: false,
                        conditional_on: conditional,
                        keyspace_cappable: primitive_is_symmetric_kind(p),
                        unverified: false,
                        missing_generic_params: false,
                    };
                }
            }
            if let Some(cid) = lookup_symmetric_catalog_id(&base) {
                let (c, q_bits, lbl, sym_status) = if cid == "AES192" {
                    (192.0, 96.0, "Grover/KeySearch(AES-192)", EstimateStatus::Ok)
                } else if let Some(p) = all_primitives().iter().find(|p| p.name == cid) {
                    if matches!(meta.id, "prf" | "mac" | "puncturedprf")
                        && p.kind == PrimitiveKind::Hash
                    {
                        push_issue_with_verdict(
                            issues,
                            "E_REFINE_PARAM_MISMATCH",
                            OvenVerdict::Underbaked,
                            format!(
                                "keyed assumption '{name}' ({}) cannot be instantiated with unkeyed hash primitive '{}'",
                                meta.id, p.name
                            ),
                            format!(
                                "Use a keyed construction such as `HMAC_{}` instead of raw unkeyed `{}`.",
                                p.name, p.name
                            ),
                        );
                        return AssumptionEstimate::new(
                            0.0,
                            Some(0.0),
                            format!("Inapplicable(unkeyed-hash-{})", p.name),
                            EstimateStatus::inapplicable(format!("unkeyed-hash-{}", p.name)),
                            vec![format!(
                                "{} is unkeyed and cannot instantiate {}",
                                p.name, meta.id
                            )],
                            false,
                            true,
                        );
                    }
                    let (c, q_bits, lbl) = estimate_catalogued_symmetric(p, Some(meta));
                    (c, q_bits, lbl, symmetric_status_for_primitive(p))
                } else {
                    let (c, q_bits, lbl) = estimate_symmetric(&base, Some(lambda));
                    (c, q_bits, lbl, symmetric_status_for_name(&base))
                };
                return AssumptionEstimate {
                    classical_bits: c,
                    quantum_bits: Some(q_bits),
                    label: lbl.to_string(),
                    status: sym_status,
                    key_cap_derived: false,
                    conditional_on: conditional,
                    keyspace_cappable: true,
                    unverified: false,
                    missing_generic_params: false,
                };
            }
            // Kimi:RT-7-16: Honor explicit numeric bit-length argument (or `hash_out_bits`)
            // on `CRHF` / `CollisionResistance` instead of falling back to GenericSymmetric/Grover 128 b.
            if meta.id == "crhf" {
                let crhf_bits = desc
                    .and_then(|d| d.hash_out_bits)
                    .or_else(|| {
                        desc.and_then(|d| {
                            d.named_params
                                .get("bits")
                                .or_else(|| d.named_params.get("out"))
                                .or_else(|| d.named_params.get("outbits"))
                                .or_else(|| d.named_params.get("digest"))
                                .or_else(|| d.named_params.get("digestbits"))
                                .or_else(|| d.named_params.get("hashbits"))
                                .or_else(|| d.named_params.get("n"))
                                .and_then(|v| eval_num_with_env(v, &profile.numeric_env))
                        })
                    })
                    .or_else(|| {
                        parse_numeric_args_with_env(&args, &profile.numeric_env)
                            .into_iter()
                            .next()
                    })
                    .or(profile.scheme_hash_out_bits);
                if let Some(ob) = crhf_bits {
                    if !ob.is_finite() || ob <= 0.0 {
                        push_issue_with_verdict(
                            issues,
                            "E_REFINE_PARAM_MISMATCH",
                            OvenVerdict::Burnt,
                            format!(
                                "invalid hash output width {ob} bits for assumption '{name}': must be finite and > 0"
                            ),
                            "Provide a positive hash output bit width (e.g. `CRHF(256)` or `CRHF(SHA256)`).".to_string(),
                        );
                        return AssumptionEstimate::new(
                            0.0,
                            Some(0.0),
                            "Broken(CRHF-invalid-bits)".to_string(),
                            EstimateStatus::broken("CRHF-invalid-bits"),
                            vec![format!("invalid CRHF output width `{ob}`")],
                            false,
                            true,
                        );
                    }
                    return AssumptionEstimate {
                        classical_bits: ob * 0.5,
                        quantum_bits: Some(ob / 3.0),
                        label: format!("CollisionSearch({ob:.0}-bit)"),
                        status: EstimateStatus::Ok,
                        key_cap_derived: false,
                        conditional_on: conditional,
                        keyspace_cappable: false,
                        unverified: false,
                        missing_generic_params: false,
                    };
                }
            }
            if let Some(sym) = &profile.sym_param {
                let (c, q_bits, label, sym_status) = if let Some(p) = lookup_stdlib_primitive(sym) {
                    if matches!(meta.id, "prf" | "mac" | "puncturedprf")
                        && p.kind == PrimitiveKind::Hash
                    {
                        push_issue_with_verdict(
                            issues,
                            "E_REFINE_PARAM_MISMATCH",
                            OvenVerdict::Underbaked,
                            format!(
                                "keyed assumption '{name}' ({}) cannot be instantiated with unkeyed hash primitive '{}'",
                                meta.id, p.name
                            ),
                            format!(
                                "Use a keyed construction such as `HMAC_{}` instead of raw unkeyed `{}`.",
                                p.name, p.name
                            ),
                        );
                        return AssumptionEstimate::new(
                            0.0,
                            Some(0.0),
                            format!("Inapplicable(unkeyed-hash-{})", p.name),
                            EstimateStatus::inapplicable(format!("unkeyed-hash-{}", p.name)),
                            vec![format!(
                                "{} is unkeyed and cannot instantiate {}",
                                p.name, meta.id
                            )],
                            false,
                            true,
                        );
                    }
                    let (c, q_bits, lbl) = estimate_catalogued_symmetric(p, Some(meta));
                    (c, q_bits, lbl, symmetric_status_for_primitive(p))
                } else {
                    let (c, q_bits, lbl) = estimate_symmetric(sym, Some(lambda));
                    (c, q_bits, lbl, symmetric_status_for_name(sym))
                };
                return AssumptionEstimate {
                    classical_bits: c,
                    quantum_bits: Some(q_bits),
                    label: label.to_string(),
                    status: sym_status,
                    key_cap_derived: false,
                    conditional_on: conditional,
                    keyspace_cappable: true,
                    unverified: false,
                    missing_generic_params: false,
                };
            }
            let (c, q_bits, label) = estimate_symmetric(&base, Some(lambda));
            AssumptionEstimate {
                classical_bits: c,
                quantum_bits: Some(q_bits),
                label: label.to_string(),
                status: symmetric_status_for_name(&base),
                key_cap_derived: false,
                conditional_on: conditional,
                keyspace_cappable: meta.keyspace_cappable,
                unverified: false,
                missing_generic_params: false,
            }
        }
    }
}

fn classify_and_estimate_assumption(
    name: &str,
    profile: &RefineProfile,
    lambda: f64,
    metric: SecurityMetric,
    desc: Option<&ResolvedAssumptionArg>,
    issues: &mut Vec<EstimatorIssue>,
) -> AssumptionEstimate {
    let (base, args) = parse_assumption_parts(name);
    let meta = desc
        .and_then(|d| d.meta)
        .or_else(|| lookup_assumption_meta(&base));

    // Unknown or unresolved assumption arguments fail closed before overrides.
    if let Some(d) = desc
        && !d.resolved
        && meta.is_none()
    {
        return AssumptionEstimate {
            classical_bits: 0.0,
            quantum_bits: Some(0.0),
            label: "UnknownAssumption(unmodeled)".to_string(),
            status: EstimateStatus::UnknownAssumption,
            key_cap_derived: false,
            conditional_on: Vec::new(),
            keyspace_cappable: false,
            unverified: true,
            missing_generic_params: false,
        };
    }
    if let Some(d) = desc
        && !d.resolved
        && lookup_algebra_param_for_assumption(&args, &profile.algebra_order_bits_by_name)
            .is_none()
        && lookup_algebra_param_for_assumption(&args, &profile.algebra_secparam_by_name).is_none()
    {
        return AssumptionEstimate {
            classical_bits: 0.0,
            quantum_bits: Some(0.0),
            label: "UnknownAssumptionArg(unresolved)".to_string(),
            status: EstimateStatus::UnknownAssumption,
            key_cap_derived: false,
            conditional_on: Vec::new(),
            keyspace_cappable: false,
            unverified: true,
            missing_generic_params: false,
        };
    }

    let shor_broken = meta.is_some_and(|m| m.shor_broken);
    let keyspace_for_family = meta.is_some_and(|m| m.keyspace_cappable)
        || desc.is_some_and(|d| d.user_defined)
        || desc.is_some_and(|d| {
            d.primitive_id.is_some_and(|pid| {
                all_primitives()
                    .iter()
                    .find(|p| p.name == pid)
                    .is_some_and(primitive_is_symmetric_kind)
            })
        });
    let is_known_family = meta.is_some()
        || desc.is_some_and(|d| d.user_declared_assumption)
        || profile
            .declared_assumptions
            .iter()
            .any(|a| normalize_ident_key(a) == normalize_ident_key(&base));

    if is_known_family {
        if let Some(spec) = lookup_estimator_override(name, &profile.estimators) {
            let (_, parsed_args) = parse_assumption_parts(name);
            let is_zp_star = is_zp_star_assumption(&parsed_args, desc, profile);
            if check_estimator_family_mismatch(name, spec).is_some() {
                let mut label = "InvalidEstimatorOverride(family-mismatch)".to_string();
                if shor_broken {
                    label.push_str(" [Shor-broken]");
                }
                return AssumptionEstimate::new(
                    0.0,
                    Some(0.0),
                    label,
                    EstimateStatus::InvalidOverride,
                    Vec::new(),
                    false,
                    true,
                );
            }
            if is_zp_star
                && meta.is_some_and(|m| m.class == AssumptionClass::GroupDlog)
                && matches!(
                    classify_estimator_directive_family(spec),
                    EstimatorDirectiveFamily::GroupDlog
                )
            {
                push_issue(
                    issues,
                    "E_REFINE_PARAM_MISMATCH",
                    format!(
                        "assumption '{name}' over multiplicative group Z_p^* cannot use elliptic-curve/generic-group estimator '{spec}' (requires finite-field modulus p)"
                    ),
                    "Specify a prime modulus bit-length (e.g. `Z_p_star(p = 3072)`) instead of an elliptic-curve estimator override.".to_string(),
                );
                return AssumptionEstimate::new(
                    0.0,
                    Some(0.0),
                    "InvalidEstimatorOverride(zp-star-mismatch)".to_string(),
                    EstimateStatus::InvalidOverride,
                    vec![format!("Z_p^* assumption `{name}` cannot use `{spec}`")],
                    false,
                    true,
                );
            }
            if let Some((c, q_bits, mut label)) =
                eval_estimator_override(spec, name, profile, lambda, metric)
            {
                let mut baseline_issues = Vec::new();
                let baseline = native_assumption_estimate(
                    name,
                    meta,
                    desc,
                    profile,
                    lambda,
                    metric,
                    &mut baseline_issues,
                );
                // DEEP-LAT-03 / RT-W14-33: Never use string-prefix heuristics to suppress
                // `E_REFINE_PARAM_MISMATCH` on missing/invalid baseline parameters (such as
                // `CDH(Z_p^*)` without `p`). Only an unparameterized catalogued non-broken
                // non-Z_p^* assumption flagged via the typed `missing_generic_params` bit may
                // accept a matching-family override as its concrete parameter specification.
                let is_untrusted_baseline = meta.is_none()
                    || desc.is_some_and(|d| d.user_defined)
                    || meta.is_some_and(|m| m.broken)
                    || is_zp_star;
                let allow_param_supplying_override =
                    baseline.missing_generic_params && !is_untrusted_baseline;
                if !baseline_issues.is_empty() && !allow_param_supplying_override {
                    issues.extend(baseline_issues);
                    return baseline;
                }
                if !allow_param_supplying_override {
                    let mut raised = false;
                    if c > baseline.classical_bits + 1e-6 {
                        raised = true;
                    }
                    if let (Some(oq), Some(bq)) = (q_bits, baseline.quantum_bits) {
                        if oq > bq + 1e-6 {
                            raised = true;
                        }
                    }
                    if raised {
                        push_issue(
                            issues,
                            "E_REFINE_PARAM_MISMATCH",
                            format!(
                                "estimator override '{spec}' for '{name}' may only lower the native estimate ({} b classical / {} b quantum), not raise it",
                                baseline.classical_bits, baseline.quantum_bits.unwrap_or(0.0)
                            ),
                            "Use an override that claims a stronger (lower) attack cost, or remove the override.".to_string(),
                        );
                        return baseline;
                    }
                    if is_untrusted_baseline || baseline.unverified {
                        return AssumptionEstimate::new(
                            c,
                            q_bits,
                            label,
                            baseline.status,
                            baseline.conditional_on,
                            keyspace_for_family && !shor_broken,
                            baseline.unverified,
                        );
                    }
                }
                if shor_broken {
                    if q_bits.unwrap_or(0.0) > 0.0 && !label.ends_with("[Shor-broken]") {
                        label.push_str(" [Shor-broken]");
                    }
                    return AssumptionEstimate::new(
                        c,
                        Some(0.0),
                        label,
                        EstimateStatus::Ok,
                        Vec::new(),
                        keyspace_for_family && !shor_broken,
                        false,
                    );
                }
                return AssumptionEstimate::new(
                    c,
                    q_bits,
                    label,
                    EstimateStatus::Ok,
                    Vec::new(),
                    keyspace_for_family,
                    false,
                );
            }
            push_issue(
                issues,
                "E_REFINE_PARAM_MISMATCH",
                format!("invalid estimator override '{spec}' for assumption '{name}'"),
                "Use a recognized estimator family and directive (e.g. `GNFS(3072)`, `PollardRho(P-256)`, `CoreSVP(n=256,k=3,q=3329,eta=2)`, `Grover(128)`).".to_string(),
            );
            return AssumptionEstimate::new(
                0.0,
                Some(0.0),
                "InvalidEstimatorOverride(syntax)".to_string(),
                EstimateStatus::InvalidOverride,
                Vec::new(),
                false,
                true,
            );
        }
    }

    native_assumption_estimate(name, meta, desc, profile, lambda, metric, issues)
}

// ── G14 (RT-7-1): Introspect Sampled Key/Secret Entropy in Declared Assumption Games ──

fn flatten_top_decls_ref<'a>(
    items: &'a [proofoven_syntax::Spanned<TopDecl>],
    out: &mut Vec<&'a proofoven_syntax::Spanned<TopDecl>>,
) {
    for item in items {
        out.push(item);
        if let TopDecl::Module { body, .. } = &item.node {
            flatten_top_decls_ref(body, out);
        }
    }
}

fn build_assumption_numeric_env(
    decls: &[&proofoven_syntax::Spanned<TopDecl>],
    lambda_override: Option<f64>,
) -> crate::keyspace::NumericEnv {
    let mut env = crate::keyspace::NumericEnv::new();
    for decl in decls {
        match &decl.node {
            TopDecl::Module { params, .. } => {
                for p in params {
                    if let Some(def) = &p.default {
                        if let Some(v) = crate::keyspace::eval_expr_numeric(&def.node, &env) {
                            env.entry(p.name.clone()).or_insert(v);
                        }
                    }
                }
            }
            TopDecl::SecParam { name, default } => {
                if let Some(def) = default {
                    if let Some(v) = crate::keyspace::eval_expr_numeric(&def.node, &env) {
                        env.entry(name.clone()).or_insert(v);
                    }
                }
            }
            TopDecl::Const { name, value, .. } => {
                if let Some(v) = crate::keyspace::eval_expr_numeric(&value.node, &env) {
                    env.insert(name.clone(), v);
                }
            }
            _ => {}
        }
    }
    if let Some(lam) = lambda_override {
        env.insert("lambda".to_string(), lam);
    } else {
        env.entry("lambda".to_string()).or_insert(128.0);
    }
    env
}

fn collect_if_cond_idents_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_cond_vars_expr(&cond.node, out);
            collect_if_cond_idents_expr(&cond.node, out);
            collect_if_cond_idents_expr(&then_expr.node, out);
            collect_if_cond_idents_expr(&else_expr.node, out);
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) | Expr::Prob(expr) => {
            collect_if_cond_idents_expr(&expr.node, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_if_cond_idents_expr(&lhs.node, out);
            collect_if_cond_idents_expr(&rhs.node, out);
        }
        Expr::Call { callee, args, using } => {
            collect_if_cond_idents_expr(&callee.node, out);
            for a in args {
                collect_if_cond_idents_expr(&a.value.node, out);
            }
            for (_, e) in using {
                collect_if_cond_idents_expr(&e.node, out);
            }
        }
        Expr::Field { base, .. } => collect_if_cond_idents_expr(&base.node, out),
        Expr::Index { base, index } => {
            collect_if_cond_idents_expr(&base.node, out);
            collect_if_cond_idents_expr(&index.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_if_cond_idents_expr(&x.node, out);
            }
        }
        _ => {}
    }
}

fn collect_cond_vars_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(id) => {
            out.insert(id.clone());
        }
        Expr::Unary { expr, .. } => collect_cond_vars_expr(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_cond_vars_expr(&lhs.node, out);
            collect_cond_vars_expr(&rhs.node, out);
        }
        _ => {}
    }
}

fn collect_if_cond_idents_stmts(
    stmts: &[proofoven_syntax::Spanned<Stmt>],
    out: &mut BTreeSet<String>,
) {
    for s in stmts {
        match &s.node {
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_cond_vars_expr(&cond.node, out);
                collect_if_cond_idents_expr(&cond.node, out);
                collect_if_cond_idents_stmts(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_if_cond_idents_stmts(eb, out);
                }
            }
            Stmt::Assign { value, .. } => collect_if_cond_idents_expr(&value.node, out),
            Stmt::Recv { source, .. } => collect_if_cond_idents_expr(&source.node, out),
            Stmt::Return(Some(e)) | Stmt::Output(e) | Stmt::Yield(e) => {
                collect_if_cond_idents_expr(&e.node, out);
            }
            Stmt::Expr(e) => collect_if_cond_idents_expr(&e.node, out),
            Stmt::For { iter, body, .. } => {
                collect_if_cond_idents_expr(&iter.node, out);
                collect_if_cond_idents_stmts(body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_if_cond_idents_expr(&cond.node, out);
                collect_if_cond_idents_stmts(body, out);
            }
            Stmt::Loop { body } => collect_if_cond_idents_stmts(body, out),
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    collect_if_cond_idents_stmts(body, out);
                }
            }
            _ => {}
        }
    }
}

fn pattern_idents(pat: &proofoven_syntax::Pattern, out: &mut Vec<String>) {
    match pat {
        proofoven_syntax::Pattern::Ident(s) => out.push(s.clone()),
        proofoven_syntax::Pattern::Tuple(ps) => {
            for p in ps {
                pattern_idents(p, out);
            }
        }
        _ => {}
    }
}

fn sample_dist_key_bits(
    dist: &Expr,
    pattern: Option<&proofoven_syntax::Pattern>,
    cond_vars: &BTreeSet<String>,
    env: &crate::keyspace::NumericEnv,
) -> Option<f64> {
    let mut bound_names = Vec::new();
    if let Some(p) = pattern {
        pattern_idents(p, &mut bound_names);
    }
    let is_challenge_coin_var = !bound_names.is_empty()
        && bound_names.iter().all(|v| cond_vars.contains(v));
    let is_key_named = bound_names
        .iter()
        .any(|v| crate::keyspace::is_key_param_name(v));
    let is_public_nonce_or_aad = !bound_names.is_empty()
        && bound_names.iter().all(|v| {
            let n = normalize_ident_key(v);
            matches!(n.as_str(), "nonce" | "iv" | "salt" | "aad" | "ad" | "aad_b")
                || n.starts_with("nonce")
                || n.starts_with("aad")
        });
    if is_public_nonce_or_aad {
        return None;
    }

    if let Expr::Ident(name) = dist {
        let norm = normalize_ident_key(name);
        match norm.as_str() {
            "bit" => {
                return if is_challenge_coin_var {
                    None
                } else {
                    Some(1.0)
                };
            }
            "bool" => {
                // Skip 1-bit challenge coins `b <-$ Bool` (e.g. `if b then m1 else m0`),
                // while capping when `Bool` is sampled directly into a key/secret variable.
                return if is_key_named && !is_challenge_coin_var {
                    Some(1.0)
                } else {
                    None
                };
            }
            _ => {}
        }
    }

    // DS:EXT-GW5-98: Delegate all distribution entropy sizing (incl. `Z_q` with scoped
    // `const q` and `uniform(2^16)`) to the shared keyspace estimator helper.
    crate::keyspace::dist_bits_for_estimator(dist, env)
}

fn scan_inline_samples_expr(
    expr: &Expr,
    cond_vars: &BTreeSet<String>,
    env: &crate::keyspace::NumericEnv,
    out: &mut Vec<f64>,
) {
    match expr {
        Expr::InlineSample(dist) => {
            if let Some(bits) = sample_dist_key_bits(&dist.node, None, cond_vars, env) {
                out.push(bits);
            }
        }
        Expr::Unary { expr, .. } | Expr::Card(expr) | Expr::Prob(expr) => {
            scan_inline_samples_expr(&expr.node, cond_vars, env, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            scan_inline_samples_expr(&lhs.node, cond_vars, env, out);
            scan_inline_samples_expr(&rhs.node, cond_vars, env, out);
        }
        Expr::Call { callee, args, using } => {
            scan_inline_samples_expr(&callee.node, cond_vars, env, out);
            for a in args {
                scan_inline_samples_expr(&a.value.node, cond_vars, env, out);
            }
            for (_, e) in using {
                scan_inline_samples_expr(&e.node, cond_vars, env, out);
            }
        }
        Expr::Field { base, .. } => scan_inline_samples_expr(&base.node, cond_vars, env, out),
        Expr::Index { base, index } => {
            scan_inline_samples_expr(&base.node, cond_vars, env, out);
            scan_inline_samples_expr(&index.node, cond_vars, env, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                scan_inline_samples_expr(&x.node, cond_vars, env, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_inline_samples_expr(&cond.node, cond_vars, env, out);
            scan_inline_samples_expr(&then_expr.node, cond_vars, env, out);
            scan_inline_samples_expr(&else_expr.node, cond_vars, env, out);
        }
        _ => {}
    }
}

fn collect_expr_idents_all(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(n) => {
            out.insert(n.clone());
        }
        Expr::Unary { expr, .. }
        | Expr::Card(expr)
        | Expr::Prob(expr)
        | Expr::InlineSample(expr) => collect_expr_idents_all(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents_all(&lhs.node, out);
            collect_expr_idents_all(&rhs.node, out);
        }
        Expr::Call { callee, args, using } => {
            collect_expr_idents_all(&callee.node, out);
            for a in args {
                collect_expr_idents_all(&a.value.node, out);
            }
            for (_, e) in using {
                collect_expr_idents_all(&e.node, out);
            }
        }
        Expr::Field { base, .. } => collect_expr_idents_all(&base.node, out),
        Expr::Index { base, index } => {
            collect_expr_idents_all(&base.node, out);
            collect_expr_idents_all(&index.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_idents_all(&x.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_idents_all(&cond.node, out);
            collect_expr_idents_all(&then_expr.node, out);
            collect_expr_idents_all(&else_expr.node, out);
        }
        _ => {}
    }
}

/// Collect identifiers passed into any computation (call/op/index/field/branch/assignment),
/// excluding variables returned bare (or as bare tuple elements) in `return`/`output`/`yield`.
fn collect_return_computed_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(_) => {}
        Expr::Tuple(xs) | Expr::List(xs) => {
            for x in xs {
                collect_return_computed_idents(&x.node, out);
            }
        }
        other => collect_expr_idents_all(other, out),
    }
}

fn collect_computed_idents_stmts(
    stmts: &[proofoven_syntax::Spanned<Stmt>],
    out: &mut BTreeSet<String>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { value, .. } => collect_expr_idents_all(&value.node, out),
            Stmt::Recv { source, .. } => collect_expr_idents_all(&source.node, out),
            Stmt::Return(Some(e)) | Stmt::Output(e) | Stmt::Yield(e) => {
                collect_return_computed_idents(&e.node, out);
            }
            Stmt::Expr(e) => collect_expr_idents_all(&e.node, out),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_expr_idents_all(&cond.node, out);
                collect_computed_idents_stmts(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_computed_idents_stmts(eb, out);
                }
            }
            Stmt::For { iter, body, .. } => {
                collect_expr_idents_all(&iter.node, out);
                collect_computed_idents_stmts(body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_expr_idents_all(&cond.node, out);
                collect_computed_idents_stmts(body, out);
            }
            Stmt::Loop { body } => collect_computed_idents_stmts(body, out),
            Stmt::Match { scrutinee, arms } => {
                collect_expr_idents_all(&scrutinee.node, out);
                for (_, body) in arms {
                    collect_computed_idents_stmts(body, out);
                }
            }
            _ => {}
        }
    }
}

fn pattern_any_in(pat: &proofoven_syntax::Pattern, set: &BTreeSet<String>) -> bool {
    match pat {
        proofoven_syntax::Pattern::Ident(n) => set.contains(n),
        proofoven_syntax::Pattern::Tuple(xs) => xs.iter().any(|p| pattern_any_in(p, set)),
        _ => false,
    }
}

fn scan_assumption_game_samples(
    stmts: &[proofoven_syntax::Spanned<Stmt>],
    cond_vars: &BTreeSet<String>,
    ideal_computed_vars: Option<&BTreeSet<String>>,
    env: &crate::keyspace::NumericEnv,
    out: &mut Vec<f64>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Sample { pattern, dist } => {
                // In an `Ideal` game, a uniformly sampled random output (e.g. Goldreich-Levin
                // `bit <-$ Bits(1); return (F(pre), bit)`) that is returned bare and never fed
                // into any primitive/operation is an idealized output domain, NOT a secret key.
                if let Some(computed) = ideal_computed_vars {
                    if !pattern_any_in(pattern, computed) {
                        continue;
                    }
                }
                if let Some(bits) = sample_dist_key_bits(&dist.node, Some(pattern), cond_vars, env) {
                    out.push(bits);
                }
            }
            Stmt::Assign { value, .. } => scan_inline_samples_expr(&value.node, cond_vars, env, out),
            Stmt::Recv { source, .. } => scan_inline_samples_expr(&source.node, cond_vars, env, out),
            Stmt::Return(Some(e)) | Stmt::Output(e) | Stmt::Yield(e) => {
                if ideal_computed_vars.is_none() {
                    scan_inline_samples_expr(&e.node, cond_vars, env, out);
                }
            }
            Stmt::Expr(e) => scan_inline_samples_expr(&e.node, cond_vars, env, out),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                scan_inline_samples_expr(&cond.node, cond_vars, env, out);
                scan_assumption_game_samples(then_branch, cond_vars, ideal_computed_vars, env, out);
                if let Some(eb) = else_branch {
                    scan_assumption_game_samples(eb, cond_vars, ideal_computed_vars, env, out);
                }
            }
            Stmt::For { iter, body, .. } => {
                scan_inline_samples_expr(&iter.node, cond_vars, env, out);
                scan_assumption_game_samples(body, cond_vars, ideal_computed_vars, env, out);
            }
            Stmt::While { cond, body, .. } => {
                scan_inline_samples_expr(&cond.node, cond_vars, env, out);
                scan_assumption_game_samples(body, cond_vars, ideal_computed_vars, env, out);
            }
            Stmt::Loop { body } => {
                scan_assumption_game_samples(body, cond_vars, ideal_computed_vars, env, out);
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    scan_assumption_game_samples(body, cond_vars, ideal_computed_vars, env, out);
                }
            }
            _ => {}
        }
    }
}

fn is_ideal_assumption_game_name(name: &str) -> bool {
    let t = name.trim();
    t.eq_ignore_ascii_case("ideal")
        || t.get(..6).is_some_and(|p| p.eq_ignore_ascii_case("ideal_"))
        || (t.len() >= 6 && t.get(t.len() - 6..).is_some_and(|s| s.eq_ignore_ascii_case("_ideal")))
}

fn assumption_games_min_key_bits(
    games: &[proofoven_syntax::Spanned<TopDecl>],
    env: &crate::keyspace::NumericEnv,
) -> Option<f64> {
    let mut caps = Vec::new();
    for g in games {
        if let TopDecl::Game { name, body, .. } = &g.node {
            let mut cond_vars = BTreeSet::new();
            collect_if_cond_idents_stmts(body, &mut cond_vars);
            if is_ideal_assumption_game_name(name) {
                let mut computed_vars = BTreeSet::new();
                collect_computed_idents_stmts(body, &mut computed_vars);
                scan_assumption_game_samples(body, &cond_vars, Some(&computed_vars), env, &mut caps);
            } else {
                scan_assumption_game_samples(body, &cond_vars, None, env, &mut caps);
            }
        }
    }
    caps.into_iter().reduce(f64::min)
}

/// Introspect the minimum sampled key/secret entropy (in bits) across all `Real`/`Ideal`
/// games of any user-declared `assumption` in `ir` matching `assump_name` (`G14` / `RT-7-1`).
pub fn assumption_game_min_key_bits(ir: &proofoven_ir::TypedIr, assump_name: &str) -> Option<f64> {
    let (base_raw, _) = parse_assumption_parts(assump_name);
    let target_key = normalize_ident_key(&base_raw);
    let target_suffix = base_raw
        .rsplit_once('.')
        .map(|(_, suf)| normalize_ident_key(suf));
    let mut decls = Vec::new();
    flatten_top_decls_ref(&ir.ast.items, &mut decls);
    let env = build_assumption_numeric_env(&decls, None);

    let mut min_bits: Option<f64> = None;
    for decl in &decls {
        if let TopDecl::Assumption { name, games, .. } = &decl.node {
            let decl_base = normalize_ident_key(name.split('(').next().unwrap_or(name).trim());
            let matches = decl_base == target_key
                || target_suffix.as_deref().is_some_and(|s| decl_base == s);
            if matches {
                if let Some(bits) = assumption_games_min_key_bits(games, &env) {
                    min_bits = Some(min_bits.map_or(bits, |prev| prev.min(bits)));
                }
            }
        }
    }
    min_bits
}
