use proofoven_syntax::{Expr, Span, Stmt, TopDecl};

use crate::bound_algebra::format_expr_compact;

use super::detect::{detect_curve_name, extract_zp_star_bits_from_text, parse_bit_width_str};
use super::game_entropy::assumption_games_min_key_bits;
use super::game_entropy_walk::build_assumption_numeric_env;
use super::lookup::normalize_ident_key;
use super::numer_eval::eval_numeric_str;
use super::resolve_helpers::eval_num_with_env;
use super::types::{key_norm, RefineProfile};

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

}
